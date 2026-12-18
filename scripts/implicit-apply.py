#!/usr/bin/env python3
"""Make explicit arguments implicit, everywhere, and keep only what typechecks.

  implicit-apply.py FILE [--level A|B] [--only NAME,NAME] [--dry]

For every candidate found by implicit-scan.py in FILE (a path relative to src):
  * the binder becomes implicit in the signature,
  * each defining clause binds it as `{pattern}`,
  * the argument is dropped at every call site in FILE and in the modules that import it.
Then the touched modules are typechecked in dependency order, with time and memory recorded
(scripts/time-modules.py's numbers). A definition whose change does not typecheck is rolled
back and, with a one-line `-- explicit: …` note above its signature, left as it was.

Heuristic text rewriting: Agda is the judge, never this script.
"""
import json, re, subprocess, sys, time, shutil
from pathlib import Path
import importlib.util
ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
IDCH = r"[^\s(){};]"

def _load(name, fn):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / fn)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
scan_mod = _load("implicit_scan", "implicit-scan.py")
tm = _load("time_modules", "time-modules.py")

def mask_comments(text):
    return re.sub(r"(^|(?<=\s))--(?=\s|$).*", lambda m: " " * len(m.group(0)), text, flags=re.M)

def read_atoms(text, pos, limit):
    """atoms after `pos`: list of (start, end, kind) kind in 'imp','exp'; stops at an operator
    token, a closing bracket, or after `limit` explicit atoms. Atoms may continue on later lines
    only if indented (continuation)."""
    atoms, i, n_exp = [], pos, 0
    while n_exp < limit:
        j = i
        while j < len(text) and text[j] in " \t": j += 1
        if j < len(text) and text[j] == "\n":      # continuation line must be indented
            k = j + 1
            while k < len(text) and text[k] in " \t": k += 1
            if k == j + 1 or k >= len(text) or text[k] == "\n": break
            j = k
        if j >= len(text): break
        c = text[j]
        if c in ")};,": break
        if c in "({⦃":
            close = {"(": ")", "{": "}", "⦃": "⦄"}[c]; depth, k = 0, j
            while k < len(text):
                if text[k] in "({⦃": depth += 1
                elif text[k] in ")}⦄":
                    depth -= 1
                    if depth == 0: break
                k += 1
            atoms.append((j, k + 1, "imp" if c in "{⦃" else "exp")); i = k + 1
            if c == "(": n_exp += 1
            continue
        k = j
        while k < len(text) and not text[k].isspace() and text[k] not in "(){};": k += 1
        tok = text[j:k]
        if re.fullmatch(r"[^\w]*", tok) and tok not in ("_",) or tok in ("=", "→", "∷", "λ", "with", "where", "at") \
           or re.search(r"[⟨⟩]", tok) or tok.startswith("∣") and False:
            break
        atoms.append((j, k, "exp")); n_exp += 1; i = k
    return atoms

def occurrences(masked, name):
    return [m.start() for m in re.finditer(rf"(?<!{IDCH})(?:{IDCH}*\.)?{re.escape(name)}(?!{IDCH})", masked)]

def sig_span(text, line_no, name):
    lines = text.split("\n")
    off = sum(len(l) + 1 for l in lines[:line_no - 1])
    indent = len(lines[line_no - 1]) - len(lines[line_no - 1].lstrip())
    j = line_no
    while j < len(lines):
        l = lines[j]
        if l.strip() == "" or (len(l) - len(l.lstrip())) <= indent: break
        j += 1
    end = sum(len(l) + 1 for l in lines[:j]) - 1
    return off, end, indent

def top_split(sig, start):
    """split sig[start:] at top-level arrows; returns [(s, e)] spans (absolute offsets)"""
    spans, depth, cur, i = [], 0, start, start
    while i < len(sig):
        c = sig[i]
        if c in "({⦃[": depth += 1
        elif c in ")}⦄]": depth -= 1
        elif depth == 0 and c == "→" and (i == 0 or sig[i-1].isspace()):
            spans.append((cur, i)); cur = i + 1
        i += 1
    spans.append((cur, len(sig)))
    return spans

GROUP = re.compile(r"\s*(\([^:()]*?\s:\s(?:[^()]|\([^()]*(?:\([^()]*\)[^()]*)*\))*\)|\{[^{}]*\}|⦃[^⦃⦄]*⦄)\s*")

ITEM = re.compile(r"\s*(\([^:()]*?\s:\s(?:[^()]|\([^()]*(?:\([^()]*\)[^()]*)*\))*\)|\{[^{}]*\}|⦃[^⦃⦄]*⦄|[^\s(){}⦃⦄∀→:]+)")

def entries_of(sig):
    """binder entries in order, with spans, for each top-level `→` part before the result"""
    colon = sig.index(" :") + 2 if " :" in sig else sig.index(":") + 1
    spans = top_split(sig, colon)
    ents = []
    for pi, (s, e) in enumerate(spans[:-1]):
        txt = sig[s:e]
        stripped = txt.lstrip()
        forall = stripped.startswith("∀")
        body = re.sub(r"^\s*∀", "", txt)
        off = s + len(txt) - len(body)
        pos, items, ok = 0, [], True
        while pos < len(body) and body[pos:].strip():
            m = ITEM.match(body, pos)
            if not m: ok = False; break
            items.append((off + m.start(1), off + m.end(1), m.group(1))); pos = m.end()
        bare_only = all(it[2][0] not in "({⦃" for it in items)
        if forall and ok and items:
            for (gs, ge, gt) in items:
                if gt[0] == "(":
                    mm = re.fullmatch(r"\(([^:]*?)\s:\s(.*)\)", gt, flags=re.S); names = mm.group(1).split()
                    ents.append({"kind": "exp", "names": names, "span": (gs, ge), "ty": mm.group(2), "bare": False})
                elif gt[0] in "{⦃":
                    mm = re.fullmatch(r"[{⦃]([^:]*?)\s:\s(.*)[}⦄]", gt, flags=re.S)
                    if mm: ents.append({"kind": "imp", "names": mm.group(1).split(), "span": (gs, ge), "ty": mm.group(2), "bare": False})
                    else: ents.append({"kind": "imp", "names": gt[1:-1].split() or [None], "span": (gs, ge), "ty": "", "bare": False})
                else:
                    ents.append({"kind": "exp", "names": [gt], "span": (gs, ge), "ty": None, "bare": True})
        elif ok and items and not forall and not bare_only and all(it[2][0] in "({⦃" for it in items):
            for (gs, ge, gt) in items:
                if gt[0] == "(":
                    mm = re.fullmatch(r"\(([^:]*?)\s:\s(.*)\)", gt, flags=re.S)
                    if mm: ents.append({"kind": "exp", "names": mm.group(1).split(), "span": (gs, ge), "ty": mm.group(2), "bare": False}); continue
                if gt[0] in "{⦃":
                    mm = re.fullmatch(r"[{⦃]([^:]*?)\s:\s(.*)[}⦄]", gt, flags=re.S)
                    ents.append({"kind": "imp", "names": mm.group(1).split() if mm else [None], "span": (gs, ge), "ty": mm.group(2) if mm else "", "bare": False}); continue
                ents.append({"kind": "exp", "names": [None], "span": None, "ty": gt, "bare": False})
        else:
            ents.append({"kind": "exp", "names": [None], "span": None, "ty": txt, "bare": False})   # anonymous
    return ents

def rewrite_signature(sig, chosen):
    ents = entries_of(sig)
    exp_i, idx, edits = 0, [], []
    flat = []   # (kind, name) per binder, for call-site mapping
    for en in ents:
        if en["kind"] == "imp":
            for n in en["names"]: flat.append(("imp", n))
            continue
        for n in en["names"]:
            if n in chosen: idx.append((n, exp_i))
            flat.append(("exp", n)); exp_i += 1
        sel = [n for n in en["names"] if n in chosen]
        if sel and en["span"] and en.get("bare"):
            edits.append((en["span"][0], en["span"][1], "{" + en["names"][0] + "}"))
        elif sel and en["span"]:
            rest = [n for n in en["names"] if n not in chosen]
            new = "{" + " ".join(sel) + " : " + en["ty"] + "}"
            if rest: new += " (" + " ".join(rest) + " : " + en["ty"] + ")"
            edits.append((en["span"][0], en["span"][1], new))
    res = sig
    for s_, e_, new in sorted(edits, reverse=True): res = res[:s_] + new + res[e_:]
    return res, idx, flat

def main():
    args = sys.argv[1:]
    fn = args[0]
    level = args[args.index("--level") + 1] if "--level" in args else "B"
    only = set(args[args.index("--only") + 1].split(",")) if "--only" in args else None
    dry = "--dry" in args
    path = SRC / fn
    # --- candidates, grouped by definition
    cands = {}
    for line, d, n, lv in scan_mod.scan(path):
        if level == "A" and lv != "A": continue
        if only and d not in only: continue
        cands.setdefault((line, d), set()).add(n)
    order, deps = tm.graph()
    rdeps = {p: set() for p in order}
    for p, ds in deps.items():
        for q in ds: rdeps[q].add(p)
    seen, st = set(), [path]
    while st:
        p = st.pop()
        for q in rdeps.get(p, ()):
            if q not in seen: seen.add(q); st.append(q)
    scope = [path] + sorted(seen)
    snap = {p: p.read_text() for p in scope}
    accepted = dict(cands)
    prev_changed, last_ok = set(), {}
    WORKERS = 4
    notes = {}
    for rnd in range(8):
        texts = dict(snap); touched = {}; sites = {}
        skipped = set()
        for (line, d), chosen in sorted(accepted.items(), key=lambda kv: -kv[0][0]):
            t = texts[path]
            off, end, indent = sig_span(t, line, d)
            sig = t[off:end]
            new_sig, idx, _flat = rewrite_signature(sig, chosen)
            if not idx or new_sig == sig: skipped.add((line, d)); notes[d] = "binder form not rewritable"; continue
            ks = sorted(k for _, k in idx)
            # LHS clauses
            body_lines = t.split("\n")
            lhs_edits = []
            ok = True
            m = mask_comments(t)
            j0 = end + 1
            for mm in re.finditer(rf"(?m)^ {{{indent}}}{re.escape(d)}(?=[\s=])", m[j0:] if False else m):
                if mm.start() < off: continue
                if mm.start() == off: continue
                atoms = read_atoms(m, mm.end(), 99)
                # stop at '=' handled by read_atoms
                exps = [a for a in atoms if a[2] == "exp"]
                if len(exps) <= max(ks): ok = False; break
                for kk in ks:
                    s, e, _ = exps[kk]
                    txt = t[s:e]
                    inner = txt[1:-1] if txt.startswith("(") else txt
                    lhs_edits.append((s, e, "{" + inner + "}"))
            if not ok: skipped.add((line, d)); notes[d] = "clauses do not bind all arguments"; continue
            for s, e, new in sorted(lhs_edits, reverse=True):
                t = t[:s] + new + t[e:]
            t = t[:off] + new_sig + t[off + (end - off):] if False else t
            # signature replace (offsets before lhs edits are unchanged since sig precedes clauses)
            t = t[:off] + new_sig + t[end:]
            texts[path] = t
            sites[(line, d)] = []
        # call sites (all scope files), against current texts
        for (line, d), chosen in sorted(accepted.items(), key=lambda kv: -kv[0][0]):
            if (line, d) in skipped: continue
            _, idx, flat = rewrite_signature(snap[path][sig_span(snap[path], line, d)[0]:sig_span(snap[path], line, d)[1]], chosen)
            ks = sorted(k for _, k in idx)
            for f in scope:
                t = texts[f]; mk = mask_comments(t)
                edits = []
                for pos in occurrences(mk, d):
                    # skip the signature/clause occurrences in the defining file (already rewritten)
                    ls = t.rfind("\n", 0, pos) + 1
                    if f == path and re.match(rf"\s*{re.escape(d)}\s", t[ls:]) and t[ls:pos].strip() == "": continue
                    atoms = read_atoms(mk, pos + len(re.search(rf"{IDCH}+", mk[pos:]).group(0)), 99)
                    exps = [a for a in atoms if a[2] == "exp"]
                    if len(exps) <= max(ks): continue
                    # gap -> names of implicit binders after the g-th explicit binder
                    gaps, g = {0: []}, 0
                    for kind_, nm in flat:
                        if kind_ == "exp": g += 1; gaps[g] = []
                        else: gaps[g].append(nm)
                    seen_exp, pos_in_gap, calls_ok = 0, {}, True
                    local = []
                    for (as_, ae_, ak) in atoms:
                        if ak == "exp" and seen_exp > max(ks): break
                        if ak == "exp":
                            if seen_exp in ks:
                                s0 = as_
                                while s0 > 0 and t[s0 - 1] in " \t": s0 -= 1
                                local.append((s0, ae_, "", pos))
                            seen_exp += 1
                        else:
                            txt = t[as_:ae_]
                            if re.match(r"\{\s*[^{}=]*?\s=\s", txt) or not txt.startswith("{"): continue
                            if seen_exp > min(ks):     # a binder before this gap is now implicit: positions shift
                                i = pos_in_gap.get(seen_exp, 0); pos_in_gap[seen_exp] = i + 1
                                nms = gaps.get(seen_exp, [])
                                if i < len(nms) and nms[i]:
                                    local.append((as_, ae_, "{" + nms[i] + " = " + txt[1:-1].strip() + "}", pos))
                                else: calls_ok = False
                    if calls_ok: edits.extend(local)
                for s, e, new, pos in sorted(edits, reverse=True):
                    t = t[:s] + new + t[e:]
                    sites.setdefault((line, d), []).append((f, t.count("\n", 0, s) + 1))
                texts[f] = t
        changed = [f for f in scope if texts[f] != snap[f]]
        print(f"round {rnd}: {len(accepted) - len(skipped)} definitions, {len(changed)} files touched")
        if dry:
            import difflib
            for f in changed:
                print("  ", f.relative_to(SRC))
                if "--show" in args:
                    for l in list(difflib.unified_diff(snap[f].split("\n"), texts[f].split("\n"), lineterm="", n=0))[2:]:
                        if not l.startswith("@@"): print("      ", l[:170])
            return
        for f in scope: f.write_text(texts[f])
        # --- typecheck touched files in dependency order
        names = {d for (_, d) in accepted}
        mention = [f for f in scope if f in changed or f in prev_changed
                   or any(occurrences(mask_comments(texts[f]), d) for d in names)]
        prev_changed = set(changed)
        todo = [p for p in order if p in mention]
        todo_set = set(todo)
        for p in todo:
            if last_ok.get(p) == texts[p]: continue      # unchanged since it last passed in this run
            for f in tm.iface(p): f.unlink()
        # --- discovery: check in parallel (dependency-respecting), not for timing
        from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
        results, failures, dead, done_ok = {}, [], set(), set()
        pending = [p for p in todo if last_ok.get(p) != texts[p]]
        done_ok |= {p for p in todo if last_ok.get(p) == texts[p]}
        running = {}
        with ThreadPoolExecutor(max_workers=WORKERS) as ex:
            while pending or running:
                for p in list(pending):
                    ds = [q for q in deps[p] if q in todo_set]
                    if any(q in dead for q in ds): dead.add(p); pending.remove(p); continue
                    if all(q in done_ok for q in ds):
                        running[ex.submit(tm.run, p)] = p; pending.remove(p)
                if not running: break
                fin, _ = wait(list(running), return_when=FIRST_COMPLETED)
                for fut in fin:
                    p = running.pop(fut); r = fut.result()
                    results[str(p.relative_to(SRC))] = r
                    if r["ok"]: done_ok.add(p); last_ok[p] = texts[p]
                    else: failures.append((p, r["err"])); dead.add(p)
        print(f"  discovery: {len(results)} checked, {len(failures)} failed", flush=True)
        failed = failures[0] if failures else None
        if not failures:
            # --- timing pass: sequential, fresh interfaces, in dependency order
            results = {}
            for p in todo:
                for f in tm.iface(p): f.unlink()
            for p in todo:
                r = tm.run(p); results[str(p.relative_to(SRC))] = r
                print(f"  {r['s']:5.1f}s {r['mb']}MB {'ok ' if r['ok'] else 'FAIL'} {p.relative_to(SRC)}", flush=True)
                if not r["ok"]: failures.append((p, r["err"])); break
            failed = failures[0] if failures else None
            last_ok = {}
        if not failed:
            Path(ROOT / "_scratch" / ("implicit-" + fn.replace("/", "_") + ".json")).write_text(json.dumps(results, indent=0))
            # performance gate against the baseline (confirmed by two more runs)
            base = json.loads((ROOT / "_scratch" / "baseline.json").read_text()) if (ROOT / "_scratch" / "baseline.json").exists() else {}
            worse = []
            for k, r in results.items():
                b = base.get(k)
                if not b: continue
                if r["s"] > b["s"] * 1.15 + 0.5 or (r["mb"] or 0) > (b["mb"] or 0) * 1.15 + 50:
                    ss, mm = [r["s"]], [r["mb"] or 0]
                    for _ in range(2):
                        rr = tm.run(SRC / k); ss.append(rr["s"]); mm.append(rr["mb"] or 0)
                    ss.sort(); mm.sort()
                    if ss[1] > b["s"] * 1.15 + 0.5 or mm[1] > b["mb"] * 1.15 + 50:
                        worse.append(f"{k}: {b['s']}s {b['mb']}MB -> {ss[1]}s {mm[1]}MB")
            if worse:
                for f in scope: f.write_text(snap[f])
                print("REGRESSION, all changes to this file rolled back:\n  " + "\n  ".join(worse))
                return
            names_kept = sorted(d for (l, d) in accepted if (l, d) not in skipped)
            print("done; kept", len(names_kept), "definitions;", len(changed), "files changed; left explicit:",
                  {d: notes.get(d) for (_, d) in list(skipped)} | {d: n for d, n in notes.items()})
            return
        # --- attribute the failures to definitions
        bad = set()
        for p, err in failures:
            ranges = []
            for m in re.finditer(re.escape(str(p)) + r":(\d+),\d+-(?:(\d+),)?\d+", err):
                l1 = int(m.group(1)); l2 = int(m.group(2) or l1); ranges.append((l1, l2))
            if "-v" in args: print(err[:1200])
            b1 = set()
            if err.startswith("TIMEOUT"):  # performance blow-up: blame everything touching p
                for (line, d), locs in sites.items():
                    if any(f == p for f, ln in locs) or p == path: b1.add((line, d))
                notes_t = "timeout: unification over implicits too slow"
                for (_, d) in b1: notes[d] = notes_t
                bad |= b1; continue
            near = lambda ln: any(l1 - 1 <= ln <= l2 + 1 for l1, l2 in ranges)
            for (line, d), locs in sites.items():
                if any(f == p and near(ln) for f, ln in locs): b1.add((line, d))
                if p == path and near(line): b1.add((line, d))
            if not b1:
                tl = texts[p].split("\n")
                for (line, d) in accepted:
                    if any(d in tl[ln - 1] for l1, l2 in ranges for ln in range(max(1, l1), min(len(tl), l2) + 1)): b1.add((line, d))
            if not b1:
                print("cannot attribute a failure in", p.relative_to(SRC), "; originals restored.\n", err[:1500])
                for f in scope: f.write_text(snap[f])
                return
            bad |= b1
        for f in scope: f.write_text(snap[f])
        print("  rolling back:", sorted(d for _, d in bad))
        for (line, d) in bad:
            notes[d] = "does not typecheck when implicit"; accepted.pop((line, d))
    print("gave up after 8 rounds")
main()
