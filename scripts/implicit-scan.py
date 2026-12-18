#!/usr/bin/env python3
"""Find explicit arguments that later explicit arguments determine.

A binder `(a : A)` is a candidate when the name `a` occurs in the type of a later explicit
binder of the same signature: then Agda can recover `a` from that argument, so it should be
implicit (Logic/Performance policy; see PLAN.md M19a). Binders that occur only in the result
type are NOT candidates: they are values the caller supplies.

Heuristic and syntactic: it reads signatures `name : type` and does not resolve names, so a
candidate is only a proposal. Level A: the name is a direct operand of a relation/operator or
type former in the later type (x ≈ y, p ⊩ φ, Locally P); level B: it occurs deeper (under a
function application), where inference may fail.

usage: implicit-scan.py [--files] [--module PATH] [--min-level A|B]
"""
import re, sys
from pathlib import Path
from collections import Counter, defaultdict

SRC = Path(__file__).resolve().parent.parent / "src"
TOK = re.compile(r"[^\s(){}⦃⦄;]+")
SIG = re.compile(r"^(\s*)((?:[^\s:(){}⦃⦄;]+\s+)*[^\s:(){}⦃⦄;]+)\s+:(\s|$)(.*)$")
SKIP_HEAD = ("variable", "open ", "import ", "module ", "record ", "data ", "field", "constructor",
             "infix", "postulate", "private", "instance", "syntax", "pattern", "mutual", "opaque",
             "{-#", "where", "abstract", "unfolding")

def strip(line):
    return re.sub(r"(^|\s)--(\s.*|$)", "", line)

def signatures(path):
    lines = path.read_text().split("\n")
    i = 0
    skip_indent = None   # inside a `field` or `data … where` block: signatures there are not definitions
    while i < len(lines):
        raw = strip(lines[i])
        ind0 = len(raw) - len(raw.lstrip())
        if skip_indent is not None and raw.strip() and ind0 <= skip_indent:
            skip_indent = None
        if skip_indent is None and (raw.strip() == "field" or re.match(r"\s*(data|record)\s", raw) and raw.rstrip().endswith("where") or re.match(r"\s*data\s", raw)):
            skip_indent = ind0
        if skip_indent is not None:
            i += 1; continue
        m = SIG.match(raw)
        if m and not raw.lstrip().startswith(SKIP_HEAD):
            indent = len(m.group(1))
            names = m.group(2).split()
            if any('_' in n for n in names): i += 1; continue
            body = [m.group(4)]
            j = i + 1
            while j < len(lines):
                nxt = strip(lines[j])
                if nxt.strip() == "":
                    break
                ind = len(nxt) - len(nxt.lstrip())
                if ind <= indent:
                    break
                body.append(nxt.strip())
                j += 1
            yield i + 1, names, " ".join(body)
            i = j
        else:
            i += 1

def split_top(text, seps=("→", "->")):
    """split at top-level arrows (outside brackets)"""
    parts, depth, cur, k = [], 0, [], 0
    while k < len(text):
        c = text[k]
        if c in "({⦃[": depth += 1
        elif c in ")}⦄]": depth -= 1
        if depth == 0 and any(text.startswith(s, k) for s in seps) and (k == 0 or text[k-1].isspace()):
            parts.append("".join(cur)); cur = []
            k += 1 if text[k] == "→" else 2
            continue
        cur.append(c); k += 1
    parts.append("".join(cur))
    return [p.strip() for p in parts]

def binders(typ):
    """yield (kind, [names], type_text) for each leading binder; kind in {'explicit','implicit','anon'}.
    The last yielded item has kind 'result'."""
    parts = split_top(typ)
    out = []
    for idx, part in enumerate(parts):
        last = idx == len(parts) - 1
        if last:
            out.append(("result", [], part)); break
        p = part
        p = re.sub(r"^∀\s*", "", p)
        # one or more bracketed groups: (a b : T) {c : U} ...  or bare names (after ∀)
        groups = re.findall(r"\(([^()]*?)\s:\s([^()]*(?:\([^()]*\)[^()]*)*)\)|\{([^{}]*?)\s:\s([^{}]*)\}|⦃([^⦃⦄]*?)\s:\s([^⦃⦄]*)⦄", p)
        consumed = re.sub(r"\(([^()]*?)\s:\s([^()]*(?:\([^()]*\)[^()]*)*)\)|\{([^{}]*?)\s:\s([^{}]*)\}|⦃([^⦃⦄]*?)\s:\s([^⦃⦄]*)⦄", "", p).strip()
        if groups and not consumed:
            for e_n, e_t, i_n, i_t, d_n, d_t in groups:
                if e_n: out.append(("explicit", e_n.split(), e_t))
                elif i_n: out.append(("implicit", i_n.split(), i_t))
                else: out.append(("implicit", d_n.split(), d_t))
        elif re.fullmatch(r"(\{[^{}]*\}\s*)+", p):
            out.append(("implicit", [], p))
        elif re.fullmatch(r"[^\s(){}]+(\s+[^\s(){}]+)*", part) and part.startswith("∀"):
            out.append(("explicit", part[1:].split(), "?"))  # ∀ a b → …: type unknown
        else:
            out.append(("anon", [], part))
    return out

def level(name, typ):
    """A if `name` is a direct operand at the top of `typ`, else B."""
    toks = TOK.findall(typ)
    if name not in toks: return None
    # direct operand: the type, outside parentheses, mentions name as a bare token
    depth, cur, bare = 0, [], set()
    for c in typ:
        if c in "({⦃[": depth += 1
        elif c in ")}⦄]": depth -= 1
        elif depth == 0: cur.append(c)
    outside = TOK.findall("".join(cur))
    return "A" if name in outside else "B"

def scan(path):
    res = []
    for line, names, typ in signatures(path):
        bs = binders(typ)
        for pos, (kind, ns, t) in enumerate(bs):
            if kind != "explicit": continue
            for n in ns:
                best = None
                for kind2, ns2, t2 in bs[pos+1:]:
                    if kind2 in ("explicit", "anon"):
                        lv = level(n, t2)
                        if lv and (best is None or lv < best): best = lv
                if best: res.append((line, names[0], n, best))
    return res

def main():
    args = sys.argv[1:]
    files = [SRC / args[args.index("--module") + 1]] if "--module" in args else sorted(SRC.rglob("*.agda"))
    minA = "--min-level" in args and args[args.index("--min-level") + 1] == "A"
    per_file = Counter(); levels = Counter(); rows = defaultdict(list)
    for f in files:
        for line, d, n, lv in scan(f):
            if minA and lv != "A": continue
            per_file[str(f.relative_to(SRC))] += 1; levels[lv] += 1
            rows[str(f.relative_to(SRC))].append((line, d, n, lv))
    if "--module" in args or "--files" in args:
        for f, rs in rows.items():
            for line, d, n, lv in rs: print(f"{f}:{line}: {d}  binder {n}  [{lv}]")
    else:
        print("total", sum(per_file.values()), dict(levels), "in", len(per_file), "of", len(files), "files")
        for f, c in per_file.most_common(25): print(f"{c:4d} {f}")
if __name__ == "__main__":
    main()
