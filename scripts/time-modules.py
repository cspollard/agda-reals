#!/usr/bin/env python3
"""Per-module typecheck time and peak memory, for before/after comparisons.

  time-modules.py full  OUT.json            wipe the interfaces, check every module once
                                            (one Agda process per module, dependency order)
  time-modules.py some  OUT.json MOD...     re-check just these modules (paths relative to
                                            src, e.g. Data/Real/Abstract/Erf.agda), in
                                            dependency order; their interfaces are removed
                                            first, the interfaces of everything else are kept
  time-modules.py dependents OUT.json MOD   MOD and every module that imports it, directly
                                            or not
  time-modules.py cmp BASE.json NEW.json    print modules whose time or memory moved by more
                                            than 15% and 0.5 s / 50 MB, and any new failure
Agda is run as in `make check`: +RTS -M2G -c, --safe.
"""
import json, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
BUILD = ROOT / "_build"
IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([^\s;()]+)", re.M)
ROOTS = ["Everything/Abstract.agda", "Everything/Categorical.agda", "Everything/Setoids.agda"]

def path_of(mod):
    p = SRC / (mod.replace(".", "/") + ".agda")
    return p if p.exists() else None

def graph():
    order, seen, deps = [], set(), {}
    def visit(p):
        if p in seen: return
        seen.add(p)
        text = re.sub(r"--.*", "", p.read_text())
        ds = [q for m in IMPORT.findall(text) if (q := path_of(m))]
        deps[p] = ds
        for q in ds: visit(q)
        order.append(p)
    for r in ROOTS: visit(SRC / r)
    return order, deps

def iface(p):
    rel = p.relative_to(SRC).with_suffix(".agdai")
    return list(BUILD.glob(f"*/agda/src/{rel}"))

TIMEOUT = 150  # s; baseline slowest module is 33 s

def run(p):
    t = time.time()
    try:
        r = subprocess.run(["/usr/bin/time", "-l", "agda", "+RTS", "-M2G", "-c", "-RTS", "--safe", str(p)],
                           capture_output=True, text=True, cwd=ROOT, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        subprocess.run(["pkill", "-f", f"agda .*{p}"])
        return {"s": TIMEOUT, "mb": None, "ok": False, "err": f"TIMEOUT after {TIMEOUT}s"}
    el = time.time() - t
    m = re.search(r"(\d+)\s+maximum resident set size", r.stderr)
    return {"s": round(el, 1), "mb": round(int(m.group(1)) / 2**20) if m else None,
            "ok": r.returncode == 0, "err": "" if r.returncode == 0 else (r.stdout + r.stderr)[:8000]}

def go(out, mods, wipe_all=False):
    order, deps = graph()
    if wipe_all:
        shutil.rmtree(BUILD, ignore_errors=True)
    todo = [p for p in order if p in mods]
    for p in todo:
        for f in iface(p): f.unlink()
    res = {}
    for p in todo:
        rel = str(p.relative_to(SRC))
        res[rel] = run(p)
        print(f"{res[rel]['s']:6.1f}s {res[rel]['mb']}MB {'ok ' if res[rel]['ok'] else 'FAIL'} {rel}", flush=True)
        Path(out).write_text(json.dumps(res, indent=0))
        if not res[rel]["ok"]:
            print(res[rel]["err"]); break
    return res

def main():
    cmd, out, *rest = sys.argv[1:]
    order, deps = graph()
    if cmd == "full":
        go(out, set(order), wipe_all=True)
    elif cmd == "some":
        go(out, {SRC / m for m in rest})
    elif cmd == "dependents":
        target = SRC / rest[0]
        rdeps = {p: set() for p in order}
        for p, ds in deps.items():
            for q in ds: rdeps[q].add(p)
        seen, st = set(), [target]
        while st:
            p = st.pop()
            if p in seen: continue
            seen.add(p); st.extend(rdeps[p])
        go(out, seen)
    elif cmd == "cmp":
        a, b = json.loads(Path(out).read_text()), json.loads(Path(rest[0]).read_text())
        for k, n in b.items():
            o = a.get(k)
            if not n["ok"]: print("FAIL", k); continue
            if not o: print("new ", k, n["s"], "s", n["mb"], "MB"); continue
            ds, dm = n["s"] - o["s"], (n["mb"] or 0) - (o["mb"] or 0)
            if (abs(ds) > 0.5 and abs(ds) > 0.15 * o["s"]) or (abs(dm) > 50 and abs(dm) > 0.15 * (o["mb"] or 1)):
                print(f"{k}: {o['s']}s {o['mb']}MB -> {n['s']}s {n['mb']}MB")
if __name__ == "__main__":
    main()
