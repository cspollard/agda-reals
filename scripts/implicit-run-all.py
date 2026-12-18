#!/usr/bin/env python3
"""Run implicit-apply.py on every file with candidates, in dependency order (leaves first).
usage: implicit-run-all.py LEVEL [START_AFTER_FILE]   (output: one summary block per file)"""
import importlib.util, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
def load(name, fn):
    sp = importlib.util.spec_from_file_location(name, ROOT / "scripts" / fn)
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m
tm, sc = load("tm", "time-modules.py"), load("sc", "implicit-scan.py")
level = sys.argv[1]
order, _ = tm.graph()
files = [str(p.relative_to(tm.SRC)) for p in order]
if len(sys.argv) > 2: files = files[files.index(sys.argv[2]) + 1:]
for f in files:
    cands = [c for c in sc.scan(tm.SRC / f) if level == "B" or c[3] == "A"]
    if not cands: continue
    print(f"=== {f}  ({len(cands)} candidate binders)", flush=True)
    r = subprocess.run(["python3", "-u", str(ROOT / "scripts" / "implicit-apply.py"), f, "--level", level],
                       capture_output=True, text=True, cwd=ROOT)
    out = r.stdout.strip().splitlines()
    # keep the output short: the last 6 lines
    print("\n".join(out[-6:]), flush=True)
    if r.returncode != 0: print(r.stderr[-800:], flush=True)
