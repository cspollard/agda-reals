#!/usr/bin/env python3
"""Typecheck every module reachable from the aggregates in ROOTS, and every
module of agda-internal-logic, one Agda process per module, in dependency order.

src/Everything.agda imports all three aggregates, but checking it in one
process needs more than 2 GB, so it is not a root (it is only used for
`make html RAMLIMIT=0`).

A single Agda process checking the whole library from cold keeps memory
from every module it has checked and goes over the 2 GB limit (PLAN.md §1a),
even though each module stays well under it on its own. With one process
per module, each process only loads the interfaces of its dependencies.

Usage: check-each.py AGDA [AGDA_ARGS...]   (e.g. agda +RTS -M2G -RTS --safe)
"""
import re, subprocess, sys, time
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
SRC = TOP / "src"
LOGIC = TOP / "agda-internal-logic" / "src"
IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([^\s;()]+)", re.M)

def path_of(mod):
    for src in (SRC, LOGIC):
        p = src / (mod.replace(".", "/") + ".agda")
        if p.exists():
            return p
    return None

order, seen = [], set()
def visit(p):
    if p in seen:
        return
    seen.add(p)
    text = re.sub(r"--.*", "", p.read_text())
    for m in IMPORT.findall(text):
        q = path_of(m)
        if q:
            visit(q)
    order.append(p)

ROOTS = ["Everything/Abstract.agda", "Everything/Categorical.agda",
         "Everything/Setoids.agda"]
for root in ROOTS:
    visit(SRC / root)
# Every module of the logic library, whether or not this library imports it.
for p in sorted(LOGIC.rglob("*.agda")):
    visit(p)
cmd = sys.argv[1:]
for p in order:
    t = time.time()
    r = subprocess.run(cmd + [str(p)], capture_output=True, text=True)
    rel = p.relative_to(TOP)
    if r.returncode != 0:
        sys.stdout.write(r.stdout + r.stderr)
        print(f"FAILED: {rel}")
        sys.exit(r.returncode)
    print(f"{time.time() - t:6.1f}s  {rel}", flush=True)
