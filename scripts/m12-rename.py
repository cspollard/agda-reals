#!/usr/bin/env python3
"""M12 library layout: rename modules (git mv) and rewrite references.

Usage: m12-rename.py [--dry-run]
Idempotent: files already moved are skipped, rewrites only touch old names.
Operates on the repository containing this script.
"""
import re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
DRY = "--dry-run" in sys.argv

# old module prefix -> new module prefix (segment-wise longest-prefix match)
PREFIXES = {
    "Reals.Bishop": "Data.Real.Bishop",
    "Reals.Rational": "Data.Real.Rational",
    "Reals.Specification": "Categories.Object.Reals.Specification",
    "Reals.Construction": "Categories.Object.Reals.Construction",
    "Reals.Properties": "Categories.Object.Reals.Properties",
    "Reals.Analysis": "Categories.Object.Reals.Analysis",
    "Reals.RingSolver": "Data.Real.Algebra.Solver.Ring",
}  # Reals.Instance.* is deliberately absent: it stays.


def new_name(mod):
    parts = mod.split(".")
    for k in range(len(parts), 0, -1):
        pre = ".".join(parts[:k])
        if pre in PREFIXES:
            return ".".join([PREFIXES[pre]] + parts[k:])
    return mod


# --- file moves -----------------------------------------------------------
moves = []
for p in sorted(SRC.rglob("*.agda")):
    mod = ".".join(p.relative_to(SRC).with_suffix("").parts)
    nm = new_name(mod)
    if nm != mod:
        moves.append((mod, nm))
print(f"{len(moves)} modules to move")
for old, new in moves:
    print(f"  {old} -> {new}")
    if not DRY:
        dst = SRC / (new.replace(".", "/") + ".agda")
        dst.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "mv", str(SRC / (old.replace(".", "/") + ".agda")), str(dst)],
                       check=True, cwd=ROOT)

# --- reference rewrites ---------------------------------------------------
alt = "|".join(sorted((re.escape(k) for k in PREFIXES), key=len, reverse=True))
# Agda: a dotted name delimited by whitespace/punctuation, not preceded by '.'
AGDA_RE = re.compile(r'(?<![^\s;(){}@"`\'])(' + alt + r')(?=$|[\s.;(){}@"`])', re.M)
# Docs: lenient on the left (not part of a longer word/path)
DOC_RE = re.compile(r'(?<![\w.])(' + alt + r')(?![\w])')
slash = {k.replace(".", "/"): v.replace(".", "/") for k, v in PREFIXES.items()}
salt = "|".join(sorted((re.escape(k) for k in slash), key=len, reverse=True))
SLASH_RE = re.compile(r'(?<![\w/])(' + salt + r')(?![\w])')


SRC_SLASH_RE = re.compile(r'src/(' + salt + r')(?![\w])')


def rewrite(text, doc):
    text = (DOC_RE if doc else AGDA_RE).sub(lambda m: PREFIXES[m.group(1)], text)
    if doc:
        # src/Reals/X paths (e.g. file:// links) first, then bare Reals/X paths
        text = SRC_SLASH_RE.sub(lambda m: "src/" + slash[m.group(1)], text)
        text = SLASH_RE.sub(lambda m: slash[m.group(1)], text)
    return text


targets = [(p, False) for p in SRC.rglob("*.agda")]
targets += [(ROOT / n, True) for n in ["PLAN.md", "Logic.md", "Audit.md", "README.md", "Performance.md",
                                       "Makefile", "scripts/check-each.py"] if (ROOT / n).exists()]
for p, doc in targets:
    t = p.read_text()
    n = rewrite(t, doc)
    if n != t:
        print(f"rewrite {p.relative_to(ROOT)}")
        if not DRY:
            p.write_text(n)
