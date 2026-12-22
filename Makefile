AGDA ?= agda
# Typechecking must never use more than 2 GB of RAM (PLAN.md §1a), unless RAMLIMIT=0.
RAMLIMIT ?= 2G
ifeq ($(RAMLIMIT),0)
AGDA_RTS :=
else
# -c (compacting GC) keeps each aggregate (src/Everything/*.agda) under the limit.
AGDA_RTS ?= +RTS -M$(RAMLIMIT) -c -RTS
endif
AGDA_FILES := $(shell find src agda-internal-logic/src -name '*.agda')

.PHONY: check layout progress clean html htmlserve

# Full check: every module must be hole-free and pass --safe.
# A module still marked WIP (OPTIONS --allow-unsolved-metas) fails here with
# "Cannot set OPTIONS pragma --allow-unsolved-metas with safe flag".
# One Agda process per module (scripts/check-each.py): a single process
# checking everything from cold goes over the 2 GB limit.
check: layout
	python3 scripts/check-each.py $(AGDA) $(AGDA_RTS) --safe

# Work-in-progress check: no --safe, so WIP modules with open holes load.
# (--allow-unsolved-metas cannot be passed on the command line: it would
# clash with the --safe pragma in every stdlib module.)
# The three aggregates are checked one at a time: src/Everything.agda, which
# imports all three, needs more than 2 GB in one process.
EVERYTHING_PARTS := src/Everything/Abstract.agda src/Everything/Categorical.agda src/Everything/Setoids.agda
progress:
	for f in $(EVERYTHING_PARTS); do $(AGDA) $(AGDA_RTS) $$f || exit 1; done

# Renders from src/Everything.agda, which needs more than 2 GB in one process:
# run it as `make html RAMLIMIT=0` (as CI does).
# Rebuild when any source changes; Everything.html is rewritten on every run
# (the html/ directory's own mtime does not track overwritten pages).
html: html/Everything.html
html/Everything.html: check $(AGDA_FILES)
	$(AGDA) --html --html-dir ./html $(AGDA_RTS) src/Everything.agda

htmlserve: html
	python -m http.server 8888 --directory ./html

clean:
	find . -name '_build' -type d -prune -exec rm -rf {} +

# Layout guard: the stdlib-only side must not import Categories.*; the internal
# logic (agda-internal-logic/) must not contain modules under other namespaces,
# and must not import any module that lives in src/ (it may become a library of
# its own, and Agda does not stop such an import).
layout:
	@bad=0; for m in $$(find agda-internal-logic/src -name '*.agda' -exec sed 's/--.*//' {} + \
	    | grep -oE '(^|[[:space:]])import[[:space:]]+[^[:space:];()]+' | awk '{print $$NF}' | sort -u); do \
	  if [ -e "src/$$(printf '%s' "$$m" | tr . /).agda" ]; then \
	    grep -rnF "import $$m" agda-internal-logic/src; bad=1; fi; done; \
	if [ $$bad = 1 ]; then echo "layout: agda-internal-logic must not import from src/"; exit 1; fi
	@if find agda-internal-logic/src -name '*.agda' | grep -vE '^agda-internal-logic/src/Categories/Internal(\.agda$$|/)'; then \
	  echo "layout: agda-internal-logic holds only Categories.Internal"; exit 1; fi
	@if grep -rnE '^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+Categories\.' src/Data/Real; then \
	  echo "layout: src/Data/Real must not import Categories.*"; exit 1; fi
	@if grep -rnE '^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+(Data\.Rational|Categories\.|Reals\.)' src/Data/Real/Abstract; then \
	  echo "layout: src/Data/Real/Abstract must be stdlib-only (no Data.Rational, Categories.*, Reals.*)"; exit 1; fi
	@if grep -rnE '^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+Data\.Real\.' src/Data/Real/Abstract | grep -v 'import[[:space:]]*Data\.Real\.Abstract'; then \
	  echo "layout: src/Data/Real/Abstract may import only Data.Real.Abstract.* from this library"; exit 1; fi
	@if grep -rnE '^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+(Algebra\.Solver|Tactic\.)' src/Data/Real/Abstract | grep -v '^src/Data/Real/Abstract/Solver/Ring\.agda:'; then \
	  echo "layout: in src/Data/Real/Abstract only Solver/Ring.agda may import Algebra.Solver.* or Tactic.*"; exit 1; fi
