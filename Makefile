AGDA ?= agda

.PHONY: check progress clean

# Full check: every module must be hole-free and pass --safe.
# A module still marked WIP (OPTIONS --allow-unsolved-metas) fails here with
# "Cannot set OPTIONS pragma --allow-unsolved-metas with safe flag".
check:
	$(AGDA) --safe src/Everything.agda

# Work-in-progress check: no --safe, so WIP modules with open holes load.
# (--allow-unsolved-metas cannot be passed on the command line: it would
# clash with the --safe pragma in every stdlib module.)
progress:
	$(AGDA) src/Everything.agda

clean:
	find . -name '_build' -type d -prune -exec rm -rf {} +
