# Audit of `agda-reals`, 2026-12-22

Audited at commit `8775bd2`. The previous audit (2026-12-05, 95 source files) is in this
file's git history. Its findings are resolved, except that `Bishop/Completeness` still has no
limit laws for products; the conventions it settled are in PLAN.md §6.

**What was checked.** All documents; repository-wide searches for unsafe features,
reachability from `Everything`, imports and instances; and a clean `make check` from a fresh
copy. The proofs were not reviewed line by line: with about 65,000 lines of Agda, correctness
of the proofs rests on the typechecker, and this audit does not independently review whether
each definition says what its name suggests.

## 1. What works well

- **Soundness.** All 286 modules are `--without-K --safe`. There are no postulates, holes,
  `rewrite`, termination pragmas or instance declarations of our own. Every module is
  reachable from `Everything`.
- **Clear layering, checked by `make layout`.** The logic imports nothing from `src/`;
  `Data.Real` imports no categories; `Data.Real.Abstract` is stdlib-only.
- **Specification by universal property**, with both the predicate and the initial/terminal
  forms, and converses between them. Downstream code takes any rationals or reals object.
- **A working performance discipline.** The 2 GB and one-minute budgets, and a detailed
  record of what broke them ([Performance.md](Performance.md)).
- **Honest record-keeping.** PLAN.md states deviations and deferrals for each milestone.
- **Self-contained logic.** Forcing, `Locally`, formulas with soundness, and `do`-notation
  in any regular extensive category, with no Ω. This is reusable beyond the reals.

## 2. What does not work well

In rough order of importance.

1. **The Dedekind construction has no model.** Nothing provides `PowerObject`, so
   `Construction/Dedekind`, `MaxDedekind` and `SupDedekind` are never instantiated. Their
   theorems are conditional on assumptions that are not shown here to be satisfiable
   together. (A topos with an NNO satisfies them mathematically; that is not formalised.)
   *Since the audit:* the Dedekind **specification** has a model (M24: Bishop's reals in
   Setoids, `Reals.Instance.Setoids.Dedekind`).
2. **Two analysis developments side by side.** `Categories.Object.Reals.Analysis` (about
   11,700 lines) and `Data.Real.Abstract` (about 13,100) each have series, `exp`, power
   series and intermediate-value results. The bridge runs one way, from abstract structures
   to objects in Setoids. On Bishop's reals this gives **two exponentials**
   (`Data.Real.Bishop.Instances.exp` and `Reals.Instance.Setoids.BishopExp.exp`), with no
   lemma that they agree, and `log` only for the second. The internal-parity list in PLAN.md
   grows with every abstract milestone.
3. **Nothing shows that the reals compute.** No module evaluates a real number to any
   precision, and key proofs are `opaque`. "Usable as a setoid-level library" is untested as
   far as running anything goes.
4. **The budgets are not enforced.** `check-each.py` does not fail on a slow module. CI runs
   with `RAMLIMIT=0`, only on pushes to `main`, never on pull requests.
5. **CI and local versions differed.** Fixed on 2026-12-24: CI uses agda-categories 0.3.0, as
   locally.
6. **The two-library split cost more than it gave** (`8775bd2`). The new library had to be
   registered by hand, so an existing checkout stopped building, and it did not stop the logic
   importing `agda-reals` when Agda ran from the repository root. It was merged back,
   and on 2026-12-24 became the submodule `lib/agda-logic`, which needs no registration and is
   checked from its own folder ([LogiSplit.md](LogiSplit.md)).
7. **Material the docs cite sits outside the build.** The proof prototypes behind
   [LogicDSL.md](https://github.com/cspollard/agda-logic/blob/main/LogicDSL.md) are tracked under `_scratch/LogicDSL/` but not covered by
   `make check`. The benchmark script behind Performance.md's irrelevance table
   (`_scratch/IrrelExp/gen.py`) is untracked.
8. **Experiments left in the main tree.** `Algebra/Pilot/` is about 3,000 lines. The
   equational pilots are superseded by `Internal.Theory`, and nothing outside the pilot index
   uses any of them.
9. **Proofs are heavy.** Restriction and cover bookkeeping dominate (Logic.md §4;
   LogicDSL.md). `do`-notation exists but almost no proof uses it, and the prototype with
   readable proofs is not shorter.
10. **PLAN.md is hard to use as a plan.** It is about 1,900 lines, mostly a completion log,
    and had no statement of current state or next step (§5.0 now adds one).

## 3. How to improve

The proposals, with an order, are in PLAN.md §5.0.1: a Dedekind model (Dedekind
completeness of Bishop's reals is now done), a study of how to
model the Dedekind construction, one exponential, enforced budgets and pinned versions in CI,
keeping the abstract layer separable, and three housekeeping decisions.

## 4. Build

`make check` on a fresh copy of the one-library layout passes (2026-12-22): 285 modules,
every `.agda` file except `src/Everything.agda` (not a root, by design), under `--safe` with a
2 GB heap limit. The slowest module took 37.5 s
(`Categories.Object.Reals.Properties.ProductPoints`), so all are under a minute.

The run was interrupted once by a full disk and resumed. The per-module times add up to about
40 minutes, against the 19 recorded earlier. The disk was nearly full and other work was
running, so this is not a benchmark, but the figure is worth re-measuring.
