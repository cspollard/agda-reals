# LogiSplit: extracting the internal logic into a separate library

Proposal (2026-12-21) for splitting the general categorical internal logic (and optionally the generic first-order theory framework from M21) out of `agda-reals` into a standalone `--without-K --safe` Agda library.

**Phase 1 is done** (2026-12-21): Tier 1, Tier 1b (Option A) and Tier 2 form one hierarchy,
`Categories.Internal.*`, guarded by `make layout`; see `PLAN.md` M22. The module paths below
are the ones from before that move. The rest of this file is kept as the record of the
proposal and is not updated.

**Phase 2 was done and then partly undone** (2026-12-22): the logic keeps its own folder, but
is part of `agda-reals` again until it is wanted elsewhere; `make layout` forbids it to import
from `src/`. It had done §6 steps 2–4, with
these decisions of §5: (1) a second library in this repository; (2) keep
`Categories.Internal.*`; (3) Option A; (4) the theory framework is included; (5) the docs stay at
the repository root until there is a separate repository.

## 1. Goal

Factor out the reusable, domain-independent infrastructure so that:

- other `--without-K --safe` developments on top of `agda-categories` 0.3.0 can depend on the internal logic without pulling in real numbers, `ℚ`, or `Data.Real.*`;
- `agda-reals` becomes a consumer of that library (`depend: standard-library-2.3 agda-categories agda-internal-logic`);
- the extracted modules remain close to `agda-categories` conventions so they can still be upstreamed unchanged (PLAN §1a, §6).

## 2. Verified dependency boundary

Checking all imports from `src/Categories/Internal/` and `src/Categories/Internal.agda` shows that the core already has **zero** dependencies on `Reals.*`, `Data.Real.*`, or `agda-reals`'s algebraic/real objects (`CommutativeRing`, `OrderedField`, `Integers`, `Rationals`, `Boolean`). Every import comes from `agda-categories` or `stdlib`, with exactly two local exceptions:

- `Categories.Internal.Induction` imports `Categories.Object.NaturalNumbers.Recursion`
- `Categories.Internal.Tutorial` imports `Categories.Object.NaturalNumbers.Arithmetic`

Neither `NaturalNumbers.Recursion` nor `NaturalNumbers.Arithmetic` imports `Categories.Internal.*`; both depend only on `agda-categories`. (By contrast, `NaturalNumbers.Order` and `NaturalNumbers.Division` import `Categories.Internal.Logic` and `Categories.Object.Boolean`, so they belong on the `agda-reals` side.)

In the M21 pilot (`src/Categories/Object/Algebra/Pilot/Heyting/`), the framework core is likewise clean: only `Wrappers.agda` and `WrappersHeyting.agda` import `Categories.Object.OrderedField` (for `OrderedField` and `CommutativeRing`).

## 3. Proposed module boundaries

### Tier 1 — Core internal logic (move as-is, ~2,748 LOC)

Pure `agda-categories` + `stdlib` dependencies; no local dependencies outside `Categories.Internal.*`:

| Module | LOC | Role |
|---|---:|---|
| `Categories.Internal.Image` | 258 | Image factorisation, regular epis |
| `Categories.Internal.Subobject.Base` | 136 | `Sub`, forcing, covers, local character |
| `Categories.Internal.Subobject.Lattice` | 465 | `⊤ ⊥ ∧ ∨ ∃`, pullback, forcing clauses |
| `Categories.Internal.Subobject.Heyting` | 160 | `⇒`, `∀` in Heyting categories |
| `Categories.Internal.Cover` | 163 | Cover algebra (`idᶜ`, `_⊙_`, descent, gluing) |
| `Categories.Internal.Local` | 313 | Gluing, `Stable`, `Locally`, `glueᴸ`, `Descends`, `Refute` |
| `Categories.Internal.Logic` | 117 | Main entry point / re-export; `Eqₛ`, `⊩-Eq`, `⊩-¬`, `⊩-⁂` |
| `Categories.Internal.Term` | 118 | Terms `Tm` over a stage, `⟦_⟧`, restriction |
| `Categories.Internal.Formula` | 550 | Contexts, `Fm`/`Fmᴴ`, `⟦_⟧ᶠ`, `_⊨_`, soundness, `⟪_⟫` |
| `Categories.Internal.PowerObject` | 106 | Power objects in Kripke–Joyal form |
| `Categories.Internal.Sequence` | 87 | Sequence objects `X^N`, effective quotients, `CountableChoice` |
| `Categories.Internal.Instance.Setoids` | 250 | Sanity check: the logic of `Setoids` is pointwise |
| `Categories.Internal` | 25 | Index module (updated to match included submodules) |

### Tier 1b — PNNO induction seam (188 LOC + 2 small helpers)

- `Categories.Internal.Induction` (113 LOC) → depends on `Categories.Object.NaturalNumbers.Recursion`
- `Categories.Internal.Tutorial` (75 LOC) → depends on `Categories.Object.NaturalNumbers.Arithmetic`

Two options:

- **Option A (recommended):** include `Categories.Object.NaturalNumbers.Recursion` and `Categories.Object.NaturalNumbers.Arithmetic` in the extracted library so `Induction` and `Tutorial` stay with the logic.
- **Option B:** keep `Induction` (and `Tutorial`) in `agda-reals` so the extracted library contains no `Categories.Object.NaturalNumbers.*` modules.

### Tier 2 — First-order theory framework (optional, promote from M21 `Pilot/Heyting/`)

If promoted out of `Pilot/`, the split is already clean:

- **Move into the logic library (generic, no `OrderedField`):**
  - `Syntax` (signatures, `HFm` over `coh | hey`, `HTheory`, `NTheory`)
  - `Semantics.Core`, `Semantics` (`Struct`, `fmᶠ`, `Model`, `Models T`, `_⇛_`, `forget`)
  - `Embedding` (`coh→hey` model equivalence)
  - `Negative`, `Negative.Heyting` (stage-wise `Refute` satisfaction; `NModels ≃ Models`)
  - `HeytingFunctor`, `Functorial.Terms`, `Functorial.Forcing`, `Functorial` (`CoherentF`, `HeytingF`, `liftModels`)
- **Keep in `agda-reals` (domain examples and wrappers):**
  - `Examples` (or split `CommRingT` out if desired; `OrderedFieldN`/`OrderedFieldT` stay with `OrderedField`)
  - `Wrappers`, `WrappersHeyting` (import `Categories.Object.OrderedField`)
- **Keep in `agda-reals` (historical/experimental):**
  - `Pilot/{Layered,LayeredIrrel,Theory,TheoryIrrel,Functorial,Examples,Wrappers}.agda`

### Stays in `agda-reals`

- `Data.Real.*` (already stdlib-only, guarded by `make layout`)
- `Categories.Object.{Boolean,NumberObjects,Numbers,Algebra,CommutativeRing,Integers*,Rationals*,OrderedField*,Reals*}`
- `Categories.Object.NaturalNumbers.{Order,Division}`
- `Reals.Instance.Setoids.*`

## 4. Layout guards

Add a guard in the extracted library's `Makefile` (analogous to `agda-reals`'s `make layout`):

- Nothing in the extracted library imports `Data.Real.*`, `Reals.*`, or `Categories.Object.{Boolean,NumberObjects,Numbers,Algebra,CommutativeRing,Integers,Rationals,OrderedField,Reals}`.
- Under Option B, nothing in the extracted library imports `Categories.Object.NaturalNumbers.*`.
- If Tier 2 is included, the generic theory modules import only `agda-categories`, `stdlib`, and `Categories.Internal.*`.

## 5. Open decisions

1. **Library name and package layout:** start with a second `.agda-lib` file in this monorepo (e.g. `agda-internal-logic.agda-lib` with its own `src/` root) before deciding whether to spin out a separate repository.
2. **Module namespace:** keep `Categories.Internal.*` (zero import churn for `agda-reals` and upstream-ready for `agda-categories`) vs. introducing a prefixed namespace.
3. **PNNO seam:** Option A (bundle `NaturalNumbers.{Recursion,Arithmetic}`) vs. Option B (keep `Induction` and `Tutorial` in `agda-reals`).
4. **Tier 2 scope:** extract Tier 1 (+ 1b) first, or promote the M21 Heyting/coherent/negative-fragment framework at the same time.
5. **Docs:** whether `Logic.md` and `Tutorial.md` move with the extracted library (with `agda-reals`-specific sections linked back or trimmed).

## 6. Suggested migration sequence

1. Resolve the open decisions in §5.
2. Introduce a second `.agda-lib` (in-repo first) containing Tier 1 (and Tier 1b under Option A), keeping `Categories.Internal.*` names unchanged.
3. Add `agda-internal-logic` to `agda-reals.agda-lib` and remove moved files from `agda-reals`'s `src/`.
4. Verify `make layout` and `make check` on both libraries separately under `--without-K --safe` and `+RTS -M2G -c -RTS`.
5. Optionally follow up with Tier 2 (promoting the M21 framework core out of `Pilot/Heyting/`) and moving into a standalone repository.
