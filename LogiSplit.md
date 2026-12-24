# LogiSplit: the internal logic as its own repository, `agda-logic`

**Done, 2026-12-24.** [agda-logic](https://github.com/cspollard/agda-logic) is published, and `agda-reals` uses it as
the submodule `lib/agda-logic`. Left over: step 5. To change the logic or move the pinned commit, see
[Afterwards](#afterwards-changing-the-logic-and-moving-the-pin). The rest is the plan as carried out.

Move `agda-internal-logic/` to a repository `agda-logic`, and use it here
as a git submodule at a pinned commit. The proposal of 2026-12-21 and what became of it are kept
[below](#record-the-proposal-of-2026-12-21).

## Why now, after merging it back on 2026-12-22

The planned chain of libraries is `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`
(`OtherLibrariesPlan.md` in `qbs`). That document puts this split last, "when a second library wants it".
None does yet, so the gain today is a separate identity, history and documentation, not a shared dependency.
It is still reasonable to do it now:

- **The first split failed on registration** (`Audit.md`, item 6): the library had to be registered by hand.
  With a submodule whose `src` is on our include path, nothing is registered.
- **The boundary is clean.** The logic imports only stdlib and agda-categories.
- **The logic is quiet.** Four of the six M23 commits to it also changed `src/`, and each would have
  needed two commits and a new pin. M23 is now concluded except for migrating files as they are altered.

The cost is that two-step commit whenever the proof language changes together with a proof here. If that
becomes frequent, it is the sign that the split was too early.

## Decisions

| Question | Decision |
|---|---|
| Repository | `github.com/cspollard/agda-logic`, public, MIT, like this one |
| Library name; modules | `agda-logic`; still `Categories.Internal.*`, so no import changes |
| Where it is mounted | `lib/agda-logic`, as `agda-mlir` mounts `lib/agda-reals` |
| How it is found | `include: src lib/agda-logic/src`, **not** `depend: agda-logic` |
| Submodule URL | https, so that CI and other people need no ssh key |
| History | kept, with `git filter-repo` |
| Documents | `Tutorial.md`, `Logic.md`, `LogicDSL.md` move; `Logic.md` §6 (the audit of ℚ and ℝ) stays here |
| Scratch | `_scratch/Numberless/` moves to `examples/`, since it needs only the logic; `_scratch/LogicDSL/` and `_scratch/FactCost/` stay |

## What the rehearsal showed (2026-12-24, in a throwaway clone)

- History extraction gives 64 commits and a `src/` identical to ours; `git log --follow` works across the renames.
- All the logic's modules check on their own from cold, with `--safe` and 2 GB, in about 2 minutes. So do
  the four `Numberless` files. Here, `NaturalNumbers.Order` and `OrderedField.Named` check against the
  submodule. **Not run:** the full `make check` with the submodule.
- Without the submodule, a library that depends on `agda-reals` can still use `Data.Real.Abstract` (tested
  on `Archimedean`). Categorical modules fail with "failed to find `Categories.Internal.Logic`".
- **The split does not enforce the boundary by itself.** Run from this repository's root, Agda accepts a logic
  module that imports from `src/`. Run from `lib/agda-logic`, it rejects it. So the logic must be
  checked from its own folder, and `make layout` keeps its guard.
- Two copies of the logic in one project fail with "Ambiguous module name". Registering the copy
  inside `agda-reals` works.
- A new git worktree has an empty submodule until `git submodule update --init`, and
  `git worktree remove` then needs `--force`.

## Steps

Stop after any step that fails; until step 4 is pushed, `main` here is unaffected.

**1. Extract**, in a fresh clone outside this repository (`filter-repo` rewrites history):

```bash
git clone --no-local --single-branch -b main ~/Math/agda-reals ~/Math/agda-logic
```

then in `~/Math/agda-logic`, in zsh:

```zsh
H=src/Categories/Object/Algebra/Pilot/Heyting; N=src/Categories/Object/NaturalNumbers
A=(); for f in Syntax Semantics Semantics/Core Embedding Negative Negative/Heyting \
  HeytingFunctor Functorial Functorial/Terms Functorial/Forcing; do A+=(--path $H/$f.agda); done
git filter-repo --path agda-internal-logic/ --path src/Categories/Internal.agda \
  --path src/Categories/Internal/ --path $N/Recursion.agda --path $N/Arithmetic.agda $A \
  --path _scratch/Numberless/ --path Tutorial.md --path Logic.md --path LogicDSL.md --path LICENSE \
  --path-rename agda-internal-logic/: --path-rename _scratch/Numberless/:examples/
```

*Check:* `diff -r src ~/Math/agda-reals/agda-internal-logic/src` prints nothing.

**2. Make it a library**, in one commit there:
- `agda-logic.agda-lib`: `depend: standard-library-2.3 agda-categories`, `include: src`.
- `.gitignore`; a `Makefile` with `check` (one process per module, `--safe`, 2 GB, `examples/` included, with
  `-i examples`)
  and a `layout` that allows only `Categories.Internal`; CI running `make check` on pushes and pull
  requests, with agda-categories at v0.3.0 (`02be9337`).
- `README.md`: no longer "not yet a library"; how to use it as a submodule; the namespace.
- Documents: `agda-internal-logic/src/` becomes `src/`, `_scratch/Numberless/` becomes `examples/`; links to
  files that stay here (`PLAN.md`, `Performance.md`, `src/Categories/Object/…`) become URLs; remove
  `Logic.md` §6 and the rows of §7 about ℚ and ℝ.

*Check:* `make check` there.

**3. Publish**: create the GitHub repository and push. *Check:* CI is green. This is the one step that is public, so
it needs the user's go-ahead.

**4. Switch over**, in one commit here, on a branch:
- `git rm -r` `agda-internal-logic/`, `_scratch/Numberless/` and the three documents. Put `Logic.md` §6 and the
  removed rows of §7 in `LogicUse.md`.
- `git submodule add https://github.com/cspollard/agda-logic.git lib/agda-logic`.
- `agda-reals.agda-lib`: `include: src lib/agda-logic/src`.
- `Makefile` (`AGDA_FILES`, `layout`), `scripts/check-each.py` (`LOGIC`), `scripts/check-dependents.py` (`R`):
  the new path. Both scripts must run the logic's modules from `lib/agda-logic`. Both, and `layout`, should say
  "run `git submodule update --init`" when the folder is empty; `layout` would otherwise pass on nothing.
- `.github/workflows/pages.yml`: submodules are already checked out; move agda-categories from `c2e7c13` to
  v0.3.0, so that both repositories test the same version (part of M27).
- `README.md` (building, further reading), `PLAN.md` (§4, §5.0.0, M22), `Audit.md` items 5 and 6, and links to
  the moved documents.

*Check:* `git grep agda-internal-logic` finds only history; `make layout` and the full `make check` pass; so does
`make layout` in a fresh `git clone --recurse-submodules`. Then merge and push.

**5. Tell the consumers.** `agda-mlir` pins an older `agda-reals`, so nothing breaks until it updates. It then needs
`git submodule update --init --recursive` only if it uses the categorical modules. Update step 6 of
`OtherLibrariesPlan.md` in `qbs`.

**To undo** step 4, revert its commit; `agda-logic` can stay.

## Afterwards: changing the logic and moving the pin

1. In `lib/agda-logic`, make a branch (a submodule starts on a detached commit), change, `make check` there.
2. Check here with the changed submodule: `python3 scripts/check-dependents.py MODULE`.
3. Push `agda-logic` **first**, then commit the new pin here with the changes that need it. A pin to an
   unpushed commit breaks every other clone; `git config push.recurseSubmodules check` refuses such a push.

**When a second library uses the logic**, a project must see one copy: register
`agda-reals/lib/agda-logic/agda-logic.agda-lib`, or change this repository to `depend: agda-logic` and let
the last library in the chain choose the commit.

---

# Record: the proposal of 2026-12-21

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
