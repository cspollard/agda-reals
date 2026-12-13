# agda-reals

Constructive real numbers objects in a category, in Agda.

The usual way to formalise the reals is to pick one construction in one foundation. This
library instead works inside an arbitrary category `𝒞`, which only needs to be regular
and extensive and to have a parametrised natural numbers object. It does four things:

- states what it means for an object of `𝒞` to be an object of real numbers;
- proves that such objects are unique up to isomorphism;
- constructs them from whatever extra structure `𝒞` has;
- develops elementary analysis that works in every such setting.

Everything is phrased in `𝒞`'s internal logic, using Kripke–Joyal forcing over
generalised elements. The same theorems therefore hold in Setoids, in a topos of sheaves,
in a realizability topos, or in any other model with enough structure.

## Headlines

- **The specification is a universal property.** ℕ, ℤ, ℚ and ℝ are each defined by a
  universal property (`IsIntegers`, `IsRationals`, `CauchyReals`, `DedekindReals`).
  Concrete constructions are instances of it, and downstream code accepts any object
  that satisfies it.
- **Two kinds of reals, as initial and terminal objects.** Archimedean, Cauchy-complete
  ordered fields form a category `ℝ-Fields`. It is thin: there is at most one map
  between any two such fields.
  - The Cauchy reals are its initial object, and the Dedekind reals its terminal object.
  - So each is unique up to unique isomorphism, and the comparison map from the Cauchy
    reals to the Dedekind reals is the unique arrow from the initial object to the
    terminal one. It is monic, and an isomorphism under countable choice.
  - Conversely, once each kind exists, every initial object is a Cauchy reals object and
    every terminal object a Dedekind reals object, so the two are characterised by
    their position in `ℝ-Fields`.
  - The individual statements are slightly sharper. The Dedekind reals are terminal
    among all Archimedean ordered fields. The Cauchy reals are initial among those in
    which every regular sequence of rationals converges.
- **Constructions in general categories:**
  - The Dedekind reals are built as two-sided cuts. This needs ∀, ⇒ and a power object
    of ℚ, which any topos with an NNO has.
  - The Cauchy reals are built as regular rational sequences modulo convergence to 0.
    This needs a sequence object ℚ^N and effective quotients, which any Π-pretopos has.
    Without choice, the result is an Archimedean ordered field in which every regular
    sequence of rationals has a limit. With countable choice, it is fully Cauchy complete.
- **Analysis for any ordered field object:**
  - limits, Cauchy moduli and continuity;
  - an approximate intermediate value theorem and approximate extreme values;
  - series: comparison, geometric (with an explicit rate), alternating and ratio tests;
  - `exp`, with its continuity and `exp (x + y) = exp x · exp y`;
  - exact sups on `[a, b]` for a uniform modulus of continuity.
- **A concrete model.** In Setoids, Bishop's regular-sequence reals over stdlib's ℚ form
  a `CauchyReals` object. They are also usable on their own as a setoid-level real-number
  library.
- **Fully checked:** `--without-K --safe`, no postulates, no holes.

## A short tour

| Where | What |
|---|---|
| `Categories.Internal` | The internal logic: subobjects, covers, ∃ ∨ ∀ ⇒ with forcing clauses, the "locally" modality `Locally`, formulas and soundness, induction over a PNNO. See [Logic.md](Logic.md). |
| `Categories.Object.{NumberObjects,OrderedField,Rationals.*}` | Ring and ordered-field objects; ℕ, ℤ and ℚ objects with their universal properties and arithmetic. |
| `Categories.Object.Reals.Specification` | `IsArchimedean`, `IsCauchyComplete`, `IsDedekindComplete`, rational approximation, and the bundles `CauchyReals` and `DedekindReals`. |
| `Categories.Object.Reals.Properties.*` | Density of ℚ, uniqueness of maps into an Archimedean field, `toDedekind` (terminality), `fromCauchy` (initiality), Dedekind ⇒ Cauchy, and countable choice ⇒ Cauchy completeness. `Category` has the category `ℝ-Fields`, with `cauchy-initial`, `dedekind-terminal`, `compare` (`compare-mono`, `compare-iso`) and the converses `initial⇒cauchy`, `terminal⇒dedekind`. |
| `Categories.Object.Reals.Construction.Dedekind.*` | The Dedekind reals in a category with ∀, ⇒ and a power object of ℚ (`dedekindReals`). |
| `Categories.Object.Reals.Construction.Cauchy.*` | The Cauchy reals from ℚ^N and effective quotients (`orderedField`, `cauchyReals`). |
| `Categories.Object.Reals.Analysis.*` | Analysis in any ordered field object: `Limits`, `Cauchy`, `Continuity`, `IVT`, `Extreme`, `Series`, `SeriesLimits`, `Alternating`, `Ratio`, `Exp`, `ExpAdd`, `Sup`, … |
| `Data.Real.Bishop`, `Reals.Instance.Setoids.*` | Bishop reals over stdlib, and the Setoids model. `CauchyConstruction` instantiates the quotient construction in Setoids, and `Comparison` shows it is isomorphic to Bishop's reals. |
| `Data.Real.Algebra.Solver.Ring` | A complete solver for commutative rings, used throughout. |

Each subsystem has an index module (`Categories.Internal`, `Categories.Object.Numbers`,
`Categories.Object.Algebra`, `Categories.Object.Reals.Construction`, `Categories.Object.Reals.Properties`, `Categories.Object.Reals.Analysis`,
`Reals.Instance.Setoids`) listing its submodules. They are parameterised by the ambient
structure, so these import rather than re-export; `Everything` goes through them, via three
aggregates `Everything.{Abstract,Categorical,Setoids}` that are each checked under 2 GB.

As a taste, here are the headline results of `Categories.Object.Reals.Construction.Cauchy`. They are
proved for any category with the required structure:

```agda
orderedField         : OrderedField                     -- ℝᶜ = R / Null
isArchimedean        : IsArchimedean orderedField
isApproximable       : IsRationallyApproximable isRationals orderedField
isRationallyComplete : IsRationallyCauchyComplete isRationals orderedField
fromCauchyᶜ          : ∀ F → IsArchimedean F → IsRationallyCauchyComplete isRationals F →
                       OrderedField⇒ orderedField F    -- initiality
cauchyReals          : CountableChoice → CauchyReals isRationals
```

## Building

Requires Agda 2.7.0.1, `standard-library-2.3` and `agda-categories`.

```bash
make progress   # check src/Everything/{Abstract,Categorical,Setoids}.agda; allows open holes
make check      # every module, one process each, hole-free and --safe (about 10 minutes)
make html RAMLIMIT=0  # browsable HTML in ./html (Everything.agda needs > 2 GB)
```

Typechecking is capped at 2 GB of RAM (`+RTS -M2G`), and each module checks in under a
minute.

## Further reading

- [PLAN.md](PLAN.md): design decisions, references and the module layout.
- [Logic.md](Logic.md): how the internal logic works (forcing, covers, connectives).
- [Performance.md](Performance.md): notes on keeping typechecking fast.

Conventions: universal properties first, reuse agda-categories and stdlib, no instance
arguments in our own APIs, and no `rewrite`.
