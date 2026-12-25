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
generalised elements. The same theorems therefore hold in any category with the structure
they assume, such as a topos of sheaves or a realizability topos with a natural numbers
object. The only models constructed in this library are in Setoids, where Bishop's reals
are both Cauchy and Dedekind reals (`Reals.Instance.Setoids.{Cauchy,Dedekind}`). That
covers the specification, the Cauchy construction and the analysis, but not the Dedekind
construction (it needs a power object).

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
  - `Categories.Object.Reals.Universal` packages these universal-property definitions
    (`Arch-Fields`, `ℝℚ-Fields`, `ℝ-Fields`, `RationallyCauchyRealsᵁ`, `CauchyRealsᵁ`,
    `DedekindRealsᵁ`) together with existence-free converses: via the Cauchy and Dedekind
    constructions (`Universal.FromConstruction`), and via the subfield of rationally
    approximable elements (`Universal.Subfield`, choice-free for `RationallyCauchyReals`
    and under countable choice for `CauchyReals`).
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
  - `exp`, with its continuity, `exp (x + y) = exp x · exp y`, order laws and `1 + x ≤ exp x`;
  - power series, re-centring (Taylor expansion), and elementary series (`sin`, `cos`, `log (1 + x)`);
  - exact sups on `[a, b]` for a uniform modulus of continuity.
- **Abstract setoid-level layer (`Data.Real.Abstract`).** Imports only the standard
  library: pseudo-orders, pseudo-ordered lattices, ordered Heyting fields, uniform
  derivatives and rules, uniform continuity, exact inverses, square and `n`-th roots,
  logarithms and real powers, series and Cauchy products, trigonometry (`sin`, `cos`, `π`,
  `tan`, `arctan`, `arcsin`, `arccos` and their derivatives), entire power series, the
  power-series exponential (`Exp.Series`), the error function (`Erf`, `Erf.Series`),
  uniform continuity on boxes and Cauchy's functional equation there (`Continuity.Box`,
  `Continuity.Additive`), and Bernstein's approximation theorem (`Approximation`).
- **A concrete model.** In Setoids, Bishop's regular-sequence reals over stdlib's ℚ form
  a `CauchyReals` object. They are also usable on their own as a setoid-level real-number
  library, with instances of the abstract layer in `Data.Real.Bishop.Instances` (including
  roots, trigonometry, `erf`, and the power-series `exp`).
- **Fully checked:** `--without-K --safe`, no postulates, no holes.

## A short tour

| Where | What |
|---|---|
| `Categories.Internal` | The internal logic: subobjects, covers, ∃ ∨ ∀ ⇒ with forcing clauses, the "locally" modality `Locally`, formulas and soundness, parametrised natural numbers and induction over a PNNO, `do`-notation for these (`Internal.Do.*`), a proof language for coherent logic with one soundness theorem (`Internal.Proof.*`; both in [LogicDSL.md](https://github.com/cspollard/agda-logic/blob/main/LogicDSL.md)), checked tutorial examples. A library of its own, [agda-logic](https://github.com/cspollard/agda-logic), used as a submodule. See its [Tutorial.md](https://github.com/cspollard/agda-logic/blob/main/Tutorial.md) and [Logic.md](https://github.com/cspollard/agda-logic/blob/main/Logic.md). |
| `Categories.Internal.Theory.*` | First-order theories over a signature (coherent, Heyting, and coherent with negated hypotheses), compiled into `Internal.Formula`; categories of models, semantic theory morphisms, lifting models along coherent/Heyting functors. |
| `Categories.Object.{NumberObjects,OrderedField,Rationals.*}` | Ring and ordered-field objects; ℕ, ℤ and ℚ objects with their universal properties and arithmetic. |
| `Categories.Object.Reals.Specification` | `IsArchimedean`, `IsCauchyComplete`, `IsDedekindComplete`, rational approximation, and the bundles `CauchyReals` and `DedekindReals`. |
| `Categories.Object.Reals.Properties.*` | Density of ℚ, uniqueness of maps into an Archimedean field, `toDedekind` (terminality), `fromCauchy` (initiality), Dedekind ⇒ Cauchy, and countable choice ⇒ Cauchy completeness. `Category` has the category `ℝ-Fields`, with `cauchy-initial`, `dedekind-terminal`, `compare` (`compare-mono`, `compare-iso`) and the converses `initial⇒cauchy`, `terminal⇒dedekind`. |
| `Categories.Object.Reals.Universal{,.FromConstruction,.Subfield,.Subfield.Base}` | `Arch-Fields`, `ℝℚ-Fields`, `RationallyCauchyRealsᵁ`, `CauchyRealsᵁ`, `DedekindRealsᵁ`; existence-free converses via the constructions (Route A) and via the subfield of rationally approximable elements (Route B). |
| `Categories.Object.Reals.Construction.Dedekind.*` | The Dedekind reals in a category with ∀, ⇒ and a power object of ℚ (`dedekindReals`). |
| `Categories.Object.Reals.Construction.Cauchy.*` | The Cauchy reals from ℚ^N and effective quotients (`orderedField`, `cauchyReals`). |
| `Categories.Object.Reals.Analysis.*` | Analysis in any ordered field object: `Limits`, `Cauchy`, `Continuity`, `IVT`, `Extreme`, `Series`, `SeriesLimits`, `Alternating`, `Ratio`, `Exp`, `ExpAdd`, `ExpOrder`, `ExpLower`, `Sup`, `PowerSeries`, `Recentre`, `Elementary`, `Seq`, … |
| `Data.Real.Abstract.*`, `Data.Real.Bishop.Instances.*` | Stdlib-only abstract ordered fields, derivatives, roots, log/powers, series, trig, entire power series, `Exp.Series`, `Erf` and `Erf.Series`, instantiated for Bishop's reals (`Order`, `Lattice`, `Field`, `Complete`, `Root`, `Trig`, `Erf`). |
| `Data.Real.Bishop`, `Reals.Instance.Setoids.*` | Bishop reals over stdlib, and the Setoids model. `Dedekind` shows they are Dedekind reals too (also in stdlib form, `Data.Real.Bishop.Instances.Dedekind`), `CauchyConstruction` instantiates the quotient construction in Setoids, `Comparison` shows it is isomorphic to Bishop's reals (`Headline`), and `Exp`/`BishopExp` lift the categorical series `exp` (plus `log` and real powers) to Bishop's reals. |
| `Data.Real.Algebra.Solver.Ring` | A complete solver for commutative rings, used throughout. |
| `Categories.Object.Algebra.Pilot{,.Heyting.*}` | Experimental (M21): algebra-hierarchy pilots, and ordered-field theories over `Internal.Theory`, with `OrderedFields≃Models` (ordered field objects are exactly the models of `OrderedFieldN`, in any regular extensive category). Not used by the rest of the library; see PLAN.md M21. |

Each subsystem has an index module (`Categories.Internal`, `Categories.Object.Numbers`,
`Categories.Object.Algebra`, `Categories.Object.Algebra.Pilot`, `Categories.Object.Reals.Construction`, `Categories.Object.Reals.Properties`, `Categories.Object.Reals.Analysis`,
`Data.Real.Abstract`, `Reals.Instance.Setoids`) listing its submodules (and `Data.Real.Bishop.Instances`
re-exports its submodules). Most are parameterised by the ambient structure, so they import
rather than re-export; `Everything` goes through them (and `Universal*` directly), via three
aggregates `Everything.{Abstract,Categorical,Setoids}` that together reach all the other
modules and are each checked under 2 GB.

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

The internal logic is a library of its own, [agda-logic](https://github.com/cspollard/agda-logic), included as a git submodule at
`lib/agda-logic`. Clone with `--recurse-submodules`, or run this in an existing checkout (and in each new
git worktree):

```bash
git submodule update --init
```

`agda-reals.agda-lib` includes `lib/agda-logic/src`, so there is nothing else to register. `Data.Real.*` does
not need the submodule. How to change the logic and move the pinned commit is in [LogiSplit.md](LogiSplit.md).

```bash
make progress   # check src/Everything/{Abstract,Categorical,Setoids}.agda; allows open holes
make layout     # import guards between the layers (also run by make check)
make check      # every module, one process each, hole-free and --safe (20 to 40 minutes)
make html RAMLIMIT=0  # browsable HTML in ./html (Everything.agda needs > 2 GB)
```

Typechecking is capped at 2 GB of RAM (`+RTS -M2G`), and each module checks in under a
minute.

## Further reading

- [PLAN.md](PLAN.md): design decisions, references and the module layout.
- [Tutorial.md](https://github.com/cspollard/agda-logic/blob/main/Tutorial.md) (agda-logic): a gentle introduction to the internal logic with checked examples.
- [Logic.md](https://github.com/cspollard/agda-logic/blob/main/Logic.md) (agda-logic): how the internal logic works (forcing, covers, connectives).
- [LogicUse.md](LogicUse.md): where ℚ and ℝ use the internal logic.
- [Performance.md](Performance.md): notes on keeping typechecking fast.
- [LogicDSL.md](https://github.com/cspollard/agda-logic/blob/main/LogicDSL.md) (agda-logic): a study of lighter proof notation for the internal logic.
- [Audit.md](Audit.md): the latest audit of the repository, with open problems.

Conventions: universal properties first, reuse agda-categories and stdlib, no instance
arguments in our own APIs, and no `rewrite`.
