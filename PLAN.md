# agda-reals: constructive real numbers objects in a category

Plan, started 2026-12-04, last revised 2026-12-23. Targets Agda 2.7.0.1, `standard-library-2.3`, `agda-categories` 0.3.0
(the library versions the project is developed against).

## 1. Goal

A library that, for any category `𝒞` with "enough structure", provides

1. a **specification** of what it means for an object `R` of `𝒞` to be an object of
   (constructive) real numbers, phrased internally to `𝒞`;
2. a proof that such an object is **unique up to isomorphism** (the analogue of
   `NNO.up-to-iso` in `Categories.Object.NaturalNumbers`);
3. **constructions** of such an object from the structure `𝒞` has;
4. a concrete **model in `Setoids`**, which doubles as a usable setoid-level
   real-number library on top of `Data.Rational`.

The project has since grown two further strands, both recorded in §5: elementary analysis
over any reals object (M9, M10), and a stdlib-only layer of abstract ordered fields with
its own analysis (M13–M18). §5.0 gives the current state.

## 1a. Guiding principles

- **Follow the literature.** Definitions, axioms and constructions should match an
  established reference (see §7) wherever one exists, and each module should cite the
  source it follows (e.g. Johnstone's *Elephant* D4.7 for Dedekind reals objects,
  Bishop–Bridges for regular-sequence reals). Deviations need to be deliberate and noted
  in the module header.
- **Reuse agda-categories (and stdlib) first.** Before defining a notion, check whether
  agda-categories or stdlib already has it, and use it directly. Follow their naming,
  record layout (`IsX`/`X` pairs, `up-to-iso`, `universal`/`commute`/`unique` fields)
  and module conventions so that general infrastructure (e.g. `Categories.Internal.*`)
  could be upstreamed unchanged.
- **No instance arguments in our own APIs** unless there is a very strong reason and the
  user has explicitly signed off on that particular use. Supplying an instance argument
  at a call site of a stdlib function that demands one (e.g. `_/_`, `1/_` need
  `NonZero`) is unavoidable and allowed; declaring `{{…}}` parameters, `instance`
  blocks or instance record fields of our own is not.
- **Avoid `rewrite`.** Use `subst`/`cong` or equational reasoning instead. `with` is fine,
  but it can be slow to typecheck, so use it sparingly.
- **Keep typechecking fast: under about one minute per module.** Split modules that take
  longer, or speed them up with irrelevance, `abstract` or `opaque`. Findings and how to
  diagnose slow modules are in `Performance.md`.
- **Typechecking must never use more than 2 GB of RAM.** Run Agda with
  `+RTS -M2G -RTS` (the `Makefile` does), so that a blow-up fails with a heap overflow
  instead of eating the machine. `make check` uses one Agda process per module, since a single
  process checking the whole library from cold goes over the limit. A module that needs more is treated like a slow one:
  split it or make the culprit `opaque`.
  - Definitions that unfold into stdlib's gcd-based normalisation of ℚ should be `opaque`,
    with `unfolding` only in the lemmas that need the definition. Examples: `1/[1+_]` and
    `ℕ→ℚ` in `Data.Real.Rational`.
  - Give `where`/`let` bindings type signatures. In `inv`, one untyped binding cost 66s
    of inference.
  - Pass implicit arguments explicitly when they sit under non-injective operations
    (`∣_∣`, `_+_`, `_-_` on ℚ), and give `subst` motives explicitly.
  - Make relations that get unified against metas records rather than plain definitions.
    Record types are injective; definitions unfold into ℚ arithmetic. Examples: `_<_`, `_≤_`
    on ℝ.
  - Do not mention our own ℝ operations (`_-_`, `-_`, …) in the field types of a `data`
    or `record`. The positivity checker then walks into their regularity proofs, which
    takes minutes. State the fields on the sequence terms instead.

## 2. What already exists

### agda-standard-library 2.3

| Module | Use |
|---|---|
| `Data.Rational`, `.Properties`, `.Solver` | External ℚ: field operations, `_≤_`/`_<_`, `⊓`/`⊔`, `∣_∣`, `floor`/`ceiling`, `<-dense`, `<-denseLinearOrder`, ring solver. Basis of the `Setoids` model and of the specification's "rationals" tests. |
| `Data.Rational.Unnormalised` | Unnormalised `ℚᵘ` with its own properties/solver. Often easier for proofs; maps to/from ℚ. |
| `Algebra.Apartness.{Structures,Bundles}` | `HeytingCommutativeRing`, `HeytingField`: the right external target structure for the `Setoids` reals (equality + apartness `#`, invertibility of apart-from-zero elements). |
| `Relation.Binary.Properties.ApartnessRelation`, `Relation.Binary.Reasoning.Base.Apartness` | Apartness relations and reasoning. |
| `Relation.Binary` (`DenseLinearOrder`, strict orders) | Ordering structures. |
| `Function.Metric.Rational` | ℚ-valued metric spaces: the natural home for "Cauchy completion of a metric space" in the setoid model. |

Missing from stdlib: any real numbers, Cauchy sequences, completeness, Archimedean
property as a named notion, constructive ordered field ("pseudo-order") structures.

### agda-categories 0.3.0

| Module | Use |
|---|---|
| `Categories.Object.NaturalNumbers` (`IsNNO`, `NNO`, `up-to-iso`) | ℕ object; template for our specification/uniqueness style. |
| `Categories.Object.NaturalNumbers.Parametrized` (`ParametrizedNNO`, `PNNO⇒NNO`), `.Properties.F-Algebras` | Parametrised recursion `A × N ⇒ X`: what we need to define `+`, `·`, `gcd`, sequences, etc. internally. In a CCC an NNO is automatically parametrised (check `Properties.Parametrized`). |
| `Categories.Category.Cartesian`, `CartesianClosed`, `.Locally` | Products, exponentials `Q^N` (sequences), LCCC (∀ along maps). |
| `Categories.Category.Distributive`, `Extensive` | Coproducts that behave like disjoint sums: ℤ ≅ N + N, decidable predicates as `⊤ + ⊤`-valued maps. |
| `Categories.Category.Complete.Finitely`, `Diagram.Equalizer`, `Diagram.Pullback` | Subobjects cut out by equations (e.g. reduced fractions, regular sequences). |
| `Categories.Category.Regular`, `Exact`, `Object.InternalRelation` (`Relation`, `Equivalence`) | Images/covers (∃, ∨) and quotients by internal equivalence relations. |
| `Categories.Category.Topos`, `Diagram.SubobjectClassifier` | Ω and (via CCC) power objects: required for Dedekind cuts. `Topos` has **no NNO field** – we pair it with one. |
| `Categories.Object.Subobject` | Subobject posets. |
| `Categories.Object.Monoid`, `Object.Group` | Internal monoids/groups (on a monoidal category; use the cartesian monoidal structure). There is **no internal ring/field/ordered object**. |
| `Categories.Category.Instance.Setoids` + `Properties.Setoids.{CCC,LCCC,Exact,Extensive,Choice,Complete,Cocomplete}` | Setoids is an exact, extensive LCCC. There is **no NNO instance** for Setoids, and no topos instance (Ω would need a universe bump). |

Missing from agda-categories, which we must build: image factorisations as a usable
API, the subobject lattice operations (∧, ∨, ⇒, ∃, ∀) on a regular/Heyting category,
any internal language or Kripke–Joyal semantics, internal rings and ordered
structures, ℤ/ℚ objects.

### Technical constraint

agda-categories is compiled with `--without-K --safe`; stdlib with
`--cubical-compatible`. A `--cubical-compatible` module cannot import a
`--without-K` one, so **this library uses `{-# OPTIONS --without-K --safe #-}`**
throughout (no `--lossy-unification`).

## 3. Mathematical design

### 3.1 Which "reals" and which "category that supports them"

Constructively the Cauchy and Dedekind reals differ, and they need different
ambient structure:

| Route | Construction | Needs from 𝒞 |
|---|---|---|
| A. Specification only | `R` plus operations/relations satisfying axioms | finite products (+ regular structure to state ∨/∃ axioms) |
| B. Cauchy reals (Bishop regular sequences) | subobject of `Q^N` of regular sequences, quotient by equivalence | CCC + PNNO + finite limits + quotients (exact) + ∀ over N (LCCC, or a Π-pretopos) |
| C. Dedekind reals | pairs of subobjects `(L, U)` of `Q`, i.e. a subobject of `PQ × PQ` | elementary topos + NNO |

Original recommendation: do **A first, then C for toposes, and B concretely in `Setoids`**
(where Cauchy and Dedekind reals coincide, e.g. under countable choice, which
Setoids has – `Properties.Setoids.Choice`; they need not coincide in general). Route B in general was a
stretch goal and is now done (M8, under ∀, a sequence object ℚ^N and effective quotients).

### 3.2 How axioms are stated internally

Rather than build a full internal type theory, use **generalised elements**
(Kripke–Joyal over a regular category):

- An internal relation on `R` is a mono `m : S ↣ R × R` (or a map to Ω in a topos).
- "`x < y` at stage `Γ`" for `x y : Γ ⇒ R` means `⟨x , y⟩` factors through `m`.
- `φ ∨ ψ` at stage `Γ` holds iff there is a jointly-epic (regular) cover
  `Γ₁ + Γ₂ ↠ Γ` (or cover by the image of the union) on whose pieces `φ` resp. `ψ`
  holds; `∃` likewise with a single regular-epi cover.
- Equations hold as equalities of morphisms (`_≈_` in `𝒞`).

This makes axioms such as cotransitivity (`a < b → a < c ∨ c < b`) and
Archimedeanity (`∃ n. x < n`) statable in a regular category with coproducts, and
it is exactly what the `Setoids` and topos instances can verify. It is packaged as
a small `Internal.Logic` layer so that later an internal-language front-end could
replace it without touching the axioms.

### 3.3 The specification

Archimedean, Cauchy-complete and Dedekind-complete are three **separate predicates** on an
ordered field object (M3), not one bundled `IsRealsObject`:

- Archimedean is independent of both completeness properties. ℝ((ε)) realises every
  Dedekind cut of ℚ (by √2, but also √2 + ε), so cut completeness without Archimedes does
  not determine the field; conversely a non-Archimedean field can be sequentially Cauchy
  complete (an ℵ₁-saturated ultrapower of ℝ, where Cauchy sequences are eventually constant).
- Cauchy and Dedekind reals coincide in some toposes (e.g. under countable choice or
  excluded middle) but not in general. The Dedekind reals are always Cauchy complete and
  contain the Cauchy reals, but in sheaves on a space they are the continuous real
  functions while the Cauchy reals can be much smaller (Johnstone D4.7; Mac Lane–Moerdijk
  VI.8; Lubarsky 2007; Lubarsky–Rathjen 2008).

The setting is the M4 one: regular + extensive + PNNO, and a rationals object `ℚ`
(`IsRationals`, any one), with its order transported from the concrete Q (M4). An ordered
field F has the positive naturals invertible (n + 1 > 0), so `IsRationals.hom` gives the
embedding `ℚ ⇒ F`, written q ↦ q̂. Each axiom is the Kripke–Joyal reading at a stage Γ: an
∃ or ∨ holds on a cover of Γ.

1. **`IsArchimedean F`**: ∀ x ∃ n : N. x < n̂.
2. **`IsCauchyComplete F`**: every regular Cauchy sequence has a limit. A sequence at stage
   Γ is `x : Γ × N ⇒ F` with |xₘ − xₙ| ≤ 1/(m+1) + 1/(n+1) (Bishop's regular sequences, as
   in M1); its limit l satisfies |xₙ − l| ≤ 1/(n+1). Parametrising by Γ avoids exponentials.
3. **`IsDedekindComplete F`**: every two-sided cut has a value. A cut at stage Γ is a pair
   of subobjects L, U of Γ × ℚ: inhabited, rounded, disjoint and located; its value x
   satisfies q ∈ L ⇔ q̂ < x and q ∈ U ⇔ x < q̂. Quantifying over stages instead of using
   power objects makes this meaningful in a regular category; in a topos it is the internal
   statement.

Existence in (2) and (3) is local, as the internal ∃ says. In an Archimedean field the
values are unique, so they descend along the cover to global ones (as `inverse` does in M3).

Bundles and theorems:
- `DedekindReals` = ordered field + Archimedean + Dedekind complete. It is **terminal among
  Archimedean ordered fields** (x ↦ its cut), so any two are isomorphic.
- `CauchyReals` = ordered field + Cauchy complete + **rationally approximable**: every
  element is (locally) the limit of a regular sequence of rationals. Without that, an
  Archimedean Cauchy-complete field need not be minimal (the Dedekind reals are one). It is
  **initial among Archimedean Cauchy-complete ordered fields** (send lim qₙ to lim q̂ₙ), so
  any two are isomorphic. Initiality only uses limits of regular sequences of *rationals* in
  the target (`IsRationallyCauchyComplete`, implied by `IsCauchyComplete`). Archimedes follows from approximability.
- Archimedean + Dedekind ⇒ Cauchy complete, in general.
- The comparison `R_C ⇒ R_D` is the unique arrow from the initial to the terminal object of `ℝ-Fields` (`compare`, `Categories/Object/Reals/Properties/Category.agda`).
  Whether a Cauchy-reals object *exists* without countable choice is an M8 question.

## 4. Module layout

Existing modules; `(planned)` marks files not yet written.

```
agda-reals.agda-lib          depend: standard-library-2.3 agda-categories; include: src, lib/agda-logic/src
lib/agda-logic/              -- M22: the logic, a git submodule (github.com/cspollard/agda-logic); may not import from src/
  src/Categories/Internal.agda         -- index of the logic
  src/Categories/Internal/           -- general infrastructure, could be upstreamed
    Image.agda                         -- image factorisation, regular epis
    Subobject/Base.agda                -- Sub, forcing, covers, local character
    Subobject/Lattice.agda             -- ⊤ ⊥ ∧ ∨ ∃ and pullback, with forcing clauses
    Subobject/Heyting.agda             -- ⇒ and ∀ in Heyting categories
    Cover.agda                         -- cover algebra: idᶜ, _⊙_, pullback-cover, descend, glue-cover
    Local.agda                         -- gluing, Stable, Locally (the "locally" modality; glueᴸ), Descends, Refute
    Term.agda                          -- terms Tm over a stage, ⟦_⟧, restriction, ⟦⟧-∘
    Formula.agda                       -- contexts, formulas Fm/Fmᴴ, ⟦_⟧ᶠ, ⊨, soundness, named variables, ⟪_⟫
    Logic.agda                         -- re-exports the above; Eqₛ, ⊩-Eq, ⊩-¬, ⊩-⁂
    Induction.agda                     -- induction on subobjects of a PNNO and formulas (N-ind-⊨)
    Tutorial.agda                      -- M19c: worked examples for Tutorial.md
    Instance/Setoids.agda              -- sanity check: the logic of Setoids is pointwise
    Sequence.agda                      -- M8: sequence objects X^N, effective quotients, CountableChoice
    PowerObject.agda                   -- M7: power objects in Kripke–Joyal form (name, ∈, ext)
    NaturalNumbers/{Recursion,Arithmetic}.agda -- parametrised recursion; add, mul, pred, monus
    Do/{Base,Regular,Coherent,Heyting,Induction}.agda -- M23: do-notation over Internal.Formula
    Proof/{Substitution,Syntax,Soundness,Rules}.agda -- M23: proof language for coherent logic; Rules numbers its variables
    Proof/Named{,/Core}.agda           -- M23: the same with named variables; Named is the one to open
    Theory/                            -- M21/M22: first-order theories compiled into Internal.Formula
      Syntax.agda                      -- signatures, HFm (coh | hey), HTheory, NTheory (negated hypotheses)
      Semantics/Core.agda, Semantics.agda -- Struct, fmᶠ, Model, Models T, _⇛_, forget
      Embedding.agda                   -- coherent ⊂ Heyting: same models
      Negative.agda, Negative/Heyting.agda -- stage-wise Refute satisfaction; NModels ≃ Models in Heyting categories
      HeytingFunctor.agda, Functorial{,/Terms,/Forcing}.agda -- CoherentF, HeytingF; liftModels
src/
  Everything.agda                      -- reaches every module via the three aggregates below; only for `make html RAMLIMIT=0` (> 2 GB in one process)
  Everything/{Abstract,Categorical,Setoids}.agda -- M17: the roots of `make check` and `make progress` (Data.Real.*, Categories.*, Reals.*; ~1.0 / 1.4 / 1.8 GB)
  Categories/Object/{Numbers,Algebra}.agda,
  Categories/Object/Reals/{Construction,Properties,Analysis}.agda, Reals/Instance/Setoids.agda
                                       -- index modules: import every submodule (parameterised, so no re-export)
  Categories/Object/                   -- internal algebra
    Boolean.agda                       -- 𝟚 = 1 + 1, decidable predicates
    NumberObjects.agda, Numbers.agda   -- PNNO bundle, re-exports
    NaturalNumbers/{Order,Division}.agda
    Algebra.agda                       -- ring-object laws via generalised elements
    CommutativeRing.agda               -- internal commutative ring object
    Integers.agda, Integers/Universal.agda  -- Z ≅ N + N; initial commutative ring
    Rationals.agda                     -- Q as the splitting of `reduce` on Z × N⁺; IsRationals
    Rationals/Ordered.agda             -- any rationals object is an ordered field
    Rationals/Properties.agda          -- concrete ℚ: inverse laws where x # 0, maxQ
    OrderedField.agda                  -- pseudo-order, apartness (#⇔ in Relations), Heyting field object; OrderedField⇒, id⇒ᴼ, _∘⇒ᴼ_, _≅ᴼ_
    OrderedField/{Properties,Naturals}.agda -- order arithmetic; n+1 > 0, positives invertible
    OrderedField/Bounds.agda           -- common bounds without min/max; bilinear interpolation
    OrderedField/Do.agda               -- M23: <, ≤ and cotransitivity for the do-notation
    OrderedField/Rules.agda            -- M23: < and the standard facts for the proof language
    OrderedField/Ring.agda             -- M23: ring equations for Proof.Named, by the ring solver
    OrderedField/Named.agda            -- M23: < and the facts in use, for Proof.Named
    OrderedField/MaxUpper.agda         -- M23: the upper half of a maximum, in the proof language; used by Lattice
    OrderedField/Lattice.agda          -- M9: max by universal property; min, |x|, distance
    Algebra/Pilot.agda                 -- M21: index of the theory-framework pilots (experimental; not used elsewhere)
    Algebra/Pilot/{Layered,LayeredIrrel,Theory,TheoryIrrel,Functorial,Examples,Wrappers}.agda -- M21: equational pilots
    Algebra/Pilot/Heyting/             -- M21: ordered-field theories over Internal.Theory
      Examples.agda                    -- CommRingT, OrderedFieldN/T, morphisms, lifts
      Wrappers.agda, WrappersHeyting.agda -- OrderedFields≃Models (regular + extensive), Heyting variant
  Categories/Object/Reals/
    Specification.agda                 -- IsArchimedean, IsCauchyComplete, IsDedekindComplete; bundles
    Properties/Density.agda            -- ℚ dense in an Archimedean field
    Properties/Images.agda             -- images across Archimedean fields; fromImages
    Properties/{ImageLaws,CutValue}.agda -- more image laws; values of cuts (stability, uniqueness)
    Properties/Dedekind.agda           -- Dedekind reals terminal (toDedekind)
    Properties/Cauchy.agda             -- Cauchy reals initial (fromCauchy); Dedekind ⇒ Cauchy
    Properties/Uniqueness.agda         -- up-to-iso theorems
    Properties/Category.agda           -- ℝ-Fields (thin); ℝᶜ initial, ℝᴰ terminal, compare = the unique ℝᶜ ⇒ ℝᴰ;
                                       --   conversely initial ⇒ Cauchy reals, terminal ⇒ Dedekind reals
    Properties/Transport.agda          -- approximability, Dedekind completeness along ordered-field isos
    Properties/CountableChoice.agda    -- M8: countable choice + rationally complete ⇒ Cauchy complete
    Properties/Cuts.agda               -- U upward closed, L downward closed, L < U
    Properties/CutFacts.agda           -- M23: the properties of a cut as lemmas for Proof.Named
    Universal.agda                     -- M20: Arch-Fields, ℝℚ-Fields, RationallyCauchyRealsᵁ, CauchyRealsᵁ, DedekindRealsᵁ; existence-assisted converses
    Universal/FromConstruction.agda    -- M20: Route A existence-free converses (Construction.Cauchy, Construction.Dedekind)
    Universal/Subfield/Base.agda       -- M20: opaque subobject Approxₛ ⊆ I and choice-free field closure
    Universal/Subfield.agda            -- M20: Route B ordered field Fₐ = Iₐ ↣ I and choice-free / CountableChoice converses
    Construction/Dedekind/Cut.agda     -- M7: ℝᴰ ⊆ PQ × PQ, the object of cuts (cut-⇔)
    Construction/Dedekind/Order.agda   -- M7: <ₛ on ℝᴰ; asymmetry, cotransitivity, ≤-antisym
    Construction/Dedekind/Rational.agda -- M7: make (cut ↦ element), ⌜q⌝ᴰ, order embedding
    Properties/Locate.agda             -- cuts are arbitrarily narrow (locate)
    Properties/Sum.agda                -- the sum of two cuts is a cut (IsCut-+)
    Properties/Negation.agda           -- the negation of a cut is a cut (IsCut-neg)
    Construction/Dedekind/Addition.agda -- M7: _+ᴰ_, addᴰ; naturality, congruence, commutativity
    Construction/Dedekind/Negation.agda -- M7: -ᴰ_, negᴰ; 0 < 1
    Properties/SumLaws.agda            -- identity, inverse, associativity of cut sums
    Construction/Dedekind/Group.agda   -- M7: additive group laws of ℝᴰ; + preserves <
    Properties/Product.agda            -- the product formula (boxes and their four corners)
    Properties/ProductFacts.agda       -- M23: corners and boxes of the product as lemmas for Proof.Named
    Properties/ProductDisjoint.agda    -- the product is disjoint (re-exported by ProductCut)
    Properties/ProductCut.agda         -- the product is inhabited, rounded, disjoint
    Properties/ProductMargins.agda     -- M23: the arithmetic of locating a product, as lemmas for Proof.Named
    Properties/ProductLocated.agda     -- ... and located (IsCut-·)
    Properties/ProductShift.agda       -- the product along maps, congruence, commutativity
    Construction/Dedekind/Multiplication.agda -- M7: _·ᴰ_, mulᴰ; naturality, congruence, commutativity
    Properties/CutIncl.agda            -- cuts are equal once L ⊆ L′ and U ⊆ U′
    Properties/ProductLaws.agda        -- 1 · x ⊆ x (lower and upper parts)
    Properties/ProductRows.agda        -- M23: the arithmetic of distributivity, as lemmas for Proof.Named
    Properties/ProductDistrib.agda     -- x·y + x·z ⊆ x·(y + z) (lower and upper parts)
    Properties/ProductPoints.agda      -- witnesses s, t, u for a point below (x·y)·z
    Properties/ProductAssoc.agda       -- lower (x·y)·z and upper x·(y·z) are disjoint
    Construction/Dedekind/Ring.agda    -- M7: 1 · x ≈ x, x·(y + z) ≈ x·y + x·z, associativity
    Construction/Dedekind/CommRing.agda -- M7: ringᴰ, the ring object; ⌜_⌝ᴰ a ring map
    Construction/Dedekind/{Positive,Apart}.agda -- M7: ·-pos; invertible ⇒ apart from 0
    Properties/{Witness,Inverse}.agda  -- the inverse of a positive cut is a cut
    Construction/Dedekind/Inverse.agda -- M7: x # 0 ⇒ x invertible on a cover
    Construction/Dedekind/Field.agda   -- M7: orderedFieldᴰ, Archimedean
    Construction/Dedekind/Reals.agda   -- M7: Dedekind complete; dedekindReals
    Properties/MaxDedekind.agda        -- M9: Dedekind reals have max (L_x ∪ L_y, U_x ∩ U_y)
    Properties/RealCuts.agda           -- cut notation shared by MaxDedekind and SupDedekind
    Properties/SupDedekind.agda        -- M9: sup of inhabited, bounded, upper-located sets
    Properties/MaxCauchy.agda          -- M9: Cauchy reals have max (max of rational sequences)
    Analysis/Within.agda               -- M9: Within ε a b (|a − b| ≤ ε) as a metric; separation; max-within, min-within
    Analysis/Limits.agda               -- M9: ε–N convergence; uniqueness, constants, sums, negation, squeeze, max/min/abs
    Analysis/{Estimates,Products}.agda -- M9: bounds 1 + a²; limits of products
    Analysis/Inverses.agda             -- M9: limits of inverses
    Analysis/Cauchy.agda               -- M9: Cauchy with a modulus; limits with a rate
    Analysis/Continuity.agda           -- M9: uniform continuity on bounded sets; +, ·, max, ⁻¹
    Analysis/Bridge.agda               -- M9: IsLimit ⇔ ε–N limits with a rate
    Analysis/IVT.agda                  -- M9: approximate intermediate value theorem
    Analysis/Series.agda               -- M9: partial sums; comparison test; geometric series
    Analysis/Alternating.agda          -- M9: the alternating series test (Leibniz)
    Analysis/SeriesLimits.agda         -- M9: sums, multiples, vanishing terms of convergent series; comparison limit
    Analysis/Extreme.agda              -- M9: approximate extreme value theorem
    Analysis/Descent.agda              -- M9: local limits descend to a global morphism
    Analysis/Ratio.agda                -- M9: Σ 2⁻ⁿ with a modulus; ratio test (ratio ½)
    Analysis/Exp.agda                  -- M9: exp : F ⇒ F as the sum of Σ xⁿ/n!
    Analysis/ExpContinuity.agda        -- M9: exp is bounded, locally Lipschitz, continuous
    Analysis/ExpOrder.agda             -- M13f: exp 0 = 1, exp > 0, exp-mono-<, exp-reflects-<
    Analysis/ExpLower.agda             -- M14a: 1 + x ≤ exp x for every x ((1 − y) exp y ≤ 1 by induction and limit)
    Analysis/Sums.agda                 -- M9: finite-sum algebra: shift, split, scale, bounded ranges
    Analysis/Binomial.agda             -- M9: binomial theorem for terms; product of partial sums
    Analysis/ExpAdd.agda               -- M9: exp (x + y) = exp x · exp y
    Analysis/Sup.agda                  -- M9: exact sup on [a, b] for a uniform ℕ-modulus
    Analysis/PowerSeries.agda          -- M10: IsRadius, partial sums, convergence, sumOn (|x| ≤ s < r), entire series
    Analysis/PowerBounds.agda          -- M10: |xⁿ⁺¹ − yⁿ⁺¹| ≤ (n+1) sⁿ |x − y|; (1 − q)² Σ (i+1) qⁱ ≤ 1
    Analysis/PowerSeriesContinuity.agda -- M10: bound, Lipschitz, continuity of sumOn and entireSum
    Analysis/CauchyProduct.agda        -- M10: Cauchy product of sequences: commutativity, gap triangle, geometric bounds
    Analysis/CauchyProductCore.agda    -- M10: Cauchy product definitions and exact identities (re-exported by CauchyProduct)
    Analysis/PowerSeriesAlgebra.agda   -- M10: sums, multiples, Cauchy product
    Analysis/Binom.agda                -- M10: binomial coefficients B(n,k), factorial facts, B(n,k) sⁿσᵏ ≤ (s+σ)^{n+k}
    Analysis/Recentre.agda             -- M10: re-centring (Taylor expansion about a, |a| < r)
    Analysis/RecentreCore.agda         -- M10: re-centred coefficients exist, column tails, their radius
    Analysis/RecentreTriangle.agda     -- M10: triangle identity Σₖ (Σ_{n<M−k} rterm) hᵏ = Σ_{m<M} cₘ xᵐ
    Analysis/RecentreSum.agda          -- M10: the re-centred series converges to the original sum
    Analysis/Elementary.agda           -- M10: exp, geometric, cos, sin, log (1 + x) as power series
    Analysis/{Kit,KitMax}.agda         -- shared proof kit: minus0, 0≤∘, W∘, W-hi/lo, within-self, ext, ⁂-at (Kit); W-abs, within-ind (KitMax)
    Analysis/Seq.agda                  -- sequences as evaluators (Seq: mor/at/spec), ≈-indˢ/≤-indˢ, ternary families Tm (Logic.md §4)
    Construction/Cauchy.agda           -- M8: Cauchy reals ℝᶜ = R/Null from ℚ^N + effective quotients;
                                       --     Archimedean, approximable, rationally complete, initial;
                                       --     Cauchy complete under countable choice
    Construction/Cauchy/Sequences.agda -- M8: linearly regular sequences, Null, bounds
    Construction/Cauchy/Positive.agda  -- M8: eventually positive sequences, inverses
    Construction/Cauchy/Formulas.agda  -- M8: Regₛ, Nullₛ, Ltₛ as formulas over ℚ^N
    Construction/Cauchy/Quotient.agda  -- M8: ℝ = R/Null and its ring structure
    Construction/Cauchy/Order.agda     -- M8: the order; ℝ is an ordered field
    Construction/Cauchy/Embedding.agda -- M8: ℚ ⇒ ℝ, classes of regular sequences, limits
  Data/Real/                           -- stdlib side: imports no Categories.* (the Makefile `layout` target guards it)
    Algebra/Solver/Ring.agda           -- complete solver for any commutative ring (ℤ coefficients); stdlib only
    Bishop.agda, Bishop/Base.agda      -- M1: Bishop reals over stdlib (regular sequences)
    Bishop/Properties/{Equality,Order,Abs,Distance,Ring,Field,Rational}.agda -- M1 laws
    Bishop/Properties/{Monotone,Lattice}.agda -- monotonicity/cancellation; max and min as bounds
    Bishop/Completeness.agda           -- M1: regular sequences of reals converge
    Rational.agda                      -- ℚ estimates for M1
    Rational/Represent.agda            -- p = (a − b) · 1/(d+1), for naming ℚ in Q
    Abstract.agda                      -- M13: index of the abstract layer (stdlib only; `layout` guards it)
    Abstract/Order/{Structures,Bundles,Properties}.agda   -- M13a: pseudo-orders, apartness pseudo-orders, canonical
    Abstract/Lattice/{Structures,Bundles,Properties}.agda -- M13a: pseudo-ordered lattices; distributive lattice
    Abstract/Lattice/Bottom.agda       -- M13e: lemmas for stdlib's Add.Infimum / Add.Identity (−∞)
    Abstract/Field/{Structures,Bundles,Properties,Lattice}.agda -- M13b: ordered Heyting fields, division
    Abstract/Exp/{Structures,Bundles,Properties}.agda     -- M13c: exp, log over an ordered Heyting field
    Abstract/Exp/Natural.agda          -- M14a: IsNaturalExp (1 + x ≤ exp x), mkIsNaturalExp, exp x * (1 - x) ≤ 1, exp ≤ 1/(1 - x)
    Abstract/Exp/Cosh.agda             -- cosh² x ≤ exp (x²) for a natural exponential, Archimedean (asked for by qbs, plans/ExpFam.md item 86)
    Abstract/Field/{Abs,Modulus}.agda  -- M14b: ∣ x ∣ = x ⊔ - x with its estimates; calculus of 1/[1+ n ] (⊗, scaling, halving)
    Abstract/Solver/Ring.agda          -- M14b: the complete ring solver (moved from Algebra/Solver; Algebra/Solver/Ring re-exports it)
    Abstract/Derivative.agda, Derivative/{Base,Small,Rules,Exp}.agda -- M14b: uniform derivatives, o(y - x) calculus, sum/product/quotient/chain rules, exp′ = exp
    Abstract/Continuity.agda           -- M15a: IsUniformlyContinuous (modulus form), lip⇒uc
    Abstract/Continuity/{Box,Additive}.agda -- M29: uniform continuity on boxes (equal to Continuity at d = 1); Cauchy's functional equation on a box
    Abstract/Inverse/Approx.agda       -- M15a: approximate IVT by bisection with cotransitivity (approx-ivt)
    Abstract/Inverse.agda              -- M15a: IsStrictlyIncreasing, exact IVT, the total inverse f⁻¹ (clamped) and its laws
    Abstract/Root.agda, Root/{Structures,Power,Properties,Existence}.agda -- M15b: IsSqrt, IsRoot; powers and their moduli; √ laws; √ and n-th roots from exact-ivt
    Abstract/Exp/Log.agda              -- M15c: exp strictly increasing, log by exact-ivt (Logs.log, isLog), log x ≤ x - 1
    Abstract/Exp/Log/Bundles.agda      -- M15c: logFromNaturalExp : OrderedHeytingFieldWithLog
    Abstract/Exp/Power.agda            -- M15c: x ^ʳ⟨ p ⟩ y = exp (y * log x p) over any IsLog, its laws and monotonicity
    Abstract/Exp/Power/Sqrt.agda       -- M15c: x ^ʳ h ≈ √ x for h + h ≈ 1#
    Abstract/Archimedean.agda          -- M13d: fromℕ and IsArchimedean (F a module parameter, as in Complete)
    Abstract/Complete.agda             -- M13d: 1/[1+_], Within, IsRegular, IsLimit, IsCauchyComplete, limit-unique
    Abstract/Complete/Bundles.agda     -- M13d: CauchyCompleteArchimedeanField
    Abstract/Continuity/Bounded.agda   -- M16: uc⇒bounded (uniformly continuous maps are bounded on [ l , u ])
    Abstract/Derivative/{Theorems,BoundFree,Inverse,Increasing}.agda -- M16: derivative⇒uc′/bounded/uc, bound-free product/quotient/chain rules, inverse rule, f′ ≥ c ⇒ strictly increasing
    Abstract/Derivative/Elementary.agda, Elementary/{Log,Root,Power}.agda -- M16: log′, (t ^ n)′, √′, n-th root′, ∂ₓ and ∂ᵧ of x ^ʳ y
    Abstract/Series.agda, Series/{Base,Convergence,Ratio,Standard,Product}.agda -- M17a: partial sums Σ[< n ] f, Converges and IsAbsSummable with tail bounds, ratio and comparison tests, C * r ^ n and expTerm majorants, Cauchy product (and M18d weight/scaling helpers)
    Abstract/Approximation.agda, Approximation/{Family,Grid,Bernstein}.agda, Approximation/Bernstein/Coefficients.agda -- M29: vertex sums and interpolation on a grid, Bernstein's theorem on boxes, monomial coefficients, Weierstrass on [0, 1]
    Abstract/Trig.agda, Trig/{Structures,Properties,Lipschitz,Series}.agda, Trig/Series/{Terms,Binomial}.agda -- M17b: IsTrig and mkIsTrig, parity/double angle/bounds, 1-Lipschitz and uniform continuity, the power series model
    Abstract/Derivative/Trig.agda      -- M17c: sin′ = cos and cos′ = - sin for any IsTrig
    Abstract/Trig/Pi/Interval.agda, Trig/Pi.agda, Trig/Series/{Bounds,Pi}.agda -- M17d: cos 2 < 0 in the model, sin ≥ 1/4 on [1, 2], - cos strictly increasing there, π/2 by exact-ivt, π and its laws, cos-pos, cos-ge
    Abstract/Trig/Tan/{Base,Derivative,Arctan}.agda, Trig/Tan/Arctan/Derivative.agda -- M17e: tan x p and the total tan⁺, tan′ = 1 + tan², strict increase on [- c , c], arctan by exact-ivt, its laws, arctan′ and uniform continuity
    Abstract/Trig/Arc.agda, Trig/Arc/{Base,Derivative}.agda -- M17f: sin strictly increasing on [- π/2 , π/2 ], arcsin = f⁻¹ and arccos = π/2 - arcsin with laws, uniform continuity, arcsin′ and arccos′ on [a, b] ⊂ (-1, 1)
    Abstract/Trig/Series/Elementary.agda -- M17g: abstract instantiation of Trigs, Bounds, Pis, Tans, Arctans, Arcs and their derivatives
    Bishop/Instances/Trig.agda         -- M17g: sin, cos, π, tan, arctan, arcsin, arccos and their derivatives for Bishop's reals (via Abstract/Trig/Series/Elementary)
    Abstract/PowerSeries/Sum.agda      -- M18a: total sum Σ∞ S of an IsAbsSummable series, its algebra (+, scalar, neg), congruence, interleaving zeros
    Abstract/PowerSeries/Shift.agda    -- M18b: summable-drop, summable-cons, Converges-pre (a series whose tail from k converges)
    Abstract/PowerSeries/Powers.agda   -- M18b: ∣ x ^ n ∣ ≤ K ^ n, bernoulli, the second-order remainder Rem and Rem-bound
    Abstract/PowerSeries/Entire.agda   -- M18b: IsEntire c, eval, deriv and integ of coefficients and their preservation of IsEntire, deriv (integ c) ≈ c
    Abstract/PowerSeries/Derivative.agda -- M18b: termwise derivative and antiderivative (IsDerivative on every [ l , u ])
    Abstract/Exp/Series.agda           -- M18d: power-series exp = Σ∞ (expTerm-summable arch x), IsNaturalExp
    Abstract/Erf.agda                  -- M18c: gc, gcoef = interleave gc, erf₀ = eval (integ gcoef), erf = κ * erf₀ (κ * √π = 2), gauss, oddness, erf′ = κ exp (- x²), strict increase on [ l , u ] (l < u), uniform continuity
    Abstract/Erf/Series.agda           -- M18e: abstract instantiation of Exps, Elementary, √π and Erfs
    Specification.agda                 -- M13d: ⌜_⌝ : ℚ → F, IsRationallyApproximable, IsCutValue, IsDedekindComplete (over stdlib ℚ)
    Specification/Cut.agda             -- M13d: IsCut on predicates of ℚ (no field)
    Specification/Bundles.agda         -- M13d: CauchyReals, DedekindReals
    Bishop/Instances.agda              -- M13f/M15b/M17g/M18e: re-exports Bishop's ℝ instances (Order, Lattice, Field, Complete, Root, Trig, Erf; not re-exported by Data.Real.Bishop)
    Bishop/Instances/{Order,Lattice,Field,Complete}.agda -- M13f, M13d: the instances and their bundles (Complete: IsArchimedean, IsCauchyComplete, IsRationallyApproximable, cauchyReals)
    Bishop/Instances/Root.agda         -- M15b: √_, isSqrt, root n, isRoot n for Bishop's ℝ (from Abstract/Root/Existence)
    Bishop/Instances/Erf.agda          -- M18e: exp, exp-series, isNaturalExp and erf (with laws and derivative) for Bishop's ℝ (via Abstract/Erf/Series)
  Reals/Instance/Setoids/
    NaturalNumbers.agda                -- NNO/PNNO for Setoids (absent upstream)
    Rationals.agda                     -- SetoidsQ: the rationals object of M4 in Setoids
    Ring.agda                          -- M6: a stdlib commutative ring as a ring object
    OrderedField.agda                  -- M6/M13: Bishop's orderedHeytingField through the External bridge (3 lines)
    Cauchy.agda                        -- M6/M13: … and cauchyReals, through External.CauchyReals (thin)
    CauchyConstruction.agda            -- M8: the quotient construction in Setoids
    Comparison.agda                    -- M8: … isomorphic to Bishop's reals
    Headline.agda                      -- M12: the headline theorem (Bishop ≅ quotient reals) in one place
    External.agda                      -- M13f: an external OrderedHeytingField as the internal OrderedField in Setoids
    External/Naturals.agda             -- M13f: external IsArchimedean ⇒ internal
    External/Complete.agda             -- M13f: external IsCauchyComplete ⇒ internal
    External/Lattice.agda              -- M13f: external pseudo-ordered lattice ⇒ internal Lattice.Max
    External/CauchyReals.agda          -- M13f: external CauchyReals ⇒ internal CauchyReals over SetoidsQ
    Exp.agda                           -- M13f: the series exp as an external IsExp
    BishopExp.agda                     -- M13f: Bishop's reals as an OrderedHeytingFieldWithExp; M15c: with natural exp, log and ^ʳ
```

## 5. Milestones

Each milestone ends with everything type-checking under `--without-K --safe`
and no holes.

### 5.0 State on 2026-12-23

| Area | Milestones | State |
|---|---|---|
| Logic, algebra, number objects, specification, uniqueness | M0–M5, M11, M12, M20 | done |
| Constructions: Dedekind (M7), Cauchy (M8) | M7, M8 | done. Cauchy has a model (Setoids); the Dedekind construction has none. |
| Setoids model | M6, M24 | done: Bishop's reals are Cauchy and Dedekind reals |
| Analysis over reals objects | M9, M10 | done; derivatives only on the abstract side (see Internal parity) |
| Abstract stdlib layer | M13–M18, M29 | done |
| Hygiene, algebra pilot, logic library, proof notation | M19, M21–M23 | done or concluded, except that M21 is at its decision gate and M23 migrates further files only as they are altered |

Open: internal parity (not scheduled), the M7 `Topos` stretch goal, and the items below.

### 5.0.0 Handoff (2026-12-23): start here

Nothing is in progress. The last work was M23, making proofs in the internal language easier to
write and read (details under M23 below; design and findings in `LogicDSL.md`).

**Where things are**
- The internal logic is the submodule `lib/agda-logic` (M22). `Tutorial.md`, `Logic.md` and `LogicDSL.md`,
  cited throughout this file, are there; what was `Logic.md` §6 is `LogicUse.md` here. To change the logic, see
  "Afterwards" in `LogiSplit.md`.
- Everything is on `main`. In the proof language `Categories.Internal.Proof.Named`, `get` takes one
  argument per premise (`LogicDSL.md` §16). `Reals/Properties/Sum`, `SumLaws` and the facts they
  use are written in it.
- `Reals/Properties/ProductCut` is migrated too, with `ProductFacts` and `ProductDisjoint`.
  Read `disjointˡ` in `ProductDisjoint` first. The trial in `_scratch/ProductCut/` is deleted.
- `ProductDistrib` and `ProductLocated` are migrated too. Their arithmetic is in
  `ProductRows` and `ProductMargins`; `above₂` and its dual `below₂` are in `CutFacts`.
- `ProductCut` no longer has `Box-later`, `Box-resp`, `Below-later`, `Above-later` and `box-at`, which
  nothing used.
- The trial in a category with no numbers is in agda-logic's `examples/`, and the test of what a fact's
  proof costs in `_scratch/FactCost/`; results in `LogicDSL.md` §17.
- Checked (2026-12-23): all 303 modules with `--safe` and the 2 GB limit
  (every module except `Everything.agda`, which needs more), and `make layout`.

**Decided by the user**
- A proof is migrated when it becomes clearly more legible; length does not decide. More memory
  is acceptable if a readable proof really needs it; the limits of §1a hold otherwise.
- When a file is altered in a nontrivial way, it is migrated to the proof language
  `Categories.Internal.Proof.Named` as part of that change (2026-12-23).
- No instance arguments, and no tactics for now. Statements and types are written before proofs.
- `_&_` separates premises, and `get` with one argument per premise is adopted (2026-12-23).

**Next**
- Proposed, not yet approved: the study that opens M25, a model for the Dedekind construction
  (§5.0.1, item 2). Ask the user before starting.
- M23: migrate other files when they are next altered (item 6). Proposed, not yet approved: move
  agda-logic's `examples/Membership.agda` into its `src/` when a proof there needs it.

**Checking**
- `make check` checks everything, one module at a time. `python3 scripts/check-dependents.py
  MODULE` checks a module and what imports it, four at a time; with `--all`, every module.
- A file in `_scratch/DIR` is checked from the repository root with
  `agda --safe +RTS -M2G -RTS -i src -i lib/agda-logic/src -i _scratch/DIR
  -l standard-library-2.3 -l agda-categories _scratch/DIR/FILE.agda`.
- `_scratch/` is git-ignored. Files there that are tracked were added with `git add -f`.

**Known traps** (`LogicDSL.md` §§15–17, `Performance.md`)
- Write `prove Θ statement (λ { x h → … }) qed` with the braces; without them 2 GB run out.
- Give an arithmetic `fact` a lemma defined on its own, applied to its variables, as its proof. A
  theorem that uses the fact walks through whatever is written there: with the arithmetic inside `fact`,
  three-step proofs ran out of 2 GB. The lemma need not be `opaque`, and `fact` cannot do this for the
  author (`LogicDSL.md` §17).
- Agda options for an experiment go in the file's pragma, not on the command line, where they apply to
  stdlib and agda-categories as well and rewrite their shared interfaces.
- `qed` is reported as an unsolved constraint while the proof has holes or undetermined terms.

### 5.0.1 Proposed next (2026-12-22, from `Audit.md`; **not yet approved**)

In the order recommended:

1. **M24, a model for the Dedekind specification.** *Done (2026-12-22).*
   - `Data.Real.Bishop.Instances.Dedekind`: every `IsCut L U` of stdlib's ℚ has a value.
     Walk up a grid of mesh h using `located` until a bracket of width 2h is found; the
     lower ends for h = 1/(n+1) form a regular sequence.
   - `Reals.Instance.Setoids.DedekindCuts`: the same for internal cuts over any rationals
     object R whose elements are fractions (a − b)/(d+1), by applying the stdlib form to
     { r | (γ , named r) ∈ L } over the discrete cover of the stage.
   - `Reals.Instance.Setoids.Dedekind`: `DedekindReals` over `SetoidsQ`. The one input is
     `Categories.Object.Rationals.diff-fraction`.
   - No power object, choice principle or new assumption was needed (in Setoids the choice
     is in the metatheory). Timings and the memory traps are in Performance.md.
2. **M25, a model for the Dedekind construction.** `PowerObject` has no instance, so
   `Construction/Dedekind`, `MaxDedekind` and `SupDedekind` are never instantiated. First a
   short study: either restate the construction for a class of small subobjects closed under
   the connectives it uses (which Setoids at a higher level might satisfy), or derive the
   assumptions from a `Topos` and accept that no model is constructed in Agda.
3. **M26, one exponential.** `Data.Real.Bishop.Instances.exp` and
   `Reals.Instance.Setoids.BishopExp.exp` are separate developments with no proof that they
   agree. Prove that `IsNaturalExp` determines `exp`, and give Bishop's `log` and real powers
   from the abstract `exp` on the stdlib side.
4. **M27, enforcement.** Let `check-each.py` fail on a module over the time budget, run
   `make check` in CI with the memory limit (HTML separately), check pull requests, and pin
   CI's agda-categories to the v0.3.0 release.
5. **M28, keep the abstract layer separable** (`Data.Real.Abstract`, and possibly Bishop),
   for a library of its own later. `make layout` already guards it, so this needs no work
   until that library is wanted.
6. Decisions to take: delete the equational pilots under `Algebra/Pilot/` (M21, superseded
   by `Internal.Theory`); move this file's per-milestone log to a `HISTORY.md`; keep or
   delete the tracked prototypes in `_scratch/LogicDSL/` (and, if kept, move them out of
   `_scratch/`).

**M0 – Scaffolding.** `.agda-lib`, `Everything.agda`, Makefile target
`agda src/Everything.agda`, CI-less local check. (A planned `Reals.Prelude` re-exporting
reasoning modules was not needed; modules open agda-categories directly.)

**M1 – Setoid reals (external).** Using only stdlib: Bishop reals as regular
sequences `ℕ → ℚ` with `|xₘ − xₙ| ≤ 1/m + 1/n`; equality, `<`, `#`, ring ops,
inverse of apart elements; `HeytingField` bundle; Archimedean; Cauchy completeness.
Delivers a usable library on its own and validates the axiom list concretely.
Lean on `Data.Rational.Unnormalised` + its solver for arithmetic proofs.
*Status: done* (`src/Data/Real/Bishop/…`, plus ℚ estimates in `src/Data/Real/Rational.agda`).
The whole `--safe` build checks in about 10s from clean.

**M2 – Internal logic layer.** Image factorisation and subobject lattice for
`Regular` categories; Kripke–Joyal satisfaction for ∧, ∨, ∃, = ; ⇒ and ∀ for
Heyting/topos cases. Test everything against `Setoids` (which is `Exact`, hence
regular).
*Status: done* (`src/Categories/Internal/…`). Each module checks in under 10s;
the whole `--safe` build in about 11s once M1 is built.
- `Image`: image factorisation (coequaliser of the kernel pair), and regular epis
  (extremal ⇒ regular, closure under ∘, right cancellation, diagonal fill-in).
- `Subobject.Base`: `Sub`, forcing, covers, local character.
- `Subobject.Lattice`: ⊤ ⊥ ∧ ∨ ∃ and `^*` with their forcing clauses; bounded
  distributive lattice, ∃ ⊣ ^*, Frobenius, Beck–Chevalley, stability of ⊤ ∧ ⊥ ∨.
- `Subobject.Heyting`: forcing for ∀ and ⇨; Heyting algebra, stability of ⇨, ∀-BC.
- `Logic`: re-exports the clauses, and adds equality (the diagonal) with `⊩-Eq`.
- `Instance.Setoids`: Setoids is Heyting; every operation is the pointwise one.
Design decisions:
- Ambient structure is agda-categories' `Regular 𝒞` plus `Extensive 𝒞`. Extensivity
  makes unions (images of coproducts) stable under pullback, so the category is
  coherent (Elephant A1.4) without a new `Coherent` record. Setoids and toposes are
  both regular and extensive (`Setoids-Regular`, `Setoids-Extensive` upstream).
- Subobjects are agda-categories' `Subobjects` poset (`Sub X = Σ[ A ∈ Obj ] (A ↣ X)`,
  `_≤ₛ_`, `_≅ₛ_`); the lattice laws are stdlib's `IsBoundedLattice`,
  `IsDistributiveLattice` and `IsHeytingAlgebra` (from `Relation.Binary.Lattice`).
- Operations carry a subscript ₛ (`⊤ₛ ⊥ₛ _∧ₛ_ _∨ₛ_ _⇨ₛ_ ∃ₛ ∀ₛ`) and reindexing is
  `f ^* S`, to avoid clashing with the objects `⊤`, `⊥` and with `_⇒_`.
- `HeytingSubobjects` has only `∀ₛ` and `f^* ⊣ ∀_f` as fields; `_⇨ₛ_` is derived
  (Elephant A1.4.13). That toposes are Heyting is left to M7.
- Forcing `a ⊩ φ` (a : Γ ⇒ X factors through φ) is a record, so it unifies by its
  indices. The Kripke–Joyal clauses are `_⇔_` statements; `∨` and `∃` use covers
  of the stage (`BinaryCover`, `Cover`, both regular-epi based).
- Proof method: each connective gets its forcing clause first, then every law is
  proved pointwise, using `φ ≤ₛ ψ ⇔ ιₛ φ ⊩ ψ` and `⊩-ext` (same forcing ⇒ `≅ₛ`).
- `PowerObject.agda` moves to M7, where it is first needed.

**M3 – Internal algebra.** Internal commutative ring object (re-using
`Object.Monoid` over the cartesian monoidal structure for `+` and `·`), internal
pseudo-ordered field object, morphisms between them.
*Status: done* (`src/Categories/Object/{CommutativeRing,OrderedField}.agda`). Both check
under `--safe`, cold: CommutativeRing 0.9s, OrderedField 7s.
Design decisions:
- `IsCommutativeRing` reuses agda-categories' `IsGroup` (for +) and `IsMonoid` (for ·) over
  the cartesian monoidal structure, plus point-free `+-comm`, `·-comm`, `distribˡ`.
  Generalised-element operations (`x + y = add ∘ ⟨ x , y ⟩`, …) give a stdlib
  `CommutativeRing` on each hom-setoid, natural in the stage (`homRing`, `∘-+`, …).
- `IsOrderedField` lives over `Regular` + `Extensive` and uses the M2 logic: the order is a
  subobject `<ₛ`; the axioms are the Kripke–Joyal readings of asymmetry, cotransitivity,
  tightness, `0 < 1`, compatibility with `+` and with `·` by positives, and `x # 0 ↔ ∃ y. x·y = 1`
  (HoTT book 11.2.7, Troelstra–van Dalen ch. 5). `∨`/`∃` are cover-based; `¬` at a stage
  means "only at initial stages above it"; `≤` is that negation of `>`, as a record.
- Transitivity and irreflexivity are derived; global inverses are derived from local ones
  by descent along the cover (`inverse`).

**M4 – Number objects.** NNO/PNNO for `Setoids`; arithmetic on a PNNO; `Z` and `Q`
objects in a distributive category with PNNO and equalisers, avoiding quotients by
using normal forms (decidable equality of N is internal: equaliser of `eq : N×N ⇒ 1+1`).
Prove `Q` is a (discrete) ordered field object.
*Status: done* (`--safe`, no holes; `Categories/Object/Numbers.agda` indexes the modules,
`Reals/Instance/Setoids/NaturalNumbers.agda` gives the `Setoids` PNNO and instantiates Rationals
there). Every module checks in under 20s and under 2 GB (Integers and Rationals peak at
about 1.7 GB).
- `NaturalNumbers.Recursion` (cartesian + agda-categories' `ParametrizedNNO`): `rec` (step sees the
  parameter), `primrec` (step also sees n), their equations and `rec-unique`; `N-ind` given equalisers.
- `NaturalNumbers.Arithmetic` (cartesian): `add mul pred monus` by recursion; `homSemiring Γ`
  (stdlib `CommutativeSemiring`), naturality, cancellation. Every law is proved by `by-rec`:
  two element-level functions satisfying the same recursion equations are equal (Goodstein's
  uniqueness rule; Román 1989), so no equalisers are needed.
- `Boolean` (regular + extensive): `𝟚 = ⊤ + ⊤`, `if_then_else_` through the distributivity iso
  (`Extensive×Cartesian⇒Distributive` upstream), `split` (every b is locally true or false),
  `true≢false`, `trueₛ`/`falseₛ` and `complemented`
- `NaturalNumbers.Order`: tests `isZero le? lt? eq?` into 𝟚; `≤`, `<` as their predicates;
  `≟-correct` (decidable equality), `compare`, order and monotonicity laws. Two proof
  principles: `by-cases` (zero / successor) and `by-diag` (diagonal induction, with a
  parameter): an equation in (x , y) holds if it holds at (d + n , n) and (n , suc d + n).
  `by-diag` rests on a section σ of φ : (N × N) + (N × N) ⇒ N × N, defined by one recursion
  that walks along the diagonal, with φ ∘ σ = id by `N-ind`. The double-induction laws
  (`max-sym`, so `∸-+-sym`; `∸-distribʳ-·`; `x <? y` false ⇒ y ≤ x) follow; the order laws
  then go through `x ≤ y ⇔ x ∸ y ≈ zero` with no further induction.
- `Integers`: `Z = N + N`; `toDiff : Z ⇒ N × N` and the normaliser `fromDiff` with
  `fromDiff ∘ toDiff = id` and `fromDiff-≈` (same normal form iff a + d = c + b); ring operations
  through differences, `ℤ : CommutativeRing`; decidable order; `fromℕ` a semiring map.
  Proved through `a ⊖ b = fromDiff ∘ ⟨ a , b ⟩`: by `by-diag`, `(d + n) ⊖ n = i₁ d` and
  `n ⊖ (suc d + n) = i₂ d` determine everything. Every element is `dpos x ⊖ dneg x`, so the
  ring laws are semiring identities (stdlib's `NaturalCoefficients` solver) under `⊖`, and
  they are supplied at generalised elements through `ElementLaws`/`fromElementLaws` (added to
  `CommutativeRing`: the laws at the generic elements give the point-free ones). Order:
  `pos? ∘ (a ⊖ b) = b <? a`, so `x < y ⇔ a + d < c + b` for any representatives (`<-diff`).
  `≟-split` gives `x # y` on the second piece (`#ₛ` as in `OrderedField`): the earlier `⊎`
  version is not provable internally.
- `Rationals`: fractions `Frac = Z × N` (p / (q + 1)); `reduce` puts a fraction over its
  least denominator (`Division.lden`, a bounded search; no gcd is needed); `Q` = equaliser of `reduce` and `id`, with `norm : Frac ⇒ Q`,
  `norm ∘ ι = id`, `norm-≈` (cross-multiplication); `ℚ : OrderedField`; discreteness
  (`≟-split`, `compare`), global inverses (`invQ`), `fromℤ` a ring map, Archimedean.
- `NumberObjects` (cartesian + PNNO): the integers and the rationals *defined* by universal
  properties among commutative ring objects. `fromℕᴿ R : N ⇒ R` is n ↦ n · 1 (by `rec`).
  `IsIntegers ℤ`: ℤ is initial (`hom`, `unique`). `PositivesInvertible R`: a family
  `r : N ⇒ R` with (n + 1) · r n = 1. `IsRationals ℚ`: ℚ has positives invertible and is
  initial among ring objects that do; `unique` is stated for every R, since ring maps send
  inverses to inverses. `integers-unique`, `rationals-unique`: any two are isomorphic as
  ring objects (`_≅ᴿ_`, proved from the fields).
- Instances: `Integers.Universal.isIntegers` for Z = N + N (`[ fromℕᴿ , neg ∘ fromℕᴿ ∘ s ]`)
  and `Rationals.isRationals` for the reduced-fraction Q (p/(q+1) ↦ p · r q). For Q, every
  law goes through one characterisation: `val f = T p · r q` is the unique u with
  u · T(q+1) = T p. Uniqueness uses `x · (q+1) = p` in Q (`x-den`) and that h ∘ fromℤ is the
  ring map out of Z. These are
  existence proofs: one object with the property, not *the* integers or rationals.
- `Reals.Instance.Setoids.NaturalNumbers`: `Setoids-PNNO` for `Setoids-Cartesian` (the cartesian
  structure of `Setoids-Regular`), and `Rationals` instantiated in Setoids as a check.
Design decisions:
- The ambient structure is the M3 one (regular + extensive) plus a PNNO over the cartesian
  structure of `Regular.finitely-complete`; only Recursion and Arithmetic are merely cartesian.
- Normal forms instead of quotients: Z via `fromDiff`/`toDiff`, Q as the splitting of the
  idempotent `reduce` (equaliser with `id`). This is equivalent to the "is reduced" test of the
  original plan, and gives `norm` directly from the equaliser's universal property.
- Decidable predicates are maps into 𝟚 and relations are their pullbacks of `trueₛ`.
- Concepts are stated extrinsically by universal properties (`IsIntegers`, `IsRationals`);
  the normal-form constructions are instances. Downstream code should take *any* integers /
  rationals object, not the concrete Z / Q. The order is not part of the universal property:
  it is defined on the concrete Q and carried to any rationals object along the unique ring
  isomorphism (`rationals-unique`). The concrete Q (with `lden`) is still needed, because it
  proves that a rationals object exists.

**M5 – Specification and uniqueness.** The three predicates and two bundles of §3.3, and
the uniqueness theorems.
- `Categories/Object/Rationals/Ordered.agda`: any rationals object is an ordered field,
  with the order transported along the unique ring iso to the concrete Q (`rationals-unique`),
  so order, `#`, decidability and the Archimedean property hold for every rationals object.
- `Categories/Object/Reals/Specification.agda`: positives invertible in an ordered field (needs induction on
  subobjects of N), the embedding of ℚ, `IsArchimedean`, `IsCauchyComplete`,
  `IsDedekindComplete`, `IsRationallyApproximable`, `DedekindReals`, `CauchyReals`.
- `Categories/Object/Reals/Properties/Uniqueness.agda`: isomorphisms of ordered fields; Dedekind terminal,
  Cauchy initial, `dedekind-unique`, `cauchy-unique`, Archimedean + Dedekind ⇒ Cauchy.
*Status: done* (no holes; every module under 20 s and 1.7 GB). Proved: `transport` (Ordered); `positivesInvertible` and
`fromℕ-suc-pos` (`Categories/Object/OrderedField/Naturals.agda`, by induction on subobjects
of N, `Categories/Internal/Induction.agda`); order arithmetic
(`Categories/Object/OrderedField/Properties.agda`); ℚ Archimedean and ring maps ℚ ⇒ F
preserve `<` (`Ordered.archimedean`, `hom-pos`, `hom-<`, via the concrete `pos-fraction`);
`approximable⇒archimedean`; density of ℚ in an Archimedean F, with room
(`Categories/Object/Reals/Properties/Density.agda`: x < y ⇒ locally x < ⌜q⌝ and ⌜q + 1/(m+1)⌝ < y, via
`near-ℕ`, a finite search over N); `⇒-unique` (two maps F ⇒ G into an Archimedean G agree:
density in G plus cotransitivity in F), which gives `toDedekind-unique` and
`fromCauchy-unique`. Initial stages descend along covers (`initial-local`, `initial-glue`,
and cover composition `_⊙_`, in `Categories/Internal/Logic.agda`). `id⇒ᴼ`, `_∘⇒ᴼ_`,
`dedekind-unique` and `cauchy-unique` follow from `archimedean-dedekind⇒cauchy` and
`fromCauchy`. `Categories/Object/Reals/Properties/Category.agda` repackages this: Archimedean,
Cauchy-complete ordered fields form a thin category `ℝ-Fields`, in which ℝᶜ is initial
(`cauchy-initial`) and ℝᴰ is terminal (`dedekind-terminal`). The comparison
`compare : ℝᶜ ⇒ ℝᴰ` is defined as the unique arrow from initial to terminal. Conversely
(given that each kind exists), an initial object is a `CauchyReals` (`initial⇒cauchy`) and
a terminal object a `DedekindReals` (`terminal⇒dedekind`): it is isomorphic to the known
one, and approximability / Dedekind completeness transport along ordered-field isos
(`Categories/Object/Reals/Properties/Transport.agda`).
*Descent of local values* (`descend`, `cover-epi`, `pullback-cover` in
`Categories/Internal/Logic.agda`): an element defined on a cover, unique where defined,
descends along the regular epi (kernel-pair argument).
**`toDedekind` done** (`Categories/Object/Reals/Properties/Dedekind.agda`, 22 s, 1.7 GB): x ∈ F has the cut
L = {q | ⌜q⌝ < x}, U = {q | x < ⌜q⌝}; its value is unique (`image-unique`) so it descends
from local covers (`image`). `+` and `<` by comparing cuts; `·` first for positive factors
(approximate by positive rationals: `prod-below`/`prod-above`), then in general by shifting
x, y by positive rationals (Archimedean) and cancelling with a semiring identity
(`shift-ident`, NaturalCoefficients ring solver). Constants transfer via order reflection
of ℚ ⇒ F (`hom-reflect`, `Rationals/Ordered.agda`, from decidable equality of ℚ).
Agda pitfalls: record projections in a parameterised module take its parameters
implicitly (`IsCutValue.lower cv`, not `IsCutValue.lower isRationals RF cv`); the
`Algebra.Solver.Ring` with a `nothing` coefficient oracle does not normalise to `refl`,
use `NaturalCoefficients.Default` on negation-free identities.
Performance: in a `let`, Agda must not solve `x`, `y` from `⟨ x , y ⟩ ⊩ <ₛ` (`⟨_,_⟩` is
not injective, so this can run for minutes). Pass `{x = …} {y = …}`, or destructure in a
typed helper.
*Images* (`Categories/Object/Reals/Properties/Images.agda`): the part of `toDedekind` that does not depend
on cuts. v : Γ ⇒ G is an image of x : Γ ⇒ F when the same rationals lie below and above;
images are unique, stable, local, respect 0, 1, +, <, and (given locally) ·, and assemble
into `fromImages : OrderedField⇒ F G`. Dedekind.agda instantiates it with cut values.
**`fromCauchy` done** (`Categories/Object/Reals/Properties/Cauchy.agda`): x ∈ C is locally the limit of a
regular rational sequence; the same sequence is regular in F (`regular-transfer`) with a
limit l, and a rational is below x iff below l (`lim-below`/`lim-above`), so l is the image.
**`dedekind⇒cauchy` done** (same module): a regular x gives the cut
L = {q | ∃n. q + 1/(n+1) < xₙ}, U = {q | ∃n. xₙ + 1/(n+1) < q}; located by `density⁺⁺`
(x < y ⇒ locally x < ⌜q⌝, ⌜q + 2/(m+1)⌝ < y) and cotransitivity; its value is the limit
(`limit-of-value`, both bounds via `≤-intro` and `clash` against the regularity modulus).
Timings from clean, `+RTS -M2G`: Images 17 s, 1.6 GB (incl. Density); Cauchy 14 s, 1.6 GB;
Dedekind 13 s, 1.2 GB; Uniqueness 5.5 s, 0.75 GB.
*Note from M3:* `OrderedField⇒` only requires preserving `<`. Reflection was not needed
in general: `toDedekind` only uses it for ring maps out of ℚ (`hom-reflect`, from decidable
equality of ℚ), and isos reflect anyway.

**M6 – Setoids instance.** Package M1 as an object of `Setoids` and show it is a
`CauchyReals` (and, with countable choice in the metatheory, Dedekind) via the M2 logic; a sanity check that the specification is
satisfiable.
*Done:* `Reals.Instance.Setoids.OrderedField.orderedField` (Bishop's ℝ as an ordered
field object) and `Reals.Instance.Setoids.Cauchy.cauchyReals : CauchyReals Q.isRationals`,
for the generic rationals object Q of Setoids. Both completeness and approximation are
proved on the discrete cover of the stage, where a map may use a chosen representative's
sequence: the limit of a regular sequence is M1's `limit`, and x is approximated by its own
terms xₙ, each named in Q as (a − b) · 1/(d+1) (`Data.Real.Rational.Represent`). The Dedekind
instance is M24 (§5.0.1). The size problem noted under M20 concerns the object
of cuts `ℝᴰ`; the completeness predicate itself is stated and proved in `Setoids 0ℓ 0ℓ` (M24). Timing: Cauchy 10 s under `+RTS -M2G`.

**M7 – Dedekind reals in a topos.** Given `Topos 𝒞` and an NNO, construct `R_D` as the
subobject of `PQ × PQ` of two-sided cuts, define operations via the internal logic,
prove it is a `DedekindReals`.
*Assumptions used instead of `Topos`:* a regular extensive category with a PNNO, Heyting
subobjects (`HeytingSubobjects`: ∀ and ⇒), and a power object of Q
(`Categories.Internal.PowerObject`, stated by its Kripke–Joyal clauses). A topos has all
three, so deriving them from agda-categories' `Topos` is a separate step, and a
stretch goal: that `Topos` has only exponentials, a subobject classifier and equalizers,
and getting finite colimits (hence regularity and extensivity) from these is Paré's
theorem (the power-object functor P = Ω^(−) : 𝒞^op → 𝒞 is monadic, so 𝒞^op has finite
limits; Paré 1974), a substantial development in its own right. The power object
and Heyting structure come more directly.
*Done:* the object of cuts `ℝᴰ = domₛ Cutₛ` (`Construction/Dedekind/Cut`): `Cutₛ` is one
formula on PQ × PQ whose forcing clause is `IsCut` (`cut-⇔`), so elements of ℝᴰ at a stage
are exactly cuts there (`cutOf`, `fromCut`, `cut-ext`); the order (`Construction/Dedekind/
Order`): `<ₛ = ∃q. q ∈ U x ∧ q ∈ L y`, with asymmetry, cotransitivity and ≤-antisymmetry;
generic cut lemmas in `Properties/Cuts` (including `IsCut-resp`: being a cut depends only
on forcing clauses); density of ordered fields (`OrderedField.Properties.dense`); the
rational cuts (`Construction/Dedekind/Rational`): `make` builds an element of ℝᴰ from any
cut, `⌜q⌝ᴰ` with L = {r < q}, U = {q < r}, natural in the stage, preserving and
reflecting <; cuts are arbitrarily narrow (`Properties/Locate`: for 0 < ε there are
covering stages with q ∈ L, q + ε ∈ U); the sum of cuts (`Properties/Sum`:
L = {q | ∃r. r ∈ L x ∧ q − r ∈ L y}, likewise U, is a cut) and `_+ᴰ_`
(`Construction/Dedekind/Addition`), natural in the stage, so an internal map `addᴰ`,
congruent and commutative; negation (`Properties/Negation`, `Construction/Dedekind/
Negation`: L₋ₓ = −U x, U₋ₓ = −L x) with `negᴰ`; `0<1ᴰ`. Timings: Cut 15 s, Order 12 s,
Rational 20 s, Locate 9 s, Sum 9 s, Properties/Negation 6 s, Addition 30 s,
Dedekind/Negation 19 s. The additive group laws (`Properties/SumLaws`, 6 s;
`Construction/Dedekind/Group`, 11 s): 0 + x ≈ x, x + (−x) ≈ 0, associativity, and
x < y ⇒ x + z < y + z. `Data.Real.Algebra.Solver.Ring` (3 s) is a complete solver for any commutative
ring, with ℤ coefficients. Multiplication: the product cut (`Properties/Product`) has
L = {q | some box a < x < b, c < y < d has q below all four corners ac, ad, bc, bd}, U
dually, which avoids min/max and case splits on signs. Inhabited, rounded and disjoint
(`ProductCut`, via a common point inside two intervals) and located (`ProductLocated`: a
box of width ε around x and y moves ac by less than δ, using the stage-generic small-box
lemmas of `Categories.Object.OrderedField.Bounds`); `_·ᴰ_` (`Construction/Dedekind/
Multiplication`) natural, congruent, commutative, with `mulᴰ`. Timings: Bounds 12 s,
Product 7 s, ProductCut 10 s, ProductLocated 8 s, ProductShift 5 s, Multiplication 33 s.
Ring laws (`Construction/Dedekind/Ring`): each is one inclusion of lower parts and one
of upper parts, which `Properties/CutIncl` turns into equality (a cut contained in
another is equal to it, by locatedness and disjointness). `1 · x ≈ x`
(`Properties/ProductLaws`) and `x · (y + z) ≈ x·y + x·z` (`Properties/ProductDistrib`:
given boxes for r and s, choose one interval for x inside both, so convexity puts r + s
below the corners of the joined box). Timings: CutIncl 4 s, ProductLaws 6 s,
ProductDistrib 18 s, Ring under 1 min with its dependencies.
Associativity uses cross-disjointness instead (`CutIncl.cross-L/U`: two cuts are equal
when each lower part is disjoint from the other's upper part). A point q in the lower
part of (x·y)·z and the upper part of x·(y·z) gives, after three box eliminations,
rationals s ∈ L x, t ∈ L y, u ∈ L z (and points above them) with q < (s·t)·u and
s·(t·u) < q (`ProductPoints.lowPt`, `ProductAssoc.highPt`, `clash`); the other
disjointness follows by commutativity. Timings: ProductPoints 28 s, ProductAssoc 23 s.
The field (`CommRing`, 13 s): ℝᴰ is a commutative ring object `ringᴰ` (the element laws
transported to `addᴰ`, `mulᴰ`, `negᴰ`), and `⌜_⌝ᴰ` is a ring map `⌜⌝⇒`. `Positive`
(8 s): 0 < x, 0 < y ⇒ 0 < x·y (a rational under the corner a·c of a positive box).
`Apart` (7 s): x·y = 1 ⇒ x # 0 (0 lies under all corners of a box; split on the signs of
a and b). Inverses: for 0 < x the inverse cut (`Properties/Witness`, 14 s;
`Properties/Inverse`, 9 s) is L = {q | ∃u ∈ U x. q·u < 1}, U = {q | ∃l ∈ L x. 0 < l ∧
1 < q·l}, written once for any witness formula (`Witₛ φ ρ`); x·x⁻¹ = 1 by
cross-disjointness (`Dedekind/Inverse`, 14 s); for x < 0 use −(−x)⁻¹; and x # 0 gives a
binary cover on which x is negative or positive, hence `#⇒invertible` on a cover.
`Field` (7 s): `isOrderedFieldᴰ`, and Archimedean (x is below some q ∈ U x, which is
below some n · 1 in ℚ; ⌜_⌝ᴰ commutes with n ↦ n·1 by `fromℕᴿ-natural`). `Reals` (11 s):
Dedekind completeness needs no cover, as a cut (L, U) is itself the element `make L U`,
and its value property is roundedness; so `dedekindReals : DedekindReals isRationals`.
The M7 modules check in about 25 s once their dependencies are built (warm cache).
*Status: done* (under the assumptions above).
*Stretch:* deriving the assumptions from `Topos` (Paré's theorem for finite colimits).

**M8 (stretch).** Existence of Cauchy reals in a Π-pretopos / exact LCCC with PNNO (the
comparison `R_C ⇒ R_D` is `compare` in `Categories/Object/Reals/Properties/Category.agda`; done: it is mono
in general (`compare-mono`, as every ordered-field map is, `hom-mono`) and an iso under
countable choice (`compare-iso`)); continuity of
operations; locales/formal-topology reals for the point-free setting.

**Cauchy reals done** (`Categories/Object/Reals/Construction/Cauchy.agda`). Given regular + extensive + PNNO,
∀ (HeytingSubobjects), the object ℚ^N and effective quotients: ℝᶜ = R/Null, where R ⊆ ℚ^N
is the linearly regular sequences and Null is "x − y → 0". Without choice, ℝᶜ is an
Archimedean ordered field, rationally approximable and rationally Cauchy complete, so
initial among such fields (`fromCauchyᶜ`). Under `CountableChoice` (a cover of Γ × N
splits on a cover of Γ), it is Cauchy complete and a `CauchyReals`. That step is
field-generic (`Properties/CountableChoice.agda`, `choice⇒cauchy`), using `within-slack`
(Bridge): in an Archimedean field, a bound that holds up to every 1/(j+1) holds exactly.
Countable choice also makes any Archimedean field rationally approximable
(`choice⇒approximable`), so a Dedekind reals object is then a Cauchy reals object
(`dedekind⇒cauchyReals`) and `compare` is an iso (`compare-iso`); without choice `compare`
is still mono (`compare-mono`). *Instance done:* in Setoids
(`Reals/Instance/Setoids/CauchyConstruction.agda`): ℚ^N is the setoid of functions,
X/E is X with E as its equality, and countable choice holds on the discrete cover. So
`cauchyReals : CauchyReals SetoidsQ.isRationals`, and at level 0 it is isomorphic to
Bishop's reals (`Reals/Instance/Setoids/Comparison.agda`, `bishop≅quotient`).

**M9 – Analysis.** Elementary analysis for any ordered field object F (Bishop–Bridges
ch. 2), over generalised elements, with no countable choice: moduli are morphisms
and every "there is an N" is local (`Locally`).
- `OrderedField.Lattice`: `IsMaxOf x y v` is v < z ⇔ x < z ∧ y < z at every stage, which
  determines v (`maxOf-unique`) and descends along covers; `Max` is a morphism
  max : F × F ⇒ F with that property; min x y = −max(−x)(−y), |x| = max x (−x),
  dist a b = |a − b|. `Properties/MaxDedekind`: the Dedekind reals have max, the
  value of the cut L = {q | ∃u > q. u < x ∨ u < y}, U = {q | ∃u < q. x < u ∧ y < u}.
- `Analysis.Within`: `Within ε a b` (a − b ≤ ε and b − a ≤ ε, no max needed) is a
  metric: symmetric, triangle, monotone, stable, local; two points within every ε > 0
  are equal (`within-all`); with max it is dist a b ≤ ε (`within⇔dist`).
- `Analysis.Limits`: `Converges x l` for x : Γ × N ⇒ F, l : Γ ⇒ F (for every stage and
  ε > 0, locally an N past which x is within ε of l); limits are unique, and limits of
  constants, sums, differences and negations; tails (`limit-shift`), and order and
  closeness pass to limits (`limit-nonneg`, `limit-≤`, `limit-within`, `limit-bounds`), squeeze
  (`limit-squeeze`), and with `Max` limits of max, min and |·|. `Products` and `Inverses`: limits of
  products (bounds |l| ≤ 1 + l², no max) and of inverses (l · m ≈ 1).
- `Analysis.Cauchy`: `CauchyModulus x μ` (any modulus μ : Γ × N ⇒ N), the subsequence
  along μ is regular, so has a limit with a rate in a Cauchy-complete F (`cauchy-limit`);
  `LimitRate ⇒ Converges` with Archimedes, so a Cauchy sequence converges locally
  (`cauchy-converges`). Bridge: a rate or regularity gives a Cauchy modulus
  (`rate⇒cauchy`, `regular⇒cauchy`).
- `Analysis.Continuity`: `Continuous f` for f : Γ × F ⇒ F (parameters Γ): a bound
  and a modulus, both morphisms, valid on every bounded set |x| ≤ K, uniformly in the
  stage. Constants, the identity, composition, −, +, · and max are continuous, and
  so are inverses of functions bounded below by a positive c; hence polynomials
  (`poly-example`). Continuity of min of moduli needs `Max`. A function bounded and
  Lipschitz on bounded sets, with bound and constant given as morphisms of K, is
  continuous (`lipschitz-cont`). Also min and |·| (`min-cont`, `abs-cont`), and a
  continuous f carries a bounded convergent sequence to a convergent one
  (`cont-converges`). Reindexing (`cont-stable`), quotients (`div-cont`), powers
  (`pow-cont`). Closed intervals by clamping: x ↦ max a (min b x) is continuous and the
  identity on [a, b], so f continuous on [a, b] is `ContinuousOn a b f`, continuity of f
  composed with the clamp; 1/x on [a, b] for 0 < a (`recip-on`).
- `Analysis.Bridge`: the specification's `IsLimit` (|x n − l| ≤ 1/(n+1)) is an ε–N
  limit with rate μ = π₂ (`limit⇒rate`, `limit⇒converges`); a limit with any rate μ is
  an `IsLimit` of n ↦ x (μ (2n + 1)) (`rate⇒limit`).
- `Properties.SupDedekind`: in the Dedekind reals (with Heyting subobjects) an
  inhabited, bounded-above, upper-located set S ⊆ Γ × R has a sup, the value of the
  cut L = {q | ∃u > q. ∃s ∈ S. u < s}, U = {q | ∃u < q. ¬∃s ∈ S. u < s}; no countable
  choice.
- `Analysis.IVT`: approximate IVT (`approx-ivt`). For continuous f in an Archimedean F,
  a ≤ b, f a < 0 < f b and ε > 0, locally some x ∈ [a, b] has |f x| ≤ ε. The proof
  walks the clamped grid min b (a + iδ), δ the modulus for ε, by induction on N over
  a disjunction (`walk`): no choice and no division by the number of steps. Variants at
  the stage itself (`approx-ivt′`), for f a > 0 > f b (`approx-ivt-rev`), and for
  f a ≤ 0 ≤ f b (`approx-ivt≤`: two cotransitivity splits, glued with `glueᴸ`).
- `Analysis.Series`: partial sums by primitive recursion (`psum`); induction on N for
  ≤ via the equation max u v = v (`≤-ind`), and for ≈ (`≈-ind`). Comparison test
  (`comparison`): if |a n| ≤ b n and Σ b has a Cauchy modulus μ, Σ a has the modulus
  k ↦ μ (2k + 1). Geometric series (`geometric`): for 0 ≤ q < 1 in an Archimedean F,
  Σ qⁿ converges to ρ with (1 − q) ρ = 1, via (1 − q) Σ_{i<n} qⁱ = 1 − qⁿ
  (`geo-closed`) and Bernoulli qⁿ (1 + n (1 − q)) ≤ 1 (`bernoulli`); locally an explicit
  rate (`geo-rate`, index M (k + 1) once 1/(1 − q)² < M) and Cauchy modulus
  (`geo-cauchy`). `Alternating`: for a ≥ 0 non-increasing, every block of Σ (−1)ⁿ aₙ is
  bounded by its first term (`alt-block`), so a (ν k) ≤ 1/(k+1) gives the Cauchy modulus
  k ↦ ν (2k + 1) (`alternating`). `SeriesLimits`:
  convergent series add and scale (`series-+`, `series-scale`), their terms tend to 0
  (`series-vanish`), and the comparison test gives a local limit (`comparison-converges`).
- `Analysis.Extreme`: approximate extreme value theorem (`approx-evt`). For continuous
  f, a ≤ b and ε > 0, locally some x ∈ [a, b] has f y < f x + ε for all y ∈ [a, b]. The
  running max M n over the clamped grid is a primitive recursion; two inductions on N
  show it bounds f (`sweep`) and is nearly attained (`hit`).
- `Analysis.Descent`: convergence is local (`limit-local`), so limits chosen on a cover
  agree by uniqueness and descend to one morphism (`limit-descend`).
- `Analysis.Ratio`: Σ 2⁻ⁿ has an explicit Cauchy modulus (`geo½-cauchy`), with no
  Archimedes or completeness; the ratio test (`ratio-test`): if |a 0| ≤ 1 and
  |a (n+1)| ≤ |a n|/2, Σ a has a Cauchy modulus (by `comparison`).
- `Analysis.Exp`: term (x, n) = xⁿ/n! by primitive recursion and expS = Σ term. In a
  Cauchy-complete Archimedean F, Archimedes gives locally K > 2(1 + x²) and
  L > 1 + term (x, K)², the tail term (x, K + i)/(L + 1) passes the ratio test, and
  shifting back (`limit-unshift`) gives a local limit of expS; these descend to
  `exp : F ⇒ F` with `exp-converges : Converges expS exp`.
- `Analysis.ExpContinuity`: for |x|, |y| ≤ K and |x − y| ≤ δ, induction gives
  |term (x, n)| ≤ term (K, n) and |term (x, n) − term (y, n)| ≤ δ term (K, n − 1), so
  |expS (x, n) − expS (y, n)| ≤ δ expS (K, n) (`expS-diff`). Partial sums at K ≥ 0
  are below exp K (`expS≤exp`, via `Limits.limit-≤` and `limit-shift`), and the bounds
  pass to the limit (`Limits.limit-within`): |exp x| ≤ exp K (`exp-bound`) and
  |exp x − exp y| ≤ δ exp K (`exp-lipschitz`). `Continuity.lipschitz-cont` turns these
  into `exp-continuous`.
- `Analysis.Sums`: laws of finite sums (congruence, +, scaling, shift, split, monotonicity,
  domination) and `psum-bounded`, which lets a summand be changed only on i < n. The
  indicator `isz` of zero writes the truncation [i ≤ n] without an order on N.
- `Analysis.Binomial`: with tr (z, n, i) = [i ≤ n] term (z, n − i), facts proved by
  `Order.by-diag` give the binomial theorem Σ_{i≤n} term (x, i) tr (y, n, i) =
  term (x + y, n) (`Conv.binomial`), the triangle sum Σ_{i<n} term (x, i)
  expS (y, n ∸ i) = expS (x + y, n), and the gap expS x · expS y − expS (x + y) as a
  single sum (`Conv.gap`).
- `Analysis.ExpAdd`: for |x|, |y| ≤ K the gap is dominated termwise by the gap at K, K,
  which is at most expS (2K, 2n) − expS (2K, n); that tends to 0
  (`Limits.limit-double`), so `exp-+ : exp (x + y) ≈ exp x · exp y`.
- `Analysis.Sup`: the exact sup of f on [a, b] (`IsSup`: an upper bound, approached
  within every ε > 0), in a Cauchy-complete Archimedean F. Cauchy completeness takes
  sequences indexed by N, and without countable choice a real modulus of continuity
  gives no N-indexed mesh, so the modulus is Bishop's ω : Γ × N ⇒ N (`UniformModulus`),
  possibly only local; a Lipschitz f has one (`lipschitz-modulus`). On Γ × N the
  `evt-core` grid max s n at the mesh fixed by ω (2n + 1) is regular, its limit is the
  sup, and sups are unique (`sup-unique`), so local sups descend (`sup-exists`).
- `Properties.MaxCauchy`: the Cauchy reals have max. On ℚ, max is a definition by
  cases on the boolean test `lt?` (`Categories.Object.Rationals`); it is 1-Lipschitz,
  so maxima of regular rational sequences are regular, and maxima pass to limits.
*Status: done.* Each module checks in well under a minute.

**M10 – Power series.** Generalise the one-off series of `Exp` to power series over any
Cauchy-complete Archimedean ordered field object F, as the first step towards Taylor
expansion (derivatives and Taylor's theorem with remainder are a later milestone that
reuses this one).
- *Data.* A power series is a coefficient sequence c : Γ × N ⇒ F with a radius r > 0
  and a bound K, |cₙ| rⁿ ≤ K for all n (Cauchy–Hadamard in bounded form, no lim sup).
  The partial sums Σ_{i<n} cᵢ xⁱ are a primitive recursion, as `expS`.
- *Convergence.* For |x| ≤ s < r the terms are dominated by K (s/r)ⁿ, so the comparison
  test against the geometric series (`geo-cauchy`) gives a Cauchy modulus, locally, and
  completeness a local limit. Limits are unique, so they descend (`Descent`) to a global
  sum on the open disc, expressed with ContinuousOn-style clamping to |x| ≤ s for each
  s < r.
- *Continuity.* The sum is Lipschitz on |x| ≤ s (via xⁿ − yⁿ = (x − y) Σ xⁱ yⁿ⁻¹⁻ⁱ and
  n (s/r)ⁿ⁻¹ summable), hence continuous; this subsumes `ExpContinuity`.
- *Algebra.* Sums and scalar multiples of power series, and the Cauchy product
  (generalising `ExpAdd`/`Binomial`), on the smaller radius.
- *Re-centring (the Taylor expansion).* For |a| < r the series re-expands about a with
  coefficients bₖ = Σₙ C(n, k) cₙ aⁿ⁻ᵏ and radius r − |a|; the proof is a rearrangement
  of an absolutely convergent double series, dominated as in `ExpAdd`.
- *Instances.* `exp` (radius any r, via an Archimedean bound on rⁿ/n!), the geometric
  series 1/(1 − x) on |x| < 1, and then sin, cos, log (1 + x) as new functions.
- *Layout.* `Analysis/PowerSeries.agda` (data, partial sums, convergence, entire series),
  `Analysis/PowerBounds.agda` (estimates on powers), `Analysis/PowerSeriesContinuity.agda`,
  `Analysis/PowerSeriesAlgebra.agda` (sums, products; helpers in `Analysis/CauchyProduct.agda`),
  `Analysis/Recentre.agda` (helpers in `Analysis/Binom.agda`, `Analysis/RecentreCore.agda`,
  `Analysis/RecentreTriangle.agda`, `Analysis/RecentreSum.agda`), `Analysis/Elementary.agda` (instances).
*Status: done* (2026-12-06) — all modules `--safe`, `make check` passes. Types
declared first (2026-12-05), then proved. Helper modules split off to stay under
the 2 GB budget: `PowerBounds`, `CauchyProductCore`/`CauchyProduct`, `Binom`,
`RecentreCore`, `RecentreTriangle`, `RecentreSum`. Slowest: CauchyProduct and
RecentreCore (~12–13 s, ~1.5 GB).

**M11 – Use the internal logic where it was left out.** Logic.md §6 audits where ℚ and ℝ
are defined or proved with hand-built subobjects, `⊩-∨`/`⊩-glue` calls and explicit covers
rather than `Formula`, `Locally` and `Induction`. This milestone closes those gaps, with
no change to any public statement. Types first: each item keeps its exported types, and
only the proofs and the definitions of the subobjects move.
- *ℤ and ℚ order.* `<`, `≤`, `#` on `Categories.Object.{Integers,Rationals}` and
  `Rationals/Ordered` as formulas (`#` as `<ᶠ ∨ᶠ` its converse), with `#-split`, `≟-split′`,
  `#-intro/inl/inr` going through `sound`. Removes the `swap ^*` plumbing.
- *Dedekind order.* `<-cotrans` in `Construction/Dedekind/Order` and the located axiom in
  `Properties/Cauchy` proved through a `∨ᶠ` formula or `glueᴸ`, not manual `⊩-local`.
- *Cauchy order.* `<ℝₛ` in `Construction/Cauchy/Order` as a formula (the representative
  `q ⁂ q` as a term); `lt-intro`/`lt-elim` and the ∨-split by `sound` and `glueᴸ`.
- *Dedekind rationals and products.* `Lᵠ/Uᵠ`, `MulLₛ`, `L⁻`, `Lp/Up′` as formulas, with
  `Negₛ` left alone.
- *`N-ind-⊨`.* Use it in `Extreme` and `Bridge`, so base and step are stated through `⊨`.
- *Budget.* Each touched module stays under 1 min and 2 GB (`Performance.md`). Large
  formula readings stay `opaque`. A conversion that makes a module slower or bigger is
  reverted and the reason recorded.
- *Done when* `make check` passes, Logic.md §6 lists no gap, and line counts and times are
  recorded per module.
*Status: **done** (2026-12-20).* All six gaps of Logic.md §6 closed with no public type changes and zero reverts (full before/after line counts, timings, and peak RAM recorded in Logic.md §6; every touched module checks faster than baseline). Lifted `#⇔` into `OrderedField.Relations` (with `hiding (#⇔)` in `Reals/Instance/Setoids/External.agda`), removing `swap ^*` across `Integers`, `Rationals`, `Rationals/Ordered`, `Dedekind/Inverse`, `Cauchy/Order`, and `Universal/Subfield`; converted `Integers` (`<ₛ`, `≤ₛ′`, `#ₛ`), `Rationals` (`<ₛ`, `≟-split′`), `Rationals/Ordered` (`<ₛᴿ`), `Dedekind/Order` (`<-cotrans`), `Properties/Cauchy` (`loc`), `Cauchy/Order` (`opaque <ℝₛ` + `<ℝ-cotrans`), and `Dedekind/Rational` (`Lᵠ`, `Uᵠ`) to `Formula` + `sound`; converted `Extreme` (`sweep`, `hit`) and `Bridge` (`climb`, `≈-ind`) to `N-ind-⊨`. `make layout` and `make check` pass (`18m38s`, all `--safe`; `Everything.Categorical` 10.34 s / 1429 MiB warm, `Everything.Setoids` 21.5 s / 1748 MiB).

**M12 – Library layout.** Separate the stdlib-based development from the categorical one,
joined by the isomorphism in Setoids. Originally scheduled after M11, so renames do not collide with proof
changes (actually completed 2026-12-06, before M11 on 2026-12-20). Pure renaming: no statement or proof changes.
- *Stdlib side.* `Data/Real/Bishop/…`, `Data/Real/Rational.agda` and `Rational/Represent.agda`
  (formerly `Reals/Bishop/*`, `Reals/Rational*`). These import no `Categories.*`.
  The root name is a project prefix, since `Data.Real` may collide with a future stdlib
  module.
- *Categorical side.* `Categories/Internal/…` unchanged. `Categories/Object/Reals/{Specification,
  Construction,Properties,Analysis}` (formerly `Reals/{Specification,Construction,
  Properties,Analysis}`). `RingSolver`, which is generic and stdlib-only, is now `Data/Real/Algebra/Solver/Ring.agda`.
- *Bridge.* `Reals/Instance/Setoids/…` stays, with `Comparison.agda` as the headline
  theorem: Bishop's reals, as a Cauchy reals object in Setoids 0ℓ 0ℓ, are isomorphic as
  an ordered field to the quotient construction (`cauchy-unique`). `Headline.agda` states
  this theorem in one place, with the two fields it relates.
- *Mechanics.* Rename with `git mv`; update imports, `agda-reals.agda-lib`, the Makefile,
  `Everything.agda`, the index modules, PLAN.md §4, Logic.md §7 and Audit.md. Check with
  `make check`, and confirm times and memory are unchanged.
- *Done when* nothing under `Data/Real` imports `Categories.*` (the `layout` target of the
  Makefile, a prerequisite of `check`, guards it) and `make check` passes.
*Status: done (2026-12-06).* The move and rewrite are scripted in `scripts/m12-rename.py`.
No statement or proof changed. `Reals.Instance.Setoids.*` stays as the bridge.

**M13 – Abstract structures at the setoid level.** A layer of pure abstract structures over
stdlib setoids, in the `Is…`/bundle style of `Algebra.Structures`/`Algebra.Bundles` and
`Relation.Binary`. It lets external code state results against ordered fields, lattices,
exponentials and the reals by their properties, without the internal logic, ℚ or any
construction. The existing constructions become instances in separate modules.
Prompted by agda-mlir, a `--without-K --safe` Agda DSL emitting MLIR whose scalar
semantics is parameterised by stdlib semirings. Its next rewrites need softmax shift
invariance, log-sum-exp, max-reduce/max-pool laws and division by apart elements,
stated abstractly and then shown to have a model (Bishop's reals).
Types first: each sub-step declares its records and headline lemma types before any proof.

*Constraints* (from §1a, and from agda-mlir as a dependency):
- `--without-K --safe`, no postulates, no instance arguments; side conditions are
  explicit evidence (`y # 0#`, `0# < x`).
- `Data/Real/Abstract/` imports only stdlib (`Algebra.*`, `Relation.*`, `Data.Product`,
  `Data.Sum`, `Data.Nat` for `fromℕ`, `Function`). It does not import `Data.Rational`,
  any other `Data.Real.*` module, `Reals.*` or `Categories.*`. Ring identities may use one
  solver, `Abstract/Solver/Ring`. That module is stdlib's `Algebra.Solver.Ring` with ℤ
  coefficients (n ↦ n × 1), so the zero test is ℤ's decidable equality and `solve` is
  complete for commutative rings. It is the only module that imports `Algebra.Solver.*`
  or `Tactic.*`. Loading it costs about 2–3 s per importing module, so use it where hand
  proofs would be long (M14b), not by default. (Until M14b the rule was no ring solver at
  all; changed 2026-12-12.) A second Makefile `layout` check guards all of this.
- Each abstract module checks in seconds. Each structure declares only what it needs:
  the order and lattice need no ring, `Exp` needs no completeness.
- Bundles project to stdlib's: `commutativeRing`, `ring`, `semiring`, `rawSemiring`,
  `heytingField`, `strictPartialOrder`, `apartnessRelation`, and `lattice`.

*a. Pseudo-orders and lattices* (`Abstract/Order/{Structures,Bundles,Properties}`,
`Abstract/Lattice/{Structures,Bundles,Properties}`).
- `IsPseudoOrder _≈_ _<_` (Troelstra–van Dalen Def. 5.2.1; HoTT book §11.2, a "strict
  pseudo-order"): `isEquivalence`, `<-resp-≈`, `asym`, `cotrans` (stdlib's
  `Cotransitive`), and `≤-antisym : ¬ y < x → ¬ x < y → x ≈ y`. stdlib has none.
  Derived: `_≤_ = ¬ (y < x)`, `isStrictPartialOrder`, `≤-isPartialOrder`, and the mixed
  transitivities `<-≤-trans`, `≤-<-trans`.
- `IsApartnessPseudoOrder _≈_ _#_ _<_`: the apartness relation is a parameter, not
  defined from `<`, and must agree with the equality and the order. Fields:
  `isPseudoOrder`, and `#⇔<⊎> : x # y ⇔ (x < y ⊎ y < x)` (Bridges–Vîță §2.1;
  Troelstra–van Dalen §5.2). Derived from these, not assumed: `#-resp-≈`,
  `isApartnessRelation`, and `#-tight : Tight _≈_ _#_`. So `_#_` respects `≈`, and
  `¬ x # y ⇔ x ≈ y`. A model may give its own `_#_`, for example
  "∃ n. 2/(n+1) < ∣xₙ − yₙ∣" on regular sequences, or a decidable `≢` on a discrete field.
  For an order without one,
  `canonical : IsPseudoOrder _≈_ _<_ → IsApartnessPseudoOrder _≈_ _<⊎>_ _<_`
  uses `x < y ⊎ y < x`.
- `IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_` (needs no `_#_`): `isPseudoOrder`, congruence, `x ≤ x ⊔ y`,
  `y ≤ x ⊔ y`, and the constructive lub axiom `z < x ⊔ y → z < x ⊎ z < y`, with duals
  for `⊓` (Bridges–Vîță §2.1). Derived: `⊔-lub`, `max x y ≤ z ⇔ x ≤ z × y ≤ z`,
  `<-⊔`, the semilattice laws (assoc, comm, idem, absorption), and stdlib `isLattice`
  and `isDistributiveLattice`.

*b. Ordered Heyting fields* (`Abstract/Field/{Structures,Bundles,Properties}`,
`Abstract/Field/Lattice`).
- `IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_`, with the parameters in the order of
  stdlib's `Algebra.Apartness.Structures` and then `_<_`. Fields: `isCommutativeRing`,
  `isApartnessPseudoOrder`, `0<1`, `+-mono-< : x < y → x + z < y + z`,
  `*-pos : 0# < x → 0# < y → 0# < x * y`,
  `#⇒invertible : x # 0# → Σ[ y ∈ A ] x * y ≈ 1#`, `invertible⇒# : x * y ≈ 1# → x # 0#`.
  Derived: `isHeytingField` (stdlib `Algebra.Apartness`), including stdlib's
  `x # y → Invertible 1# _*_ (x - y)` form, so the bundle projects to `HeytingField`
  with the same `_#_`. A record with no redundant fields is chosen over one with an
  `isHeytingField` field: that would repeat the apartness axioms, which follow from
  `#⇔<⊎>`.
- Division on apart elements: `_⁻¹[_] : (x : A) → x # 0# → A` and
  `div : (x y : A) → y # 0# → A`, with `⁻¹-cong : x ≈ y → (p : x # 0#) (q : y # 0#) →
  x ⁻¹[ p ] ≈ y ⁻¹[ q ]`. Congruence ignores the proofs, by uniqueness of inverses.
- Derived laws: `div x y p * y ≈ x`, `div x x p ≈ 1#`, `0< ⇒ #0`,
  `0< ⇒ 0< ⁻¹`, `0< + 0<`, `0≤ + 0<`, `≤`-monotonicity of `+` and of `*` by
  nonnegatives, `-` antitone, squares nonnegative, and `0 ≤ c → c # 0 → 0 < c`.
- `Field/Lattice`: a field with a pseudo-ordered lattice on the same order. Derived:
  `(x + c) ⊔ (y + c) ≈ (x ⊔ y) + c`, `0# ≤ c → (x ⊔ y) * c ≈ (x * c) ⊔ (y * c)`, the
  duals for `⊓`, and `-(x ⊔ y) ≈ (-x) ⊓ (-y)`.

*c. Exponential and logarithm* (`Abstract/Exp/{Structures,Bundles,Properties}`).
- `IsExp F exp`: `exp-cong`, `exp-0 : exp 0# ≈ 1#`,
  `exp-+ : exp (x + y) ≈ exp x * exp y`, `exp-mono-< : x < y → exp x < exp y`,
  `exp-reflects-< : exp x < exp y → x < y`.
  `exp-pos : 0# < exp x` is derived: `exp x` is a square and invertible. `exp-mono-<`
  is needed, since `exp = const 1` satisfies the rest. `exp-reflects-<` (strong
  extensionality) is needed too: constructively the others give only
  `exp x < exp y → ¬ y < x`. Any continuous model satisfies it (decided 2026-12-12).
- Derived: `exp x # 0#`, `exp (- x) ≈ exp x ⁻¹`, `exp (x - c) ≈ div (exp x) (exp c) _`,
  `exp-<⇔`, `exp-mono-≤`, `exp-reflects-≤`, and `exp` is injective.
- Optional `IsLog`: `log : (x : A) → 0# < x → A`, proof-irrelevant congruence,
  `exp (log x p) ≈ x`, `log (exp x) _ ≈ x`. Derived: `log` of a product, `log 1 ≈ 0`,
  `log` injective, `log-mono-<` and `log-reflects-<`.
- Softmax shift invariance and log-sum-exp need only a + b + c. They are proved
  downstream, in agda-mlir.

*d. Archimedean and completeness predicates* (lower priority).
- `Abstract/Archimedean`: `IsArchimedean F = ∀ x → Σ[ n ∈ ℕ ] x < fromℕ n`.
  `fromℕ` comes from the ring, so ℕ is the only number type imported.
- `Abstract/Complete`: `IsRegular`, `IsLimit` and `IsCauchyComplete`, with moduli
  `1/[1+ n ]` taken as inverses of positive naturals in `F`, so there is no ℚ.
  Bundle: `CauchyCompleteArchimedeanField`, the objects of `ℝ-Fields`.
- `Data/Real/Specification` (outside `Abstract`; imports stdlib ℚ): the unique ring map
  `ℚ → F`, `IsRationallyApproximable`, `IsCuts`/`IsDedekindComplete`, and the bundles
  `CauchyReals` and `DedekindReals`, matching `Categories.Object.Reals.Specification`.

*e. Adding −∞* (optional; `Abstract/Lattice/Bottom`). No new construction: stdlib
already has it. `Relation.Nullary.Construct.Add.Infimum` gives `A ₋` with `⊥₋` and `[_]`,
and `Relation.Binary.Construct.Add.Infimum.{Equality,Strict,NonStrict}` give `≈₋`, `<₋`
and `≤₋`. `Algebra.Construct.Add.Identity`, on the same `Pointed` type, gives
`liftOp _⊔_` with `⊥₋` as unit (`isMonoid`). Only the missing lemmas are added, as
candidates for upstreaming:
- lifting commutativity and idempotence, so that `(A ₋, liftOp _⊔_, ⊥₋)` is a stdlib
  `IsIdempotentCommutativeMonoid` for max-folds over possibly empty index sets;
- `<₋` is a pseudo-order when `<` is (cotransitivity and `≤-antisym` up to `≈₋`), and
  `[_]` preserves and reflects `<`, `≤` and `⊔`;
- a fold over a nonempty index set is `[ ]` of the unlifted fold.

*f. Instances* (separate, possibly heavy modules).
- `Data/Real/Bishop/Instances`: Bishop's ℝ as `OrderedHeytingField`, with its `_#_` from
  `Bishop/Base`, which is `x < y ⊎ y < x`, so `#⇔<⊎>` holds by definition. Also as
  `PseudoOrderedLattice` and `CauchyReals`. The proofs are mostly re-exports of
  `Bishop/Properties/*`.
- Internal split: `Categories.Object.OrderedField` gets an internal `IsPseudoOrder`
  (`<-asym`, `<-cotrans`, `≤-antisym`), field for field the external one, and
  `IsOrderedField` contains it. The exported names stay as they are, through `open … public`.
  The internal `#ₛ` stays defined as `<ₛ ∨ swap^* <ₛ`. The bridge sends an external `_#_`
  to it through `#⇔<⊎>`.
- `Reals/Instance/Setoids/External`: any external `OrderedHeytingField ℓ ℓ` (and
  Archimedean, Cauchy, `CauchyReals`) is the internal structure in `Setoids ℓ ℓ`. It
  comes with unfolding lemmas: `<`, `≤`, `≈`, `Within` pointwise, and `Locally` at `⊤` as `Σ`.
  `Setoids/OrderedField` and `Setoids/Cauchy` become this bridge applied to Bishop, and
  `Headline` is unchanged.
- `Reals/Instance/Setoids/Exp`: the series `exp` of `Analysis.Exp`/`ExpAdd`, at Setoids,
  read back as an external `IsExp` on any external `CauchyReals`, Bishop's in particular.
  New internal lemmas needed: `exp-0`, and `0 < x → 1 + x ≤ exp x`, which gives
  monotonicity. `log` via `Analysis.Elementary`'s `log (1 + x)` is deferred.
- Levels: the bridge needs carrier, equality and order all at one level `ℓ`, as
  Bishop's are at `0ℓ`. Mixed levels are deferred.

*Order of work:* a → b → f (Bishop as field and lattice) → c → f (internal split,
bridge, Bishop exp) → d → e. The first three give agda-mlir everything except a model
of `exp`.
*Done when* `make check` passes; `layout` guards `Abstract`; every abstract module checks
in seconds, with times recorded in Performance.md; Bishop's ℝ is an instance of a, b and c.
*Status: a done (2026-12-12).* Design agreed 2026-12-12. In a, the derived order lemmas
are members of the records, as in stdlib, so `Order/Properties` holds only `canonical`.
The lattice axioms are `x≤x⊔y`, `y≤x⊔y`, `⊔-<-split` and their `⊓` duals. Additions:
`⊔-lub-<`, `⊓-glb-<`. Distributivity holds constructively, through cotransitivity and the
split axioms. Each module checks cold in under 1 s and 180 MB.
*Status: b done (2026-12-12).* `IsOrderedHeytingField` takes its parameters in the order of
stdlib's `IsHeytingField` (`_≈_` as module parameter, then `_#_ _+_ _*_ -_ 0# 1# _<_`);
`+-mono-<` takes `z` explicitly. Extra members: `x<y⇔x-y<0`, `y<x⇔0<x-y`, `#⇔-#0`
(needed for `isHeytingField`). `Field/Properties` is parameterised by the structure and is
re-exported by the bundle; extras: `*-reflects-<-pos`, `0<*⇒#0{ˡ,ʳ}`, `*-<⇒#0ʳ`,
`+-reflects-{<,≤}`, `⁻¹-#0`, `0<*⇒0<{ˡ,ʳ}`. `Field/Lattice` takes an `IsOrderedHeytingField`
and an `IsPseudoOrderedLattice` as two parameters sharing `_≈_`/`_<_` (no combined record).
Lesson: `with` inside large `where` contexts cost 20 s there; eliminators instead.
*Status: c done (2026-12-12).* `IsExp F exp` and `IsLog F exp log` take the field's
`IsOrderedHeytingField` as a parameter (as `Field/Lattice` does), with `exp` and `log` as
parameters, as in stdlib. `IsLog` has fields `isExp`, `log-cong`, `exp-log`, `log-exp`. The
bundles are `OrderedHeytingFieldWithExp` and `OrderedHeytingFieldWithLog`. `Exp/Properties`
is parameterised by `IsExp`, with a submodule `Log` parameterised by `IsLog`. It includes
`exp-shift-div`, the single-term softmax shift invariance. `exp-reflects-<` was added as a
fifth axiom after the four planned ones proved too weak for it. Each module checks cold in
under 1.5 s and 210 MB.
*Status: d done (2026-12-12).* `Abstract/Archimedean` (module parameter `F`, so `fromℕ F`,
`IsArchimedean F`; `fromℕ n = n × 1#` from stdlib's `RawSemiring` repeated addition, with
`0≤fromℕ`, `0<fromℕ-suc`, `fromℕ-mono-≤`, `fromℕ-+`) and `Abstract/Complete` (`1/[1+_]` as the
`⁻¹[_]` of `fromℕ (suc n)`, record `Within`, `Within-resp-≈`, `IsRegular`, `IsLimit`, record
`IsCauchyComplete`, and `limit-unique : IsArchimedean → IsLimit x l → IsLimit x l′ → l ≈ l′`, proved
through `small-modulus`: `0 < d` gives `n` with `1/[1+ n ] + 1/[1+ n ] < d`).
`Abstract/Complete/Bundles` has `CauchyCompleteArchimedeanField`. `Data/Real/Specification` takes
the field as a module parameter too (`⌜_⌝`, `fromℤ`, `⌜0⌝`, `⌜1⌝`, `IsRationallyApproximable`,
`IsCutValue`, `IsDedekindComplete`), with `Specification/Cut` (`IsCut`, field-free, on predicates
of ℚ) and `Specification/Bundles` (`DedekindReals`, `CauchyReals`). Deviations: the bundles are in
separate files because a parameterised module cannot hold them; `CauchyReals` carries
`isArchimedean` as a field (deriving it from approximability needs a natural bound of `⌜ q ⌝`,
not done) and projects to `CauchyCompleteArchimedeanField`; `⌜_⌝` has no congruence proof (ℚ equality is
`≡`) and no additivity or multiplicativity proof (not needed for the statements).
`Bishop/Instances/Complete` gives `isArchimedean`, `isCauchyComplete`,
`isRationallyApproximable`, `cauchyCompleteArchimedeanField` and `cauchyReals`, relating the abstract
notions to Bishop's by `fromℕ≃`, `1/[1+]≃`, `⌜⌝≃fromℚ` (and `Within⇔∣∣≤`: `dist⇒Within`,
`Within⇒dist`). Performance: comparing ℝ terms is by eta, and normalised the proofs in `+-regular`,
`neg-regular` and `inv`, so the instance took minutes. These three are now `opaque`
(`Bishop/Base`, `Instances/Field.inv′`: a small change to committed files; all dependents recheck
unchanged, in 10-16 s each), all ℝ implicits are written out, and congruences are proved for
variables. Each abstract module checks cold in 1.2-1.5 s (about 220 MB), `Specification*` in 4-4.5 s and
600 MB, `Instances/Complete` in 6 s and 780 MB.
*Status: e done (2026-12-12).* `Abstract/Lattice/Bottom`, over an `IsPseudoOrderedLattice`:
`_⊔₋_ = liftOp _⊔_`, `isIdempotentCommutativeMonoid` and its bundle `idempotentCommutativeMonoid`
(stdlib `isMonoid` for associativity and unit; commutativity and idempotence added),
`isPseudoOrder₋ : IsPseudoOrder _≈₋_ _<₋_` (`<₋-cotrans`, `≤₋-antisym` added; the rest from stdlib's
`<₋-resp-≈₋`, `<₋-asym`), `[]-<⇔`, `[]-≤⇔`, `[]-≈⇔`, `[]-⊔`, and `fold-[]` (for `List⁺.foldr₁`
and `List.foldr _⊔₋_ ⊥₋ ∘ map [_] ∘ toList`). The order is stated with `¬ y <₋ x` (the `_≤_` of the lifted
pseudo-order); stdlib's `_≤₋_` over our `≤` is related by `≤₋⇔¬<₋`. `⊓` is not lifted (`⊥₋` is not its
unit). Checks cold in 1.4 s and 205 MB.
*Status: f, Bishop as field and lattice, done (2026-12-12).* The rest of f is in the next paragraph.
`Bishop/Instances/{Order,Lattice,Field}` give `isPseudoOrder`, `isApartnessPseudoOrder`, `isPseudoOrderedLattice`,
`isOrderedHeytingField` and the bundles `pseudoOrder`, `apartnessPseudoOrder`, `pseudoOrderedLattice`,
`orderedHeytingField` (all at `0ℓ`), re-exported by `Bishop/Instances` and not by `Data.Real.Bishop`. All fields are
existing Bishop lemmas except `Bishop.Properties.Lattice.⊔-<-split` and `⊓-<-split` (new, five lines each: at the
witness index the ℚ max/min is one of its arguments). Deviations: none in the abstract layer; `_#_` is Bishop's own
`x < y ⊎ y < x`, so `#⇔<⊎>` is `mk⇔ id id`; the field's `#⇒invertible` uses `inv`/`inv-inverseʳ`, not the stdlib-shaped
`Field.#⇒invertible`. Each Instances module checks cold in about 6 s and 0.8 GB (almost all of it loading Bishop).
*Status: f, the rest, done except the Bishop refactor (2026-12-12).* (1) `IsPseudoOrder` (`<ₛ`, `<-asym`,
`<-cotrans`, `≤-antisym`, with the derived order lemmas) is now a record inside `IsOrderedField`
(field `isPseudoOrder`, `open … public`); five constructor sites updated, no downstream name changed, no module
slower (OrderedField 12-13 s cold before and after). (2) `Setoids/External` (generic over an external
`OrderedHeytingField ℓ ℓ ℓ ℓ`) gives `orderedField` with pointwise lemmas `<⇔ ≤⇔ #⇔ +-pt ·-pt -pt`; satellites
`External/{Naturals,Complete,Lattice,CauchyReals}` give internal `IsArchimedean`, `IsCauchyComplete`,
`Lattice.Max` (explicit `⊔`, `⊓` and an `IsPseudoOrderedLattice` over E's order) and `CauchyReals` over `SetoidsQ`.
Choices are made on the discrete cover. Deviation: the old `Setoids/OrderedField` and `Setoids/Cauchy` are kept
(Bishop-specific, `Comparison`/`Headline` unchanged); the bridge sits beside them and is exercised by `Exp`/`BishopExp`.
Bishop's `_≤_` is a record while the external one is `¬ y < x`, so replacing them is a separate job.
(3) `Analysis/ExpOrder` proves `exp-0`, `1+≤exp`, `1<exp`, `exp-inv`, `0<exp`, `exp-mono-<`, `exp-reflects-<`
(Lipschitz bound with K = δ = ∣d∣ gives 0 < ∣d∣, hence d # 0; the branch d < 0 is refuted by exp-mono-<) and
`exp-cong`. `Setoids/Exp` (module `Series` over a lattice) gives `isExp`; `Setoids/BishopExp` gives
`orderedHeytingFieldWithExp`. Lesson: two private copies of the same `E = f R` (one in `External/CauchyReals`, one in
`Exp`) made `Exp ... orderedField max` cost 70 s in conversion; exporting `E` and using that one: 9 s.
*Status: cleanups done (2026-12-12); **M13 done**.* (1) `Specification.CauchyReals` no longer has an
`isArchimedean` field: `Specification.approximable⇒archimedean : IsRationallyApproximable → IsArchimedean`
derives it (`x ≤ ⌜q 0⌝ + 1/[1+ 0] ≤ fromℕ (suc m) < fromℕ (suc (suc m))`, `m = ∣ ↥ (q 0) ∣`), through new
`fromℤ-≤`, `1/[1+]≤1`, `⌜⌝≤fromℕ`, `fromℕ<suc`; the bundle exports `isArchimedean` as a derived member under
the same name. `DedekindReals` keeps it as an axiom. Only constructor site changed: `Bishop/Instances/Complete`.
(2) `Setoids/OrderedField` (221 → 15 lines) is `External orderedHeytingField`, `Setoids/Cauchy` (404 → 27) is
`External.CauchyReals Bishop.cauchyReals` re-exporting `orderedField`, `isArchimedean`, `isCauchyComplete`,
`isRationallyApproximable`, `cauchyReals`. `Comparison`, `Headline`, `CauchyConstruction` are unchanged, and
Headline's statement too: nothing downstream used the hand-built pointwise lemma names. The hand-built
Bishop-specific internal construction is gone. `OrderedField` and `Cauchy` are separate applications of the bridge
(different `E` expressions) that no module mixes, so there is one copy per flow.

**M14 – Abstract analysis at the setoid level.** Two further requests from agda-mlir, built on
M13's abstract layer and under the same constraints (M13 *Constraints*: stdlib-only under
`Data/Real/Abstract`, no instance arguments, types first, each abstract module checks in
seconds). Models live in `Reals/Instance/Setoids/` when they need the categorical layer.

*a. The natural exponential* (`Abstract/Exp/Natural`).
- `IsNaturalExp F exp`: an `IsExp` together with `1+≤exp : ∀ x → 1# + x ≤ exp x`. This is a
  refinement of `IsExp`, not a change to it. `IsExp` alone is also satisfied by `a^x` for
  any base `a > 1`; the extra axiom pins the base to `e`.
- Smart constructor `mkIsNaturalExp` from `exp-cong`, `exp-+` and `1+≤exp` alone. The other
  `IsExp` fields follow:
  - `exp-0`: `exp 0 ≥ 1` makes `exp 0` invertible, and `exp 0 ≈ exp 0 * exp 0`;
  - `exp-mono-<`: `0 < d` gives `exp d ≥ 1 + d > 1`;
  - `exp-reflects-<`: `exp d > 1` gives `1 - d ≤ exp (- d) < 1`, so `0 < d`.
- Derived bounds: `exp x ≤ div 1# (1# - x) _` for `x < 1`, from `1 - x ≤ exp (- x)`. So
  `1 + h ≤ exp h ≤ 1 / (1 - h)`, which gives the derivative of `exp` at 0 in b.
- Model: the series `exp` (`Analysis/ExpOrder` has `1+≤exp` only for `0 ≤ x`). The `≤` is a
  negation, so the proof may split with cotransitivity:
  - for `x ≤ -1`, `1 + x ≤ 0 < exp x`;
  - for `-1 < x ≤ 0`, take `y = -x ∈ [0, 1)`. The partial sums give
    `exp y ≤ Σ yⁿ = 1 / (1 - y)`, so `exp x = 1 / exp y ≥ 1 - y = 1 + x`;
  - for `0 ≤ x`, use the existing lemma.
- `Setoids/Exp` and `Setoids/BishopExp` then give `IsNaturalExp` for any external
  `CauchyReals` with a lattice, Bishop's in particular.

*b. Derivatives* (`Abstract/Derivative`, split into `Derivative/{Base,Rules,Exp}` if large).
Bishop's uniform differentiability on compact intervals (Bishop–Bridges, Constructive
Analysis, ch. 2 §6; Bridges–Vîță §2.3). It is a definition over the abstract field, not a
new structure, so every model, Bishop's included, gets the results for free.
- Setting: an ordered Heyting field with a pseudo-ordered lattice (for `∣ x ∣ = x ⊔ - x`) that
  is Archimedean (M13d), so moduli can be natural numbers through `1/[1+_]` and need no
  proof-dependent functions. Functions are congruent maps `A → A`, differentiable on
  `[a, b]` with `a ≤ b`.
- `IsDerivative a b f f′`: a modulus `ω : ℕ → ℕ`, and for all `n` and all
  `x y ∈ [a, b]`, `∣ x - y ∣ ≤ 1/[1+ ω n ]` implies
  `∣ f y - f x - f′ x * (y - x) ∣ ≤ 1/[1+ n ] * ∣ y - x ∣`.
- Supporting notions: `IsUniformlyContinuous a b f` (modulus form), bounds on `[a, b]`, and
  "bounded away from 0" (`Σ[ c ] 0 < c × ∀ x ∈ [a, b] → c ≤ ∣ g x ∣`).
- Basic results:
  - derivatives are unique up to `≈` on `[a, b]` when `a < b`;
  - a derivative is uniformly continuous;
  - a differentiable function is uniformly continuous, hence bounded on `[a, b]`.
- Rules, each with an explicit modulus:
  - constants, identity, scalar multiples;
  - sum `(f + g)′ = f′ + g′`;
  - product `(f g)′ = f′ g + f g′`, using the bounds above;
  - quotient `(f / g)′ = (f′ g - f g′) / g²` for `g` bounded away from 0, with division as in
    M13b;
  - chain `(g ∘ f)′ = (g′ ∘ f) · f′`, when `f` maps `[a, b]` into `[c, d]` and `g` is
    differentiable on `[c, d]`.
- `Derivative/Exp` (needs a): `exp′ = exp` on every `[a, b]`. The bounds of a give
  `∣ exp h - 1 - h ∣ ≤ h² * K` for `∣ h ∣ ≤ 1/2`, then `exp-+` moves this to any point, with a
  bound for `exp` on `[a, b]`.
- `Bishop/Instances` needs no new instance. `Setoids/BishopExp` gains `exp′ = exp` by
  specialisation.

*Order of work:* a, then b (base, sum, product, chain, quotient, then exp).
*Done when* `make check` and `make layout` pass, the abstract modules check in seconds, and
Bishop's reals have a natural exponential with `exp′ = exp`.
*Status: **a done** (2026-12-12); **b done** (2026-12-12).* Requested 2026-12-12.
(b) New modules: `Field/Abs` (`∣ x ∣ = x ⊔ - x`; `∣ x ∣ ≤ c ⇔ - c ≤ x ≤ c`, `0 ≤ ∣ x ∣`, `∣ - x ∣ ≈ ∣ x ∣`, triangle inequality in bound form,
`∣ x * y ∣ ≤ a * b`, `∣ x * y ∣ ≈ ∣ x ∣ * ∣ y ∣`), `Field/Modulus` (`_⊗_` with `suc (m ⊗ n) = suc m * suc n`, `fromℕ (suc k) * 1/[1+ n ⊗ k ] ≈ 1/[1+ n ]`,
halving, antitone, `bound-ℕ`, `small-ℕ`), `Derivative/{Base,Small,Rules,Exp}`. `Base`: `_∈[_,_]` (a record), `IsDerivative l u f f′` with `ω : ℕ → ℕ` and `est`
exactly as above, `IsSmall l u r` (r x y is o(y - x)) and `IsLip l u K r` (locally K-Lipschitz); `derivative⇒lip` and `derivative-unique` (Archimedean, `l < u`).
`Small` is a calculus of `IsSmall`/`IsLip` (≈, 0, +, -, bounded multiples, Lipschitz × Lipschitz, division by a function bounded below, composition with a Lipschitz map);
`Rules` then needs only ring identities (const, id, +, -, constant multiple, product, quotient, chain); `Exp`: `exp-derivative : IsArchimedean → ∀ l u → IsDerivative l u exp exp`
(and `exp-derivative-bounded` with an explicit natural bound). Deviations: (1) bounds are natural numbers (`∣ f x ∣ ≤ fromℕ K`), moduli are explicit `ℕ → ℕ`; `Modulus.bound-ℕ` converts an
element bound in an Archimedean field; (2) congruence of f, f′ is not a field (only values on [l , u] matter); `derivative-resp-f`, `derivative-resp-f′` transport along ≈ on [l , u];
(3) the quotient is given by specification (`h * g ≈ f`, `h′ * (g * g) ≈ f′ * g - f * g′`, `1/[1+ K ] ≤ ∣ g ∣`) plus bounds on h, h′, g′, so no proofs of `g x # 0` enter the statement;
(4) the product rule takes four bounds (f, g, f′, g′), the chain rule bounds for f′ and g′; (5) the ring solver `Data.Real.Algebra.Solver.Ring` moved to `Abstract/Solver/Ring` (stdlib only) so the
abstract layer can use it; the old module re-exports it, so nothing else changed. Deferred: uniform continuity of f′ and boundedness of a differentiable function (Bishop's theorems; the local
Lipschitz estimate `derivative⇒lip` is what the rules need). Lesson: with `--allow-unsolved-metas` in the stub header, unsolved metas are silent; re-check each module under `--safe`.
Where-bound `r`, `k` in `∀ {k r}` binders need types (`A → A → A`), and `1/[1+_]`-indexed implicits (`shrink-ˡ`) are passed explicitly.
(a) `Abstract/Exp/Natural`: `IsNaturalExp F exp` (`isExp`, `1+≤exp : ∀ x → 1# + x ≤ exp x`, re-exporting `IsExp`),
`mkIsNaturalExp` (from `exp-cong`, `exp-+`, `1+≤exp`), and `Natural.Properties` with `1-x≤exp-x`,
`exp*[1-x]≤1 : ∀ x → exp x * (1# - x) ≤ 1#` (every x, no division) and `exp≤1/[1-x] x (p : x < 1#) (q : 1# - x # 0#)`.
Bundle `OrderedHeytingFieldWithNaturalExp` in `Exp/Bundles`, projecting to `OrderedHeytingFieldWithExp`. Deviations from the
sketch: (1) `0 < exp x` is derived without squares: cotransitivity on `-1 < 1` gives `-1 < x` (then `1 + x ≤ exp x`) or
`x < 1` (then `0 < exp (- x)` and `exp x * exp (- x) = 1`); (2) `exp-0`, `exp-mono-<`, `exp-reflects-<` are as sketched.
Model: new `Analysis/ExpLower` proves `1+≤exp-all : ∀ x → 1# + x ≤ ex ∘ x`. It does not use the geometric series or the
three-way case split: for `y ≥ 0`, `(1 − y) E (y, n) + t (y, n) ≤ 1` by induction (the step needs only `t (y, n+1) ≤ y t (y, n)`),
so `(1 − y) exp y ≤ 1` in the limit (`limit-≤`), hence `1 − y ≤ exp (− y)` using `exp y exp (− y) = 1` and `exp y > 0`. This
covers all `y ≥ 0` at once (for `y ≥ 1` it is trivially true). A refutation of `ex x < 1 + x` splits at 1 by cotransitivity: `ex x < 1`
gives `x < 0` and the bound above; `1 < 1 + x` gives `0 < x` and `ExpOrder.1+≤exp`. `Setoids/Exp` gains `isNaturalExp`
(one copy of `E`, as before) and `Setoids/BishopExp` gains `orderedHeytingFieldWithNaturalExp`. Timings (cold, one module):
`Natural` 1.5 s / 200 MB, `Exp/Bundles` 1 s, `ExpLower` 7.5 s / 1.0 GB, `Setoids/Exp` 9 s / 1.2 GB, `Setoids/BishopExp` 9.4 s / 1.3 GB.

**M15 – Roots, logarithms and real powers.** Square roots, `n`-th roots, a model of `IsLog`
and real powers, all at the abstract setoid level of M13/M14 and under the same constraints.
They come from one exact inverse-function theorem, so each model is free once it is
Cauchy-complete. No model of `IsLog` exists yet (M13c only states it).
*Scope:* M15 is entirely in `Data/Real/Abstract`, with no internal logic, forcing or
category objects. Bishop's reals get `√` through `Data.Real.Bishop.Instances`. Bishop's
`log` is a short application of the abstract theorem in `Setoids/BishopExp`, where its
`exp` already lives; it needs no new internal proofs. Internal versions for the
categorical real-number objects are not part of M15.

*a. Exact inverses of strictly increasing functions* (`Abstract/Inverse`).
Bishop–Bridges, Constructive Analysis, ch. 2 (2.4.8–2.4.9 and the inverse function theorem);
Bridges–Vîță §2.4. Setting: a `CauchyCompleteArchimedeanField` (M13d) with a pseudo-ordered
lattice.
- `IsStrictlyIncreasing a b f`: congruent, uniformly continuous on `[a, b]` (M14b's modulus
  form), with a modulus of strict increase:
  `ν : ℕ → ℕ` such that `1/[1+ n ] ≤ y - x` implies `1/[1+ ν n ] ≤ f y - f x`.
- Exact intermediate values: for `f a ≤ c ≤ f b`, a point `x ∈ [a, b]` with `f x ≈ c`. The
  proof is bisection with cotransitivity at each step (no decidable comparison). It yields
  a regular sequence, and completeness gives the limit.
- The inverse `f⁻¹ : A → A` on `[f a, f b]`, made total by clamping
  (`c ↦ (c ⊔ f a) ⊓ f b`). It is congruent, uniformly continuous, strictly increasing, and
  satisfies `f (f⁻¹ c) ≈ c` and `f⁻¹ (f x) ≈ x`.
- If M14b is done: the inverse rule `(f⁻¹)′ = 1 / (f′ ∘ f⁻¹)` where `f′` is bounded away
  from 0.

*b. Roots* (`Abstract/Root`).
- `IsSqrt F √_`: a **total** `√_ : A → A`, so it needs no proof argument, with these fields:
  - `√-cong`;
  - `√-nonneg : 0 ≤ √ x`;
  - `√-square : 0 ≤ x → √ x * √ x ≈ x`;
  - `√-clamp : √ x ≈ √ (x ⊔ 0)`.
- Derived:
  - uniqueness: `0 ≤ y`, `0 ≤ z` and `y² ≈ z²` give `y ≈ z`. If `y # z` then `y + z > 0`, so
    `y - z ≈ 0`, a contradiction; tightness finishes the proof.
  - `√ 0 ≈ 0`, `√ 1 ≈ 1`, `√ (x * y) ≈ √ x * √ y` and `√ (x * x) ≈ ∣ x ∣`;
  - `√` is monotone, reflects `<`, and maps `0 < x` to `0 < √ x`;
  - `∣ √ x - √ y ∣ ≤ √ ∣ x - y ∣`, which gives uniform continuity with an explicit modulus.
- `n`-th roots for `n ≥ 1`: `IsRoot n` has the same shape, with `_^ n` from the stdlib
  semiring. Odd roots extend to all of `A`; that is optional.
- Existence: a gives `√` from `x ↦ x²` on `[0, 1 ⊔ x]`, and roots likewise. So every
  `CauchyCompleteArchimedeanField` with a lattice has square roots, Bishop's included.

*c. Logarithm and real powers* (`Abstract/Exp/Log`, `Abstract/Exp/Power`; needs M14a).
- `log` as the inverse of a natural `exp`, built from a on intervals `[-n, n]`. Its
  strict-increase modulus comes from `exp y - exp x ≥ exp x * (y - x)`, which follows from
  `1 + h ≤ exp h`. This gives the existing `IsLog` structure (M13c) a model:
  `OrderedHeytingFieldWithLog` for Bishop's reals.
- Real powers: `x ^ʳ y = exp (y * log x)` for `0 < x`. It inherits `log`'s proof argument
  and is proof-irrelevant up to `≈`. Laws:
  - `x ^ʳ (y + z) ≈ x ^ʳ y * x ^ʳ z` and `(x * y) ^ʳ z ≈ x ^ʳ z * y ^ʳ z`;
  - `x ^ʳ fromℕ n ≈ x ^ n`;
  - `x ^ʳ (1/2) ≈ √ x`;
  - monotonicity in each argument.
- If M14b is done: `log′ = 1 / x` on `[a, b]` with `0 < a`, by the inverse rule, and
  `√′ = 1 / (2 √ x)` there.

*Order of work:* a, b, then c. The derivative parts of a and c wait for M14b.
*Done when* `make check` and `make layout` pass, the abstract modules check in seconds, and
Bishop's reals have `√`, a `log` satisfying `IsLog`, and real powers.
*Status: **a done** (2026-12-12); **b done** (2026-12-12); **c done** (2026-12-12); **M15 done**.* Requested 2026-12-12.
(c) New modules `Exp/Log` (+ `Exp/Log/Bundles`), `Exp/Power`, `Exp/Power/Sqrt`, and in `Setoids/BishopExp` `orderedHeytingFieldWithLog`, `log`, `_^ʳ⟨_⟩_`. `Log` (parameters `F`, `L`, `N : IsNaturalExp F exp`): `exp-gap : exp x * (y - x) ≤ exp y - exp x` and `exp-lip : exp y - exp x ≤ exp y * (y - x)` (from `1 + h ≤ exp h` and `exp-+`); `exp-strictly-increasing : IsArchimedean → ∀ l u → IsStrictlyIncreasing l u exp` (modulus `n ↦ m ⊗ n` with `1/[1+ m ] ≤ exp l`; uniform continuity by `lip⇒uc` with a natural bound of `exp u`); `exp-bounds : exp (- x⁻¹) ≤ x ≤ exp x` for `0 < x` (no Archimedean needed); `log-pt` (one `exact-ivt` on `[ - x⁻¹ , x ]`); `module Logs arch C` with `log`, `exp-log`, `log-cong`, `log-exp`, `isLog : IsLog F exp log` and `log-≤-x-1 : log x p ≤ x - 1`; `log-exists`. `Log/Bundles`: `logFromNaturalExp H L N arch C : OrderedHeytingFieldWithLog`. `Power` (over any `IsLog`, no completeness): `x ^ʳ⟨ p ⟩ y = exp (y * log x p)` with `pow-irrel`, `pow-cong`, `pow-pos`, `pow-0`, `pow-1`, `pow-+`, `pow-*` (with the positivity `r` of `x * y` given), `pow-pow` (positivity `pow-pos x p y` of the inner power), `pow-fromℕ` (`x ^ʳ⟨ p ⟩ fromℕ n ≈ x ^ n`, stdlib `_^_`), `log-mono-≤`, `0<log`, `0≤log`, `pow-mono-<ʸ`/`≤ʸ` (for `1 < x`/`1 ≤ x`) and `pow-mono-<ˣ`/`≤ˣ` (for `0 < y`/`0 ≤ y`). `Power/Sqrt`: `pow-sqrt : IsSqrt √_ → (h + h) ≈ 1# → x ^ʳ⟨ p ⟩ h ≈ √ x` and `pow-half` (for `h = (1 + 1)⁻¹`). Deviations: (1) as in b, each `log x p` is its own `exact-ivt` on an x-dependent interval (`[ - x⁻¹ , x ]`, chosen from `1 + h ≤ exp h` alone, no Archimedean bound), so `Inverse.f⁻¹` is again unused and `log-cong`, `log-exp` come from `exp-injective`; (2) `^ʳ` is written `x ^ʳ⟨ p ⟩ y` (the positivity proof is an argument, like `log`'s); operands are parenthesised since module-parameter operations have no fixity; (3) `x ^ʳ (1/2) ≈ √ x` is stated for any `h` with `h + h ≈ 1#` (no choice of the half; `pow-half` is the instance for `(1 + 1)⁻¹`), in its own module because it needs the lattice for `IsSqrt`; (4) `logFromNaturalExp` takes the `OrderedHeytingField` bundle, the lattice, the natural exp, `IsArchimedean` and `IsCauchyComplete` (a separate module, since `Log` is parametrised by `F`, `L`, `N`). Deferred (as scoped): `log′ = 1 / x` and `√′ = 1 / (2 √ x)` (inverse rule), `x ^ʳ y` derivative rules, powers with a negative or non-positive base.
(b) New modules `Root/{Structures,Power,Properties,Existence}` (index `Root`) and `Bishop/Instances/Root`. `Structures`: `IsSqrt F L √_` with `√-cong`, `√-nonneg`, `√-square`, `√-clamp` exactly as sketched, and `IsRoot F L n r` for the `(suc n)`-th root (`root-pow : 0 ≤ x → r x ^ suc n ≈ x`; `_^_` is stdlib's `Algebra.Properties.Semiring.Exp`). `Power`: `^-nonneg`, `^-pos`, `^-mono-≤`, `^-gap` (`0 ≤ x ≤ y → (y - x) * y ^ n ≤ y ^ suc n - x ^ suc n`), `^-mono-<`, `unique-root`, `1/[1+]-mul`, `pw` (`suc (pw k n) = suc n ^ k`), `pow-gap`, `lip-pow` and `pow-uc` (`t ↦ t ^ suc m` uniformly continuous on `[0, b]`, via `lip⇒uc` with the natural bound of `lipc`). `Properties`: `unique-sqrt`, `√-spec : √ x * √ x ≈ x ⊔ 0` (all x), `√-0`, `√-1`, `√-*` (only for `0 ≤ x`, `0 ≤ y`: for `x = y = -1` the two sides are 1 and 0), `√-sq : √ (x * x) ≈ ∣ x ∣`, `√-mono-≤` and `√-reflects-<` (no hypotheses), `√-mono-<` (`0 ≤ x`), `0<√`, `√-dist : ∣ √ x - √ y ∣ ≤ √ ∣ x - y ∣` (all x y, via squares and clamping), `√-uc : ∀ l u → IsUniformlyContinuous l u √_` with the global modulus `ω n = n ⊗ n` (chosen global: the Hölder estimate needs no interval); for roots `root-spec`, `root-mono-≤`, `root-reflects-<`, `0<root`, and the conversions `IsSqrt⇒IsRoot`, `IsRoot⇒IsSqrt` (`x ^ 2 ≈ x * x`). `Existence`: `pow-strictly-increasing : IsArchimedean → 0 ≤ b → ∀ m → IsStrictlyIncreasing 0 b (λ t → t ^ suc m)` (modulus `pw (suc m)`), `sq-strictly-increasing` (the `t * t` case, by `strictly-increasing-resp`), `root-pt` (the root of `x ⊔ 0` on `[0, 1 + (x ⊔ 0)]` by `exact-ivt`), and `module Roots arch C` with `root n`, `isRoot n`, `√_ = root 1`, `isSqrt`; `root-exists`, `sqrt-exists`. `Bishop/Instances/Root` gives `√_`, `isSqrt`, `root`, `isRoot`. Deviations: (1) uniqueness goes through `≤-antisym` (`y < z` gives `y * y < z * z`; for roots `y ^ n < z ^ n`) rather than through apartness; (2) the interval depends on `x`, so there is no single `f⁻¹`: each `√ x` is one `exact-ivt` on its own interval, and congruence and clamping follow from uniqueness (the sketch's glued family of inverses is not needed, so `Inverse.f⁻¹` is unused); (3) the roots are all derived from the general `t ^ suc m`, and `IsSqrt` comes from `IsRoot 1` (`sq-strictly-increasing` is a corollary); (4) in the record fields `√ x` is parenthesised, since a module parameter's fixity cannot be declared. Odd roots on all of `A` are not done (optional, skipped).
(a) New modules `Continuity`, `Inverse/Approx`, `Inverse` (all stdlib-only, ring solver only where it is shorter). `Continuity`: `IsUniformlyContinuous l u f` (`ω : ℕ → ℕ`, `est`, modulus form as in M14b) and `lip⇒uc` (from `IsLip` with constant `suc K`, `ω n = w + n ⊗ K`). `Inverse/Approx`: `approx-ivt arch UC : l ≤ u → f l ≤ c → c ≤ f u → ∀ n → Σ[ x ] x ∈[ l , u ] × ∣ f x - c ∣ ≤ 1/[1+ n ]` by bisection (needs only uniform continuity, no strict increase). `Inverse`: `IsStrictlyIncreasing l u f` (`cong`, `uc`, `ν`, `strict` exactly as sketched), then over `arch : IsArchimedean`: `strict-<`, `reflect-gap` (`1/[1+ n ] ≤ f x - f y → 1/[1+ ω (n ⊗ 1) ] ≤ x - y`), `separate`, `reflect-<`, `mono`, `injective`, `exact-ivt (C : IsCauchyComplete) : l ≤ u → f l ≤ c → c ≤ f u → Σ[ x ] x ∈[ l , u ] × f x ≈ c`; and `module Inverse arch C l≤u S` with `f⁻¹` (by clamping `(c ⊔ f l) ⊓ f u`), `f⁻¹-∈`, `f⁻¹-cong`, `f∘f⁻¹` (on `[f l, f u]`), `f⁻¹∘f` (on `[l, u]`) and `f⁻¹-strictly-increasing : IsStrictlyIncreasing (f l) (f u) f⁻¹` (modulus of continuity `ν n ⊗ 2`, modulus of increase `ω (n ⊗ 1)`; so it is uniformly continuous as well). Deviations: (1) the modules take `F`, `L` as parameters and `IsArchimedean`, `IsCauchyComplete` as arguments (as `Derivative/Exp` takes its exp), not the `CauchyCompleteArchimedeanField` bundle; a bundle user passes its fields. (2) The bisection does not shrink the error: it keeps `f p < c + ε`, `c - ε < f q` for a fixed `ε = 1/[1+ n ⊗ 1 ]` (cotransitivity of `c < c + ε` at `f m`), so exactness comes only from the modulus of strict increase (the approximate points at precision `N k ≥ ν j ⊗ 2` for `j ≤ k` form a regular sequence). (3) No ordering of `f` beyond `ν` is assumed; monotonicity and injectivity on `[l, u]` are derived. Deferred: the inverse derivative rule `(f⁻¹)′ = 1 / (f′ ∘ f⁻¹)` (needs `f′` bounded away from 0; not started), and `derivative⇒uc` (a differentiable function is uniformly continuous; only the Lipschitz route `lip⇒uc` is there).

**Internal parity (deferred).** M13–M15 add results for the abstract setoid-level reals
(`Data/Real/Abstract`). The categorical real-number objects (`Categories.Object.Reals`)
should eventually have the same results, proved internally (Kripke–Joyal, morphisms
`Γ ⇒ F`) for any ambient category that supports them. In `Setoids` the `External` bridge
already carries abstract structure to the internal objects; this list is about the
general case. Not scheduled; recorded 2026-12-12.

Already internal, so nothing to do:
- the pseudo-order split (M13f);
- the constructive lattice: `max`/`min` with the `<`-split, and `∣_∣` with its laws
  (`OrderedField/Lattice`);
- invertibility on apart elements, and the Archimedean and completeness predicates
  (`Specification`);
- the series `exp`: the `IsExp` laws, including reflection of `<` (`Analysis/ExpOrder`),
  and `1 + x ≤ exp x` for every `x` (`Analysis/ExpLower`);
- continuity, the approximate IVT and EVT, and exact sup (M9).

Still to be done internally:
1. **Field laws stated over morphisms.** Division by an apart element as a lemma family
   (`div`, `⁻¹-cong`, the mono and reflection lemmas of `Abstract/Field/Properties`), and
   `exp x · (1 − x) ≤ 1` for every `x`. `ExpLower` proves it only as `geo-exp` for `y ≥ 0`.
   Small.
2. **An abstract `IsExp`/`IsNaturalExp` interface for the internal field.** At present
   only the series `exp` is internal. Uniqueness of the natural exp would follow
   (`exp′ = exp` with `exp 0 = 1`).
3. **Derivatives (M14b):** `IsDerivative` with an internal modulus (`ω : Γ × N ⇒ N`, or in
   `Continuity`'s `ω(K, ε)` form), the `IsSmall`/`IsLip` calculus, the sum, product,
   quotient and chain rules, and `exp′ = exp`. M10 already lists derivatives and Taylor's
   theorem with remainder as a later milestone; this is its first step.
4. **Exact inverses (M15a):** an exact intermediate-value theorem for strictly increasing
   functions, and continuous inverses. Bisection needs a sequence chosen by
   cotransitivity at each stage; internally that is countable or dependent choice
   (`Properties/CountableChoice`), or completeness applied to a sequence defined by
   recursion on N.
5. **Roots (M15b):** `√` and `n`-th roots as morphisms `F ⇒ F`, total by clamping.
6. **Logarithm and real powers (M15c):** `log` on positives as a partial morphism (a
   morphism from the subobject `0 < x`), and `x ^ʳ y`. The internal `log (1 + x)` series
   (`Analysis/Elementary`, `|x| < 1`) should agree with it.

7. **Trigonometry (M17):** `sin` and `cos` as internal series (they already exist in
   `Analysis/Elementary`), the `IsTrig` laws, `π`, and the inverse functions.

Order: 1 and 2 first, since they are cheap; then 3; then 4, which 5–7 need.

**M16 – Derivative follow-ups.** The items M14b and M15 deferred, all in
`Data/Real/Abstract` under the M13 constraints. Requested 2026-12-12, for an unattended
run.
- *Bishop's theorems* (`Derivative/Base` or a new `Derivative/Theorems`, Bishop–Bridges
  ch. 2 §6):
  - `derivative⇒uc′`: a derivative is uniformly continuous on `[a, b]`. Add the two
    estimates at `x` and `y`; for `∣ y - x ∣` too small, compare both with a third point
    at distance about `1/[1+ ω n ]`, which needs `a < b`.
  - `derivative⇒bounded`: `f′` is bounded on `[a, b]`. It is uniformly continuous, so
    use a finite grid of `[a, b]`; Archimedean.
  - `derivative⇒uc`: `f` is Lipschitz, so uniformly continuous (`derivative⇒lip` and
    `lip⇒uc`).
  - Then remove the explicit bound hypotheses from the product, quotient and chain rules,
    as derived corollaries. Keep the old statements: they are cheaper to use when bounds
    are at hand.
- *Inverse rule* (`Derivative/Inverse`): for `f` with `f′ ≥ c > 0` on `[a, b]`, `f⁻¹`
  (M15a) is differentiable on `[f a, f b]` with `(f⁻¹)′ = 1 / (f′ ∘ f⁻¹)`, stated by
  specification as the quotient rule is (a `g` with `g y * f′ (f⁻¹ y) ≈ 1#`).
- *Elementary derivatives* (`Derivative/Elementary`), on `[a, b]` with `0 < a` where
  needed:
  - `log′ = 1 / x`. `log` is not `Inverse.f⁻¹` (M15c builds it pointwise), so prove it
    directly: `log y - log x = log (y / x)` and the bounds of `log` from `1 + h ≤ exp h`,
    or the inverse rule after showing `log` agrees with `f⁻¹` on the interval.
  - `√′ = 1 / (2 √ x)`, `root n′`, and `x ^ʳ y` in each argument:
    `∂ₓ = y · x ^ʳ (y - 1)` and `∂ᵧ = log x · x ^ʳ y`.
- *Done when* `make check` and `make layout` pass, and no explicit bound hypothesis remains
  necessary in the rules.
- *Status: done (2026-12-12, unattended run).* Modules: `Continuity/Bounded`,
  `Derivative/{Theorems,BoundFree,Inverse,Increasing}`, `Derivative/Elementary/{Log,Root,Power}`
  (index `Derivative/Elementary`). Each checks in under 10 s. Deviations:
  - `uc⇒bounded` lives in `Continuity/Bounded` and is `opaque` (a `with` on the transparent
    body blew up to >100 s / 2 GB); `derivative⇒uc` uses projections, not `with`.
  - Bound-free quotient rule keeps the lower bound `1/[1+ K ] ≤ ∣ g ∣` (it is what makes the
    quotient defined); bounds of h, h′, g′ are derived.
  - `inverse-derivative` is stated for any right inverse g of f (not only `Inverse.f⁻¹`) and
    takes strict increase as a hypothesis; `Derivative/Increasing` derives strict increase from
    `1/[1+ K ] ≤ f′` and gives `f⁻¹-derivative′` without it.
  - log: not via `f⁻¹`; the inverse rule is applied to `exp` on `[ - a⁻¹ , b ]` directly. Stated
    for any total `lg` agreeing with `log` on `[ a , b ]`, plus the clamped `log⁺`.
  - Roots: `root-derivative` needs `a < b`; `√′` does not. All by specification
    (`g′ x * (…) ≈ 1#`). `x ^ʳ y`: `∂ᵧ` on `l < u`, `∂ₓ` on `0 < a < b` via `log⁺`, with `P`, `P′`
    total functions agreeing with the power.
  - Deferred: nothing weakened. `Everything` stays at about 1.99 GB, so no split of the check.


**M17 – Trigonometry.** `sin`, `cos`, `π`, `tan`, `arctan`, `arcsin` and `arccos` for the
abstract reals, in `Data/Real/Abstract` under the M13 constraints. Every Cauchy-complete
Archimedean field with a lattice gets them from abstract power series, with no categorical
work. Bishop's reals get them in `Data/Real/Bishop/Instances/Trig`. Requested 2026-12-12,
for an unattended run after M16.

*a. Abstract series* (`Abstract/Series`).
- Partial sums.
- Convergence of series dominated by a regular bound: comparison with `C · rⁿ` for
  `0 ≤ r < 1`, and with `Kⁿ / n!`.
- Limits through `IsCauchyComplete`, with sums, scalar multiples and the Cauchy product
  of absolutely convergent series where the addition formulas need it.
- Optional: an abstract series `exp` that is an `IsNaturalExp`, giving every
  Cauchy-complete Archimedean field its `exp`, and therefore `log` (M15c), with no
  categorical model. Do this only if it falls out cheaply from the machinery for
  `sin` and `cos`.

*b. The structure* (`Abstract/Trig/Structures`, `Trig/Properties`).
- `IsTrig F L sin cos` with these fields:
  - congruence of `sin` and `cos`;
  - the addition formulas `sin (x + y) ≈ sin x cos y + cos x sin y` and
    `cos (x + y) ≈ cos x cos y - sin x sin y`;
  - `sin x * sin x + cos x * cos x ≈ 1#`;
  - small-angle bounds that pin the functions down, the analogue of `1 + x ≤ exp x`:
    for `∣ h ∣ ≤ 1`, `∣ sin h - h ∣ ≤ ∣ h ∣ ^ 3` (or `≤ h * h`) and
    `∣ cos h - 1 ∣ ≤ h * h`. Choose the weakest bounds that still give the derivatives.
- A smart constructor from a minimal set of fields, as `mkIsNaturalExp` does for `exp`.
- Derived:
  - `sin 0 ≈ 0`, `cos 0 ≈ 1`, parity, the double-angle formulas;
  - `∣ sin x ∣ ≤ 1` and `∣ cos x ∣ ≤ 1`;
  - `∣ sin x - sin y ∣ ≤ ∣ x - y ∣`, hence uniform continuity;
  - the bounds `x - x³/6 ≤ sin x ≤ x` and `1 - x²/2 ≤ cos x` for `0 ≤ x`, where the
    model gives them.

*c. Derivatives* (`Derivative/Trig`): `sin′ = cos` and `cos′ = -sin` on every `[a, b]`,
in the style of `Derivative/Exp`.

*d. π* (`Abstract/Trig/Pi`).
- `cos 0 ≈ 1` and `cos 2 < 0`, from the series bounds (`cos 2 ≤ -1/3`).
- `sin > 0` on `(0, 2]`, so `cos` is strictly decreasing on `[0, 2]`.
- `π/2` is the exact zero of `cos` there, by M15a's exact IVT applied to `-cos`.
- Then:
  - `sin (π/2) ≈ 1` and `cos (π/2) ≈ 0`;
  - `sin (x + π/2) ≈ cos x`;
  - periodicity `sin (x + 2π) ≈ sin x`;
  - `sin (π - x) ≈ sin x`;
  - `0 < cos` on `(-π/2, π/2)`.
- Bounds on `π`, such as `3 < π < 4`, if cheap.

*e. tan and arctan* (`Abstract/Trig/Tan`).
- `tan x p = sin x / cos x` for `p : 0 < cos x`, proof-carrying like `log`. Laws:
  - independence from the proof `p`;
  - `tan′ = 1 + tan²` on `[a, b] ⊂ (-π/2, π/2)`;
  - `tan` is strictly increasing there.
- `arctan : A → A`, total: for each `x`, one exact IVT on `[-c, c] ⊂ (-π/2, π/2)` with
  `tan (-c) ≤ x ≤ tan c`, as M15c does for `log`. Laws:
  - `tan (arctan x) ≈ x` and `arctan (tan x) ≈ x`;
  - monotone and uniformly continuous;
  - `arctan′ = 1 / (1 + x²)` on every `[a, b]`.

*f. arcsin and arccos* (`Abstract/Trig/Arc`).
- `sin` is strictly increasing on `[-π/2, π/2]`. The modulus comes from
  `sin y - sin x = 2 cos ((x + y)/2) sin ((y - x)/2)`, where `(x + y)/2` stays at least
  `(y - x)/2` away from the ends.
- `arcsin = f⁻¹` from M15a on `[-1, 1]`, total by clamping. It is uniformly continuous on
  `[-1, 1]`.
- `arccos x ≈ π/2 - arcsin x`.
- Derivatives `arcsin′ = 1 / √ (1 - x²)` and `arccos′ = -1 / √ (1 - x²)` only on
  `[-1 + δ, 1 - δ]`: they are not uniformly differentiable at `±1`.

*g. Bishop* (`Data/Real/Bishop/Instances/Trig`): `sin`, `cos`, `isTrig`, `π`, `arctan`,
`arcsin` and `arccos` for Bishop's reals, from a–f.

*Order of work:* a, b, c, d, e, f, g. Each lettered stage is committed and pushed once
`make check` and `make layout` pass.
*Done when* Bishop's reals have all seven functions with their laws and derivatives.
*Status: **a done** (2026-12-13, unattended run); **b done** (2026-12-13, unattended run); **c done** (2026-12-13, unattended run); **d done** (2026-12-13, unattended run); **e done** (2026-12-13, unattended run); **f done** (2026-12-13, unattended run); **g done** (2026-12-13, unattended run); **M17 done**.*
(g) Modules `Trig/Series/Elementary` (abstract, 5.3 s, 0.72 GB) and `Bishop/Instances/Trig` (7.3 s, 1.05 GB cold, mostly loading Bishop); `Everything` 16.7 s, **2.244 GB (2.09 GiB) max RSS, over 2 GiB: the aggregate check needs the split of the unattended-run rules** (left to the main session). `Elementary` (`module Elementary arch C`, and `Elementary.ArcModels R` for any `IsSqrt`) applies `Trigs`, `Bounds`, `Pis`, `Tans`, `Arctans`, `ArctanDerivatives`, `Arcs`, `ArcDerivatives` once and re-exports the headline names; `Bishop/Instances/Trig` applies it to Bishop's `isArchimedean`, `isCauchyComplete`, `isSqrt` and re-exports (also from `Bishop/Instances`): `sin cos isTrig`, `π/2 π` with their laws (`cos-π/2 sin-π/2 1<π/2 π/2<2 2<π π<4`, shifts, periodicity, `cos-pos cos-ge`), `sin-derivative cos-derivative`, `tan tan⁺ tanW` with laws and derivative, `arctan` with laws, `arctan-uc arctan-derivative`, `arcsin arccos` with laws, `arcsin-uc arccos-uc`, `cos-arcsin arcsin-derivative arccos-derivative` (`√_`, `isSqrt` stay in `Instances/Root`). Nothing is re-proved. Deviation: applying `Tans` etc. directly at Bishop's ℝ with `Bounds.cos-2<0` (or even `cos2` at a restated type) did not finish in 100 s (comparing `cos (1# + 1#) < 0#` against `cos two < 0#` over ℝ unfolds the series), while the same applications inside an abstract module cost nothing: instantiate abstractly in `Elementary`, then apply that once at ℝ. Lesson: never pass a model-specific numerical fact across a concrete instantiation; do all applications abstractly first. Deferred: none.
(split) After g, `Everything` peaked at 2.24 GB, over the 2 GiB limit. The planned two-way split was not enough: the categorical rest alone needed 2.20 GB, because `Reals.Instance.Setoids` imports the Bishop side. So `make check` and `make progress` now start from three aggregates, each checked in one process under 2 GB: `Everything.Abstract` (`Data.Real.*`, 1.07 GB), `Everything.Categorical` (`Categories.*`, 1.50 GB) and `Everything.Setoids` (`Reals.*`, 1.76 GB). `src/Everything.agda` imports all three and is now used only for `make html RAMLIMIT=0`, as CI already runs it. Besides the index modules, the change touches the Makefile (the `progress` target and comments) and `scripts/check-each.py`, whose roots are the three aggregates. The `.github` workflow is unchanged. The modules reachable from the three roots are exactly those reachable from `Everything.agda`, minus `Everything.agda` itself; all 244 `.agda` files under `src` are covered.
(f) Modules `Trig/Arc/Base` (3.7 s, 0.57 GB), `Trig/Arc` (3.7 s, 0.53 GB), `Trig/Arc/Derivative` (3.8 s, 0.59 GB; warm, single module); `Everything` 15.2 s, 2.123 GB (1.98 GiB) max RSS, under 2 GiB so no split of the aggregate check (about 0.05 GB growth; almost no headroom is left, stage g must watch it). Over `T : IsTrig`, `IsArchimedean`, `IsCauchyComplete`, `cos2` as `Pis` (modules `Sins`, `Arcs`, `ArcDerivatives`, the last also taking any `IsSqrt F L √_`).
- `Arc/Base` (`Sins`): `sin-mono-0 : 0 ≤ e ≤ d ≤ π/2 → sin e ≤ sin d` (`cos-ge` at `π/2 - e`, `π/2 - d`), `ν-sin n = ((n ⊗ 1) ⊗ (n ⊗ 1)) ⊗ 1`, `sin-gap : 1/[1+ n ] ≤ y - x → 1/[1+ ν-sin n ] ≤ sin y - sin x` on `[ - π/2 , π/2 ]` (`sin y - sin x = 2 cos m sin d`, `cos m ≥ cos (π/2 - d) = sin d` by `cos-ge`, `sin d ≥ sin ε ≥ ε/2` with `ε = 1/[1+ n ⊗ 1 ] ≤ d`), `sin-strictly-increasing : IsStrictlyIncreasing (- π/2) π/2 sin` (uniform continuity `sin-uc`).
- `Arc` (`Arcs`): `arcsin` is `Inverse.f⁻¹` for `sin` on `[ - π/2 , π/2 ]`; `sin-neg-π/2`, `arcsin-∈`, `sin-arcsin` (on `[ - 1 , 1 ]`), `arcsin-sin` (on `[ - π/2 , π/2 ]`), `arcsin-cong`, `arcsin-S : IsStrictlyIncreasing (- 1#) 1# arcsin`, `arcsin-mono-≤`, `arcsin-mono-<`, `arcsin-reflects-<`, `arcsin-uc`, `arcsin-0`, `arcsin-neg`, `arcsin-1`, `arcsin--1`; `arccos x = π/2 - arcsin x` with `arccos-∈ : ∈[ 0 , π ]`, `cos-arccos`, `arccos-cos` (on `[ 0 , π ]`), `arccos-cong`, `arccos-anti-≤`, `arccos-uc`, `arccos-1`, `arccos--1`, `arccos-0`.
- `Arc/Derivative` (`ArcDerivatives`): `cos-nonneg` on `[ - π/2 , π/2 ]`, `cos-arcsin : cos (arcsin x) ≈ √ (1# - x * x)` on `[ - 1 , 1 ]` (`unique-sqrt`), `arcsin-derivative : ∀ a b g′ → - 1# < a → b < 1# → (g′ x * √ (1# - x * x) ≈ 1# on [ a , b ]) → IsDerivative a b arcsin g′`, `arccos-derivative` likewise with `≈ - 1#` (`derivative-+`, `-const`, `-neg` from arcsin′). The margin is stated as `- 1 < a`, `b < 1` (more general than a fixed δ): `e = 1/[1+ k ] ≤ 1 - (b ⊔ - a)`, `c = π/2 - e`, `sin c = cos e ≥ 1 - e ≥ b ⊔ - a`, so arcsin maps `[ a , b ]` into `[ - c , c ]` and the inverse rule applies to `sin` there (`cos ≥ cos c > 0`).
Deviations and deferred: none; every law of the task is proved. `arcsin-neg` is on `[ - 1 , 1 ]` only (not total). Lessons: `{- x}` starts a comment (write `{(- x)}`); a prefix operator parameter like `√_` needs parentheses in `a ≈ (√ x)` and `g′ x * (√ x)`.
(e) Modules `Trig/Tan/Base` (3.4 s), `Tan/Derivative` (8.6 s, 0.82 GB cold), `Tan/Arctan` (9.5 s, 0.86 GB), `Tan/Arctan/Derivative` (11.3 s, 0.83 GB); `Everything` 15.2 s, 2.070 GB (1.93 GiB) max RSS, so no split of the aggregate check (it grew by about 0.055 GB; little headroom is left for stage f). All over `T : IsTrig`, `IsArchimedean`, `IsCauchyComplete`, `cos2 : cos two < 0#`, as `Pis`; the modules are `Tans`, `Arctans`, `ArctanDerivatives` (each `arch C cos2`, each opening the previous).
- `Tan/Base` (over `T` only): `tan x p = div (sin x) (cos x) (0<⇒#0 p)` for `p : 0# < cos x`, `tan-cong` (proof irrelevance is `tan-cong refl`), `tan-spec : tan x p * cos x ≈ sin x`, `tan-0`, `tan-neg`; and the total `tan⁺ m 0<m x = sin x / (cos x ⊔ m)` (the division proof does not depend on `x`, so `tan⁺ m 0<m : A → A` is congruent for all `x ≈ y`): `tan⁺-cong`, `tan⁺-spec : m ≤ cos x → tan⁺ m 0<m x ≈ tan x p`, `tan⁺-neg`.
- `Tan/Derivative` (`Tans`): `cos-pos-nonneg`, `cos-window : x ∈[ - c , c ] → cos c ≤ cos x` and `pos-window` (from `cos-ge`, `cos-pos`); `tan-derivative : 0 < c → c < π/2 → ∀ tn tn′ → (tn x ≈ tan x p on [ - c , c ]) → (tn′ x ≈ 1# + tn x * tn x there) → IsDerivative (- c) c tn tn′` (`derivative-/′` with `K` from `small-ℕ` of `cos c`, `sin′ = cos`, `cos′ = - sin`; `h′ (cos x)² = cos² + sin²` by the solver); `tan-strictly-increasing` (`derivative⇒strictly-increasing` with `K = 0`: `tn′ ≥ 1`); the canonical total `tanW 0≤c c<π/2 = tan⁺ (cos c) _` with `tanW-spec`, `tanW-derivative`, `tanW-strictly-increasing`.
- `Tan/Arctan` (`Arctans`): `tan-mono-<`, `tan-reflects-<`, `tan-mono-≤`, `tan-injective` for `∣ y ∣ < π/2` (the window `w = ∣ y₁ ∣ ⊔ ∣ y₂ ∣ ⊔ 1`, `w < π/2` by `⊔-lub-<`, and `Inverse.strict-</reflect-</injective` for `tanW` on `[ - w , w ]`). Cut-off: `d K = 1/[1+ 1 ⊗ K ]`, `cut K = π/2 - d K`, `0 < cut K < π/2`, and `∣ x ∣ ≤ fromℕ K → ∣ x ∣ ≤ tan (cut K)` (`cos (cut K) = sin (d K) ≤ d K`, `sin (cut K) = cos (d K) ≥ 1/2`, `1/[1+]-⊗ 1 K : fromℕ (suc K) * d K ≈ 1/2`, then cancel `cos (cut K) > 0`). `arctan x` is `proj₁` of one `exact-ivt` for `tanW` on `[ - cut K , cut K ]`, `K = bound-ℕ ∣ x ∣`. Laws: `∣ arctan x ∣ < π/2` (`∣arctan∣<π/2`), `tan-arctan : tan (arctan x) p ≈ x`, `arctan-tan : ∣ x ∣ < π/2 → arctan (tan x p) ≈ x`, `arctan-cong`, `arctan-0`, `arctan-neg`, `arctan-mono-≤`, `arctan-mono-<`, `arctan-reflects-<`, and for the derivative `arctan-in-window : ∣ x ∣ ≤ fromℕ K′ → arctan x ∈[ - cut K′ , cut K′ ]`, `fT-arctan`. Congruence comes from injectivity of `tan`, so the choice of `K` is irrelevant.
- `Tan/Arctan/Derivative` (`ArctanDerivatives`): `cover a b : Σ N, ∀ x ∈ [ a , b ] → ∣ x ∣ ≤ fromℕ N` (`N` bounds `∣ a ∣ + ∣ b ∣`), `arctan-uc : IsUniformlyContinuous a b arctan` (`inverse-uc`) and `arctan-derivative : (∀ x ∈ [ a , b ] → g′ x * (1# + x * x) ≈ 1#) → IsDerivative a b arctan g′` (`inverse-derivative`, `f′ = 1 + tanW² ≥ 1/[1+ 0 ]`), on every `[ a , b ]`.
Deviations and deferred: (1) `tan′` and the strict increase are on `[ - c , c ]` with `0 < c < π/2`, not a general `[ a , b ]`; stated by specification (any total `tn` agreeing with `tan` there), with `tanW` the canonical one. (2) Uniform continuity of `arctan` is `inverse-uc` on every `[ a , b ]` (the modulus of `tanW`), not a global 1-Lipschitz bound (the derivative calculus is on compact intervals). **Not deferred**: every law of the task is proved. Lessons: an implicit natural number under `fromℕ` (`∣ x ∣ ≤ fromℕ ?K`) is a blocked constraint; with `--allow-unsolved-metas` it is silently left unsolved and the module then takes minutes and over 2 GB, so pass such `{K}` explicitly (and always recheck under `--safe`, which reports it at once); a hole-free load with `--allow-unsolved-metas` does not prove there are no unsolved metas.
(d) Modules `Trig/Series/Bounds` (3.5 s, 0.70 GB cold), `Trig/Pi/Interval` (3.6 s, 0.71 GB), `Trig/Pi` (3.7 s, 0.81 GB), `Trig/Series/Pi` (3.8 s, 0.6 GB); `Everything` 14.8 s, 2.014 GB (1.88 GiB) max RSS, so no split of the aggregate check. Split of the work: the abstract layer takes only `T : IsTrig`, `IsArchimedean`, `IsCauchyComplete` and the one numerical hypothesis `cos2 : cos (1# + 1#) < 0#`; everything else is abstract.
- `Series/Terms`: `small-tail` is now a corollary of the new `exp-tail` (for `∣ h ∣ ≤ 1#`, any `n ≥ 2`: `∣ l - Σ[< n ] f ∣ ≤ fromℕ 2 * ∣ expTerm ∣ h ∣ n ∣`, the same ratio test).
- `Series/Bounds` (`module Bounds arch C`): `cos1≤B : cos 1# ≤ B` for `B = (1 - 2u) + 2 * ((2u)(2u)u)`, `u = 1/[1+ 3 ]` (that is `cos 1 ≤ 5/8`; from `exp-tail` at index 4, where `Σ[< 4 ] ct 1 = 1 - 1/2`), then `cos-2<0 : cos (1# + 1#) < 0#` from `cos 2 = 2 (cos 1)² - 1`, `0 ≤ cos 1` (`cos-lower`) and the identity `2B² - 1 = -14u³ + (4u - 1) R(u)` (R found with sympy, checked by the ring solver; `4u ≈ 1` is the only numerical relation). Numerals in solver identities are written `cc n` (the solver's `c1 n`, left-nested sums), not `fromℕ n`, which is right-nested and not convertible to it; `fromℕ-cc` bridges.
- `Pi/Interval` (`module Facts arch cos2`): `0<cos1` (`cos 1 ≥ 1/2`), `q≤sin1` (`1/2 ≤ sin 1` from `cos 2 = 1 - 2 sin² 1 < 0`), `sin-low : x ∈ [1, 2] → 1/[1+ 3 ] ≤ sin x` (`sin (t + 1) = sin t cos 1 + cos t sin 1`, `t = x - 1`, `sin t ≥ t - t² ≥ 0`, `cos t ≥ 1/2`), `sin-nonneg : 0 ≤ x ≤ 2 → 0 ≤ sin x` (`sin x = 2 sin (x/2) cos (x/2)`), `-cos-increasing : IsStrictlyIncreasing 1# two (λ x → - cos x)` by `derivative⇒strictly-increasing` (with `derivative-neg (cos-derivative …)`, `K = 3`, so no series is needed there and `x - x³/6 ≤ sin x` is not used).
- `Pi` (`module Pis arch C cos2`): `π/2 = proj₁` of one `exact-ivt` on `[1, 2]` for `- cos` (`- cos 1 ≤ 0 ≤ - cos 2`), `π/2∈`, `cos-π/2`, `π/2-unique : w ∈ [1, 2] → cos w ≈ 0 → w ≈ π/2` (so π does not depend on the proofs), `sin-π/2 ≈ 1`, `1<π/2`, `π/2<2`, `π = π/2 + π/2`, `2<π`, `π<4`; `sin-+π/2`, `cos-+π/2`, `sin-π/2-`, `cos-π/2-` (`sin (π/2 - x) ≈ cos x`, `cos (π/2 - x) ≈ sin x`), `sin-π`, `cos-π`, `sin-π-`, `cos-π-` (`sin (π - x) ≈ sin x`), `sin-+π`, `cos-+π`, `sin-periodic`, `cos-periodic` (`sin ((x + π) + π) ≈ sin x`).
- **Positivity, the form for stages e and f.** `cos-pos : ∣ x ∣ < π/2 → 0 < cos x` (pointwise, no modulus: cotransitivity of `1 < 5/4` at `∣ x ∣`; for `∣ x ∣ < 5/4` `cos-lower` gives `cos x > 0`, for `1 < ∣ x ∣` the strict increase of `- cos` on `[1, 2]` via `⊔-<-split`) and `cos-ge : c ≤ π/2 → ∣ x ∣ ≤ c → cos c ≤ cos x` (`cos c - cos x = 2 sin m sin d` with `m = (c + x)/2`, `d = (c - x)/2 ∈ [0, c]`; this is the monotonicity of `cos` on `[0, π/2]` and also the uniform bound). Stage e (tan on `[-c, c]`, `c < π/2`): `cos x ≥ cos c > 0` for `∣ x ∣ ≤ c` by `cos-ge` and `cos-pos` at `c` (take `c` with `∣ c ∣ < π/2`); stage f (sin strictly increasing on `[-π/2, π/2]`): in `sin y - sin x = 2 cos m sin d` use `cos m ≥ cos (π/2 - d) = sin d` by `cos-ge` and `cos-π/2-`.
Deviations and deferred: (1) `π/2` is the zero in `[1, 2]`, not the least zero; the interval needs only `cos 1 ≥ 1/2` (abstract) and `cos 2 < 0` (series), and `1 < π/2 < 2`, so `2 < π < 4` (not `3 < π`). (2) The model fact is `cos 2 < 0` (true value `-0.416`; proved `≤ -7/32`) through the ratio tail of `cos 1`, not `cos 2 ≤ -1/3` (that needs six terms of the series of 2). (3) **Deferred**: `x - x³/6 ≤ sin x` for `0 ≤ x` (needs an alternating-series estimate; stage d does not use it, `sin t ≥ t - t²` from the small-angle bound suffices). (4) No `cos-abs : cos ∣ x ∣ ≈ cos x` (not needed: `cos-pos` and `cos-ge` handle both signs directly). Lessons: the solver's numerals `con (+ n)` are `c1 n = ((1# + 1#) + 1#) …`, not `fromℕ n`; to use a relation like `4u ≈ 1` prove `poly(u) ≈ target + (4u - 1) * R(u)` with R from polynomial division and finish with `(4u - 1) ≈ 0`; a `where` block is sequential (declare a lemma before its uses); `x ≤ y` is `¬ y < x`, so `≤-antisym` takes two such negations.
(c) `Derivative/Trig` (module over `T : IsTrig F L sin cos`): `sin-derivative`, `cos-derivative : IsArchimedean → ∀ l u → IsDerivative l u sin cos` / `… cos (λ x → - sin x)`. Both remainders are `sin x (cos h - 1) + cos x (sin h - h)` (resp. `cos x (cos h - 1) - sin x (sin h - h)`); `small-sq` turns `∣ g h ∣ ≤ h * h` into `IsSmall` with `ω n = n`, then `small-+`, `small-*` (K = 1, via `∣sin∣≤1`, `∣cos∣≤1`) and `small-neg`. Deviations: the `IsArchimedean` argument is in the signature as planned but unused; the series-model corollary is not added. About 4 s, 0.63 GB.
(a) Modules `Series/{Base,Convergence,Ratio,Standard,Product}` (index `Series`), each 4–5 s and under 0.75 GB cold. Everything over
`F : IsOrderedHeytingField`, `L : IsPseudoOrderedLattice`; `IsArchimedean`/`IsCauchyComplete` are explicit arguments, as in `limit-unique`.
- `Base`: `Σ[< n ] f` (`Σ[< suc n ] f = Σ[< n ] f + f n`), `abs f i = ∣ f i ∣`; `Σ-cong`, `Σ-cong<`, `Σ-+`, `Σ--`, `Σ-neg`, `Σ-*ˡ/ʳ`, `Σ-mono<`, `Σ-nonneg`,
  `Σ-split` (at an index), `Σ-telescope`, and the triangle inequality `Σ-∣∣≤`, `Σ-tail-∣∣≤ : m ≤ p → ∣ Σ[< p ] f - Σ[< m ] f ∣ ≤ Σ[< p ] ∣ f ∣ - Σ[< m ] ∣ f ∣`.
- `Convergence`: `Converges f l` (for every `k` an index `K` with `∣ Σ[< n ] f - l ∣ ≤ 1/[1+ k ]` for `n ≥ K`), `Converges-unique`, `Converges-resp-≈`, `-zero`, `-+`, `-neg`, `-*ˡ`,
  `limit-≤`, `limit-nonneg`, `arch-≤` (`x ≤ c + 1/[1+ k ]` for all `k` gives `x ≤ c`). The record `IsAbsSummable f` is explicit data: an index `M`, a tail bound `T` and a modulus `N`
  with `Σ[< p ] ∣ f ∣ - Σ[< m ] ∣ f ∣ ≤ T m` for `M ≤ m ≤ p`, `T` antitone from `M` on, `M ≤ N k` and `T (N k) ≤ 1/[1+ k ]`. From it: `sum-exists S C : Σ[ l ] Converges f l`
  (regular sequence `k ↦ Σ[< N k ] f` and `IsCauchyComplete`), the tail estimate `Converges-tail : ∣ l - Σ[< n ] f ∣ ≤ T n` for `n ≥ M` (this is the numerical bound M17b/d need), `Converges-bound : ∣ l ∣ ≤ Σ[< M ] ∣ f ∣ + T M`, `partial-bound`.
- `Ratio`: `ratio-summable arch M e r (gap : r + 1/[1+ e ] ≤ 1#) (hr : ∀ i ≥ M → ∣ f (suc i) ∣ ≤ r * ∣ f i ∣) : IsAbsSummable f` with `T m = fromℕ (suc e) * ∣ f m ∣` and
  `N k = (k ⊗ q) + M`; `comparison S (∣ f i ∣ ≤ ∣ g i ∣ for i ≥ M)`. The ratio test is the one convergence theorem: sin/cos terms (defined by their own recursion) use it directly in M17b.
- `Standard`: `geometric-summable` and `summable-by-geometric` (`∣ f i ∣ ≤ C * r ^ i`, `0 ≤ r`, gap `r + 1/[1+ e ] ≤ 1#`), `expTerm x` (`x ^ n / n!` by the recursion
  `expTerm x (suc n) = (expTerm x n * x) * 1/[1+ n ]`), `expTerm-∣∣≤` (`∣ x ∣ ≤ y → ∣ expTerm x n ∣ ≤ expTerm y n`), `expTerm-summable`, `summable-by-exp` (`∣ f i ∣ ≤ expTerm (fromℕ K) i`).
- `Product`: `cauchy f g n = Σ[< suc n ] (λ i → f i * g (n ∸ i))`, exact identities `cauchy-partial`, `cauchy-error`, the estimate `cauchy-estimate`, and
  `cauchy-product arch S R (cf : Converges f l) (cg : Converges g m) : Converges (cauchy f g) (l * m)` for any two `IsAbsSummable` series (the general theorem, not only the exponential shape).
  No double sum is manipulated: `Σ[< N ] cauchy f g ≈ Σ[ i < N ] f i * Σ[< N ∸ i ] g` by induction on `N`, then the error is split at `h` (for `N = h + m`, `h ≤ m`).
Deviations and deferred: (1) `IsAbsSummable` carries the tail bound `T` only from `M` on, and the ratio test starts at an arbitrary `M`, so no shifting of series is needed. (2) Absolute
convergence is the only notion with an existence theorem; conditionally convergent series (alternating-series estimates) are not provided: `cos 2 ≤ -1/3` in M17d can use the ratio tail
(`l ≤ Σ[< 4 ] + T 4`, with the terms `1, -2, 2/3, -4/45, 2/315`). (3) **Deferred**: the optional abstract series `exp` as an `IsNaturalExp` (it needs `exp-+` from a binomial
identity for `expTerm` and `1 + x ≤ exp x` for all `x`; both are more work than falls out of M17a). (4) `Converges` has no limit-of-product law beyond `cauchy-product`; sums, scalars and `≤` are in.
Lessons: a sequence argument named `a` clashes with the Level variable, use `f g`; `∀ f n →` with `f` used only as `f (suc i) - f i` leaves `f`'s type unsolved (write `∀ (f : ℕ → A) n →`);
`zero` is also a ring field of `IsOrderedHeytingField`, so a signature needs `ℕ.zero`; for `n + suc m` use `j + M` style indexing (`suc j + M` reduces) or `ℕP.+-suc` casts via `Σ-≡`.

(b) Modules `Trig/Structures`, `Trig/Properties`, `Trig/Lipschitz`, `Trig/Series/{Terms,Binomial}`, `Trig/Series` (index `Trig`); each checks in 3–5 s and under 0.8 GB cold; `Everything` 14.5 s, 2.011 GB (1.87 GiB) max RSS, so no split of the aggregate check was needed.
- `Structures`: `IsTrig F L sin cos` with fields `sin-cong`, `cos-cong`, `sin-+`, `cos-+`, `sin²+cos² : sin x * sin x + cos x * cos x ≈ 1#`,
  `sin-small : ∣ h ∣ ≤ 1# → ∣ sin h - h ∣ ≤ h * h`, `cos-small : ∣ h ∣ ≤ 1# → ∣ cos h - 1# ∣ ≤ h * h`; and `mkIsTrig` taking parity
  (`sin (- x) ≈ - sin x`, `cos (- x) ≈ cos x`) in place of the Pythagorean identity, which then follows from `cos (x + - x) = cos 0 = 1`. The bounds are the weakest that give
  the derivatives (stage c: with `h = y - x`, `sin y - sin x - h cos x = sin x (cos h - 1) + cos x (sin h - h)`, bounded by `(∣ sin x ∣ + ∣ cos x ∣) h²`, and likewise for cos);
  `sin 0 ≈ 0` and `cos 0 ≈ 1` are the bounds at `h = 0`, so they are not fields. `∣ h ∣ ≤ 1#` is a hypothesis of both bounds, `h * h` (not `∣ h ∣ ^ 3`) the right-hand side.
- `Properties` (no Archimedean, no completeness): `sin-0`, `cos-0`, `sin-neg`, `cos-neg` (from `sin 0 = sin (x + - x)`, `cos 0 = cos (x + - x)` and the Pythagorean identity, by a 2×2 linear system),
  `sin--`, `cos--`, double angle `sin-double`, `cos-double`, `cos-double-sin`, `cos-double-cos` (written with `u + u`, not a `two`), `sq≤1⇒∣∣≤1`, `∣sin∣≤1`, `∣cos∣≤1`.
- `Lipschitz` (over `IsArchimedean`): `∣sin∣≤∣∣ : ∣ sin x ∣ ≤ ∣ x ∣` for every x (halving: `∣ sin x ∣ ≤ ∣ x ∣ + x * x * 1/[1+ e k ]` by induction with `e (suc k) = e k ⊗ 1`, then `arch-≤`;
  cotransitivity at `∣ x ∣` against 2 covers large x), `sin-lip`, `cos-lip : ∣ f x - f y ∣ ≤ ∣ x - y ∣` (via `sin x - sin y = 2 cos m sin d`), `sin-uc`, `cos-uc : IsUniformlyContinuous l u _` with modulus `ω n = n`,
  `sin≤id : 0 ≤ x → sin x ≤ x`, `cos-lower : 1# - (x * x) * 1/[1+ 1 ] ≤ cos x` (every x).
- Series model (`Trig/Series`, `module Trigs arch C`): one series for both functions. `Terms` defines the pair `trm x n = (ct x n , st x n)` (real and imaginary part of `(i x)^n / n!`) by
  `trm x (suc n) = (- st * x * 1/[1+ n ] , ct * x * 1/[1+ n ])`, so the wrong-parity terms are 0 and no factorial is needed; `ct-weight`/`st-weight` (the recursion with the division cleared),
  both bounded by `expTerm ∣ x ∣` (`terms-∣∣≤`), hence `ct-summable`/`st-summable` (comparison with `expTerm-summable`), `terms-cong`, `terms-neg`, and `small-tail` (ratio test from index 2 with ratio 1/2:
  for `∣ h ∣ ≤ 1#` the tail bound at 2 is `fromℕ 2 * expTerm ∣ h ∣ 2 = h * h`, so `∣ l - Σ[< 2 ] f ∣ ≤ h * h`; the first two partial sums are 1 and h). `Binomial`: `cauchy-weight`
  (`(n + 1) * cauchy f g (n + 1) = cauchy α g n + cauchy f β n` when `(j + 1) f (j + 1) = α j`, `(j + 1) g (j + 1) = β j`) and `binomial : ReQ x y n ≈ ct (x + y) n × ImQ x y n ≈ st (x + y) n`, by induction on n
  (multiply by n + 1, divide by `cancel`), with no binomial coefficients. `Series`: `sin`, `cos` (`sum-exists`), `sin-conv`, `cos-conv`, congruence and parity (termwise), `sin-+` and `cos-+` from `cauchy-product` (four products,
  `Converges-+`, `Converges-neg`, `Converges-resp-≈`, `Converges-unique`), `sin-small`, `cos-small` from `small-tail`, and `isTrig : IsTrig F L sin cos` through `mkIsTrig` (so the Pythagorean identity is derived).
Deviations: (1) the Pythagorean identity is a field and parity is derived, with `mkIsTrig` as the converse; it does not follow from the addition formulas and the bounds without an Archimedean argument.
(2) The sharp `∣ sin x - sin y ∣ ≤ ∣ x - y ∣` needs `IsArchimedean`, so it lives in `Lipschitz`, not `Properties`. (3) `F`, `L` are implicit module parameters of `Properties`/`Lipschitz` (as in `Exp/Properties`), explicit in `Series` and
`Structures` (the record's parameters are `F L sin cos`). **Deferred to stage d** (they need the series, not the abstract structure): `x - x³/6 ≤ sin x` for `0 ≤ x` and the upper bound `cos 2 ≤ -1/3`, `sin > 0` on `(0, 2]`; `1 - x²/2 ≤ cos x`
and `sin x ≤ x` are done abstractly. Lessons: `{- t}` starts a comment (write `{(- t)}`); `∣ expTerm ∣ x ∣ i ∣` does not parse (write `expTerm (∣ x ∣) i`); a where-bound `a` clashes with the Level variable; the ring solver cannot use `1# + 1# ≈ 2`
(pass `1#` as a variable, or state laws with `u + u`); to use a hypothesis like `q + q ≈ 1#` solve to a form with `(q :+ q)` and rewrite.

**M18 – Power series and the error function.** `erf` for the abstract reals, with no
integration theory, requested 2026-12-14. `erf x = κ · Σ (-1)ᵏ x²ᵏ⁺¹ / (k! (2k+1))` with
`κ · √π = 2`: the antiderivative power series of the Gaussian, so `erf′ = κ exp (- x²)`
comes from termwise differentiation. Over an Archimedean Cauchy-complete field with a
lattice, in `Data/Real/Abstract`, under the M13 constraints. All five stages (a–e) are
complete, hole-free, `--safe`, and wired into `Abstract.agda` (and `Bishop/Instances.agda`
for e).

Why a power-series layer first: M17 built sin and cos as hand-rolled series, and `Converges`
is a relation (every statement carries "let `l` be the sum" and a `Converges-unique` call).
A total `Σ∞` and a generic entire-series theory serve erf and later `sinh`, `cosh`, Bessel
functions and the like.

*a. Sums* (`Abstract/PowerSeries/Sum`, `module Sums arch C`).
- `Σ∞ S` for `S : IsAbsSummable f` (`sum-exists`), `Σ∞-conv`, `Σ∞-≈` (any limit is the
  sum), `Σ∞-cong` (independent of the witness and of `f` up to ≈).
- Closure of `IsAbsSummable` under `+`, scalar multiples and negation, with `Σ∞-+`,
  `Σ∞-scale`, `Σ∞-neg`.
- `interleave f` (g 2k = f k, g (2k+1) = 0), `summable-interleave`, `Σ∞-interleave`.

*b. Entire series* (`Abstract/PowerSeries/{Shift,Powers,Entire,Derivative}`, `module Entire arch C`, `module Derivatives arch C`).
- `IsEntire c`: for every `K : ℕ`, `Σ ∣ c n ∣ * Kⁿ` is absolutely summable. Summability at
  every `x` by comparison with `K ≥ ∣ x ∣` (`term-summable`); `eval E x = Σ∞ …`;
  `eval-cong` in the coefficients.
- `deriv c n = (n+1) c (n+1)` and `integ c`, with `integ c 0 = 0`, `integ c (n+1) = c n / (n+1)`
  (as `c n * 1/[1+ n ]`); both preserve `IsEntire` (the bound `n Kⁿ⁻¹ ≤ (K+1)ⁿ`);
  `deriv (integ c) ≈ c` pointwise.
- Headline: `entire-derivative : IsDerivative l u (eval E) (eval (deriv-entire E))` for every
  `l u`, and `integ-derivative`. Estimate: binomial bounds as in M10 `Recentre` / M17
  `Series/Binomial`; the remainder is dominated by a tail of `Σ ∣ c n ∣ (n(n-1)/2) Kⁿ⁻²` hence
  `K′ ∣ y − x ∣²`, giving a Lipschitz-type `IsDerivative` modulus.

*c. The error function* (`Abstract/Erf`, `module Erfs arch C N exp-series S π 0<π κ κ-spec`).
- `gcoef` (coefficients of `exp (- x²)`: `g 0 = 1`, `g 1 = 0`, `g (n+2) = - g n · 1/[1+ ⌊ n/2 ⌋ ]`),
  `ecoef = integ gcoef`; `gcoef-entire`; `gauss : eval gcoef-entire x ≈ exp (- (x * x))`
  (through `Σ∞-interleave` and the `expTerm` series for `exp (- x²)`).
- `erf₀ = eval ecoef-entire`, `erf = κ * erf₀`; `erf₀-0`, `erf₀-odd`;
  `erf-derivative : IsDerivative l u erf (λ x → κ * exp (- (x * x)))`; `κ-pos`;
  `erf-increasing : IsStrictlyIncreasing l u erf`; `erf-uc`.
- Then `erf⁻¹` from M15a's inverse (`Abstract/Inverse`) as for arcsin, if wanted.

*d. An abstract `exp`* (`Abstract/Exp/Series`, added 2026-12-14 after M18c; **done** 2026-12-20).
At the time, `Data/Real/Bishop/Instances` had no stdlib-only `exp` instance (M17 needed none;
`Reals/Instance/Setoids/BishopExp` wrapped the categorical `Analysis/Exp`, which works over any
Cauchy-complete Archimedean field), and `Erfs` takes `exp`, `IsNaturalExp` and `exp-series` as parameters.
Recommended: build them once for every Archimedean Cauchy-complete field rather than
for Bishop alone, then instantiate (e).
- `exp x = Σ∞ (expTerm-summable x)` (M18a's `Σ∞`), with `exp-series` by `Σ∞-conv`.
- `IsNaturalExp`: `exp 0 ≈ 1`, `exp (x + y) ≈ exp x * exp y` via the Cauchy product
  (`Series/Product`, `_⊗_`), monotone, positive, and `1 + x ≤ exp x` (the hard field).
  Read `IsNaturalExp` first; some of its fields may follow from the others.
- A bonus: `log` (M15c) and `Elementary` become available over any such field.

*e. Bishop* (`Data/Real/Bishop/Instances/Erf`, was the old d): erf for Bishop's reals,
applied abstractly first as in M17g (never pass a model-specific numerical fact across a
concrete instantiation). Takes `exp` from (d); `π` from `Instances/Trig`; `isSqrt` from
`Instances/Root`; `κ = 2 * (√π)⁻¹` from `#⇒invertible` on `√ π` (`0 < π` gives `0 < √π`),
so `κ * √π ≈ 2`. A thin module once (d) exists.

*Design decisions* (drafted 2026-12-14; flagged to the user).
1. WIP drafts use `{-# OPTIONS --without-K --allow-unsolved-metas #-}`, the Makefile's WIP
   convention: `make progress` loads them, `make check` fails until `--safe` is restored.
2. `exp` is a module parameter with its series model `∀ x → Converges (expTerm x) (exp x)`,
   as sin and cos are in `Trig.Series`. (Deriving it from `IsNaturalExp` would be harder.)
3. `κ` is a parameter with `κ * √π ≈ 2`: the layer has no built-in division.
4. `IsEntire` quantifies over natural `K`, not a radius: it is what `deriv` and `integ`
   need, and the entire case is all that erf needs.

*Deferred / out of scope.* The limit `erf x → 1` needs the Gaussian integral
`∫ e^(-t²) = √π / 2`; with no integration theory this is a separate, larger task (a
Wallis-product or Γ(1/2) argument; three to five stages). Elementary tail bounds
(`erfc`) are a possible follow-up.

*Order of work:* a, b, c, d, e. Each stage is committed once `make check` and `make layout`
pass with its modules hole-free and `--safe`.
*Done when* Bishop's reals have `erf` with oddness, `erf′`, strict increase and uniform
continuity.
*Status: **a done** (2026-12-14); **b done** (2026-12-14); **c done** (2026-12-14); **d done** (2026-12-20); **e done** (2026-12-20); **M18 done**.*
(a) `Abstract/PowerSeries/Sum` (`--safe`, 5.1 s, 0.56 GB; `Everything.Abstract` 9.0 s, 1.14 GB), imported by `Abstract.agda`. `module Sums arch C`: `Σ∞`, `Σ∞-conv`, `Σ∞-≈`, `Σ∞-cong`; witnesses `summable-+` (common index `N k = Nf (k ⊗ 1) ⊔ Ng (k ⊗ 1)`, tail by induction on `≤′` with `∣ f + g ∣ ≤ ∣ f ∣ + ∣ g ∣`), `summable-scale` (`T m = Tf m * (q + 1)` with `∣ c ∣ ≤ q + 1`, `N k = Nf (k ⊗ q)`, `1/[1+]-⊗`), `summable-neg`; `Σ∞-+`, `Σ∞-scale`, `Σ∞-neg` all through `Σ∞-≈` (no re-proved limit laws). Interleaving is by the shift recursion `interleave f (suc (suc n)) = interleave (f ∘ suc) n`, so `interleave-sum : Σ[< n ] interleave f ≈ Σ[< ⌈ n /2⌉ ] f` is one recursion with `Σ-split`, no parity case analysis; `summable-interleave` has `M = Mf + Mf`, `T m = Tf ⌈ m /2⌉`, `N k = Nf k + Nf k` (`half-ge : K + K ≤ n → K ≤ ⌈ n /2⌉`); `Converges-interleave`, `Σ∞-interleave`. Deviation: none; `Σ∞-cong` replaces the planned `Σ∞-irrel`. Lesson: `a` is the level variable, so do not name a local `a`; `∣∣≤-zero` is not exported from `Series.Convergence`, use `∣∣≤-intro`.
(b) Modules `PowerSeries/Shift` (3.6 s, 0.54 GB), `Powers` (3.3 s, 0.45 GB), `Entire` (3.6 s, 0.51 GB), `Derivative` (4.0 s, 0.58 GB), all `--safe` and imported by `Abstract.agda`; `Everything.Abstract` 9.0 s, 0.97 GB. Deviation from the draft: the two derivative theorems moved out of `Entire` into `Derivative` (`module Derivatives arch C`), and the split into `Shift` and `Powers` is new.
- `Shift`: `cons`, `summable-drop`, `summable-cons`, `Converges-pre k : Converges (f (k + ·)) l → Converges f (l + Σ[< k ] f)`.
- `Powers`: `abs-pow-≤`, `bernoulli : K ^ suc n + (n + 1) K ^ n ≤ (1 + K) ^ suc n`, `Rem x y n = (y^(n+2) - x^(n+2)) - ((n + 2) x^(n+1)) (y - x)`, `Rem-step : Rem (n + 1) ≈ y Rem n + (n + 2) x^(n+1) (y - x)²` (a ring identity), `Rem-bound : ∣ Rem x y n ∣ ≤ (n + 1)(n + 2) K ^ n q` for `∣ x ∣, ∣ y ∣ ≤ K` and `∣ (y - x)² ∣ ≤ q` (induction, constants `(n+2)² ≤ (n+2)(n+3)`).
- `Entire`: `term-summable` (comparison with `K ≥ ∣ x ∣`), `eval`, `eval-cong`, `deriv-entire` (comparison with `summable-drop` at `K + 1` through `bernoulli`), `integ-entire` (comparison with `summable-cons 0 (summable-scale K …)`), `deriv-integ`.
- `Derivative`: `pd`, `Converges-abs-≤`, `sx-conv` (the derivative series shifted by `Converges-pre 1`), `remainder-bound : ∣ (f y - f x) - (y - x) f′ x ∣ ≤ (∣ y - x ∣ * ∣ y - x ∣) * Σ∞ S₂`, where `S₂` is the second derivative's summability witness at `K` (terms `m ≥ 2` against `Rem-bound`, a shifted majorant by `Converges-pre 2`, the terms `n = 0, 1` vanish by the ring solver); `entire-derivative` with modulus `ω n = n ⊗ B` (`B ≥ Σ∞ S₂`, `1/[1+]-⊗`); `integ-derivative` by `derivative-resp-f′`.
- No `2nd derivative` theorem was needed beyond `IsEntire (deriv (deriv c))`.
Lessons: `eval E y + - eval E x` does not parse (`+ -` reads as the integer prefix `+_`): write `(… + (- …))`; `≤-respˡ-≈` is `x ≈ y → x ≤ z → y ≤ z` (to convert `x ≤ z` into `y ≤ z`, pass `x ≈ y`).
(c) `Abstract/Erf` (`--safe`, 6.6 s, 0.81 GB; `Everything.Abstract` 8.5 s, 1.11 GB), imported by `Abstract.agda`; `Entire` gained `^-cong` and `eval-cong-arg` (congruence in the argument) and `Derivative` gained `interval-bound` (one natural `K` with `∣ x ∣ ≤ K` on `[ l , u ]`, used by `erf-increasing`; `entire-derivative` keeps its own local copy of the same argument). `module Erfs arch C N exp-series S π κ κ-spec`.
- Deviation from the draft: the Gaussian coefficients are now `gcoef = interleave gc` with `gc k = (-1)^k / k!` (`gc (k + 1) = - (gc k * 1/[1+ k ])`), not the `⌊ n /2⌋` recursion; `gc` is top level, `gcoef` and `ecoef = integ gcoef` live in `Erfs` since `interleave` needs `arch C`. `0<π` is no longer a parameter (`κ-pos` needs only `κ * √π ≈ 2` and `0 ≤ √π`).
- `interleave-cong`, `interleave-pow : interleave f n * (c * x ^ n) ≈ interleave (λ j → f j * (c * (x * x) ^ j)) n` (two-step induction generalising `f` and `c`), `gc-exp : expTerm (- t) k ≈ gc k * t ^ k`, hence the one pointwise lemma `gcoef-term : term gcoef x n ≈ interleave (expTerm (- (x * x))) n`, used twice: `gcoef-entire` (comparison with `summable-interleave (expTerm-summable (- K²))`) and `gauss : eval gcoef-entire x ≈ exp (- (x * x))` (`Converges-interleave` of the `exp` series).
- `erf₀-0` (every term vanishes at 0), `erf₀-odd` (`termodd` from `odd-pow : interleave f m * (- x) ^ suc m ≈ - (interleave f m * x ^ suc m)`, again a two-step induction), `erf-derivative = derivative-const-* κ … (derivative-resp-f′ gauss (integ-derivative …))`, `κ-pos` (`0<*⇒0<ˡ`), `erf-cong`, `erf-increasing l u l<u` (`derivative⇒strictly-increasing` with the lower bound `κ exp (- b) ≤ κ exp (- x²)` on `[ l , u ]`, `x² ≤ b = K * K`, and `small-ℕ`), `erf-uc l u l<u`. Deviation: `erf-increasing` and `erf-uc` take `l < u` (the existing `derivative⇒strictly-increasing` does). Deferred: none.
(d) `Abstract/Exp/Series` (`--safe`, 5.12 s, 529 MiB; `Everything.Abstract` 12.33 s, 1274 MiB), imported by `Abstract.agda`. Moved the generic Cauchy-product weight helpers (`Σ-shift`, `cauchy-scaleˡ`, `cauchy-scaleʳ`, `fromℕ-≡`, `cauchy-weight`, `cancel`) from `Trig/Series/Binomial` (4.28 s, 441 MiB; re-exported `public` there, unused imports pruned) into `Series/Product` (5.91 s, 601 MiB) so `Exp/Series` does not depend on `Trig`.
- Top-level: `expTerm-cong`, `expTerm-weight`, `expTerm-binomial` (via `cauchy-weight` and `cancel`), `expTerm-nonneg`, `expTerm-0`, `geo-J`, `geo-ineq`.
- `module Exps arch C`: `exp x = Σ∞ (expTerm-summable arch x)`, `exp-series`, `exp-cong`, `exp-0`, `exp-+` (via `cauchy-product` and `expTerm-binomial`), `exp-neg-inverse`, `exp-nonneg` (halving and `square-nonneg`), `1+≤exp-nonneg` (via `limit-≤` against the two-term sequence `1, x, 0, …`), `geo-exp` (`(1 - y) * exp y ≤ 1` via `arch-≤`), `1-y≤exp-neg`, `1+≤exp` (cotransitivity at `1`, with `exp x < 1` giving `0 ≤ - x` without needing `exp-reflects-<`), `isNaturalExp = mkIsNaturalExp exp-cong exp-+ 1+≤exp`, re-exporting `isExp`, `exp-mono-<`, `exp-reflects-<`, `exp-pos`. Deviations: none. Deferred: none.
(e) `Abstract/Erf/Series` (`--safe`, 4.87 s, 590 MiB) and `Bishop/Instances/Erf` (7.36 s, 926 MiB), imported by `Abstract.agda` and re-exported from `Bishop/Instances.agda` (`Everything.Abstract` 7.99 s, 955 MiB; `Everything.Setoids` 13.43 s, 1806 MiB). `Erf/Series` (`module Models arch C S`) applies `Exps`, `Elementary` (`π`, `2<π`), `0<√` and `Erfs` abstractly once (`κ = div (1# + 1#) (√ π) √π#0`, `κ-spec = div-*-cancel`), so `Bishop/Instances/Erf` is a thin instantiation re-exporting `exp`, `exp-series`, `isNaturalExp`, `κ`, `κ-spec`, `κ-pos`, `erf₀`, `erf`, `erf₀-0`, `erf₀-odd`, `erf-cong`, `erf-derivative`, `erf-increasing`, `erf-uc` (leaving `√_` and `π` in `Instances/Root` and `Instances/Trig`). Deviations: none. Deferred: none.

**M19 – Documentation and API hygiene.** Five items from `ChrisQs.md`, a notes file since deleted
(a–c added 2026-12-17, d–e 2026-12-18).
No new mathematics. Order: a, b, d, c, e, so the tutorial is written against settled signatures,
the prelude, and no milestone numbers.
- *a. Explicit vs implicit audit.* Convention: an argument is implicit when it is inferable
  from a later argument or the result type, and explicit only where inference demonstrably
  fails (e.g. `⊩-∨`'s `{a} {φ} {ψ}`, since `⟨_,_⟩` is not injective) or for performance.
  Every argument that stays explicit although it looks inferable gets a one-line
  `-- explicit: <reason>` comment. Method: for each public signature, try flipping to
  implicit and typecheck; keep the flip if it passes and is not slower, otherwise keep it
  explicit and add the note. Do it one subsystem at a time (Internal, OrderedField, Reals
  properties, Data/Real/Abstract), committing after each passes `make check`. Callers need
  editing, so no module may exceed the 1 min / 2 GB budget afterwards.
  *Done when* every public signature either follows the convention or carries an
  `-- explicit:` note.
  *Status (2026-12-18):* rule refined by the user: implicit whenever certain from other
  arguments; `-- explicit:` comments only for **performance** exceptions (inference failures just stay
  explicit). Tooling in `scripts/`: `implicit-scan.py` (candidates), `implicit-apply.py` (rewrite
  signature, clauses and call sites; Agda judges; rolls back failing definitions; per-module timing
  against `_scratch/baseline.json`, regression = >15% + noise; 150 s timeout), `implicit-run-all.py`
  (driver, leaves first). Level A (name is a bare token in a later explicit type; 342 candidates,
  94 files): 69 definitions flipped in 50 files, no timing regressions or timeouts; `make check` passes
  (19.5 min). The rest fail inference (operands of `_*_`, projections, ...) and stay explicit.
  Level B (152 nested-only candidates, 96 files): 19 more definitions flipped in 25 files; `make check`
  passes (20.6 min). One performance rollback: `Analysis/Recentre.agda` (`recentre`, `g` implicit
  6.3 s -> 8.1 s), now carries an `-- explicit:` note. Convention: inference failures stay explicit
  without comment; only performance exceptions are commented.
  Documented in Performance.md ("Implicit versus explicit arguments"). Scope: top-level signatures
  only; binders in records, `where` blocks and module parameters are not audited. Treat M19a as done
  for top-level signatures.
- *b. Remove milestone references from documentation.* Milestone numbers (`M3`, `M18c`, …)
  stay only in PLAN.md and commit messages. In `src` headers and comments, Logic.md,
  Performance.md, Audit.md and README.md, replace each by the module name or topic.
  Method: `grep -rnE '\bM[0-9]+[a-z]?\b'`, rewrite each hit by hand (many are cross-references
  that need the target module's name), review the diff, `make check` (comment-only, so no
  typecheck change expected). The layout comments in §4 above are the exception: they
  are PLAN.md.
  *Done when* the grep finds hits only in PLAN.md.
  *Status: **done** (2026-12-18), commit 40d89b3.* 119 source files, Logic.md, Performance.md,
  the Makefile, `scripts/m12-rename.py` and ChrisQs.md. Comment-only in `src` (no non-comment
  line differs). Descriptive uses ("the rationals object of M4") became module names. Local
  variables called `M3`, `M4`, `M5` in `Properties/ProductAssoc` are not milestones and were
  kept. `make check` over the whole library was still running when committed; subsequent
  full `make check` runs passed (M19a, M20, M11).
- *c. Logic tutorial.* New section or file (Logic.md §0, or `Tutorial.md`) that comes
  before the reference material. Contents: (i) a worked `1 + 1 ≈ 2` as an equation of maps
  `⊤ ⇒ N`, by PNNO recursion and β-laws with no forcing; (ii) a worked `∃ n. n + 1 ≈ 2`
  showing the cover and `⊩-∃`/`Locally`; (iii) a table of the constructive reading of each
  connective against its classical reading (∨ and ∃ are local; excluded middle
  `φ ∨ ¬φ` as an extra axiom, equivalent to Booleanness; Setoids at Γ = ⊤ with choice as
  the classical case). Every example is a real, typechecked module under `src` or
  `_scratch`, linked from the text.
  *Done when* a reader can reproduce both examples from the tutorial alone.
  *Status: **done** (2026-12-18)*: `Tutorial.md` plus the checked module
  `src/Categories/Internal/Tutorial.agda` (imported by the `Categories.Internal` index, so
  `make check` covers it; 3.6 s). Findings recorded in the text: for the empty context the
  stage is not inferable from `ρ`, so `_⊨_ {Δ = Δ}` is needed; a proof of `∃` is a witness on
  a cover (`φ-reading`). Not covered: a worked `∨`/`⇒` example and excluded middle in a model;
  add them if readers ask.
- *d. Logic prelude* (added 2026-12-18). One module, parameterised like `Logic`
  (`regular extensive`, optional `H` and `pnno`), re-exporting a small list: forcing
  (`_⊩_`, `⊩-∧ ⊩-∨ ⊩-∃ ⊩-Eq`, intro forms, `⊩-local`, `⊩-stable`, `⊩-resp-≈`), locality
  (`Locally`, `Locally-do`, `runᴸ`, `glueᴸ`, `Refute`), syntax (`Fm`, `⟦_⟧ᶠ`, `_⊨_`, `sound`
  and the `⊨-…` helpers) and induction (`N-ind-⊨`, `N-ind-⊩`). Not exported: cover and
  pullback plumbing, lattice laws (`∃⊣^*`, Frobenius, Beck–Chevalley). Types first: the
  export list is written before anything moves. Then migrate callers one subsystem at a
  time. *Done when* a typical module of the reals needs only the prelude plus `using` lists.
  *Scoping finding (2026-12-18):* 74 modules already open `Logic regular extensive`, which
  already re-exports `Local`, `Cover`, `Lattice` and `Heyting`; only 5 open `Formula` and 6
  `Induction` (which also needs the `pnno`). So `Logic` already is the prelude for almost
  every consumer, and a new module would mostly rename it. Revised scope: (i) document in
  Logic.md that `Logic` is the entry point and what it exports; (ii) decide whether `Formula`
  should be re-exported from `Logic` (5 modules; check for name clashes first); (iii) leave
  `Induction` separate because of the `pnno` parameter. The export list above stays as the
  target for (i).
  *Status:* (i) **done** (2026-12-18): Logic.md §5.0 "Which one to open". (ii) **decided: no**:
  `Formula` imports `Logic`, so `Logic` cannot re-export it (an import cycle), and a new
  umbrella module would add `Formula`'s names (`Fm`, `Var`, `var`, `⟦_⟧ᶠ`, …) to the 74 modules
  that only need `Logic`, risking clashes for 5 modules' benefit. (iii) **decided: keep apart**.
- *e. Irrelevance and `Decidable` experiment* (added 2026-12-18). Time irrelevant proof
  fields, and `from-yes (decide …)` on closed instances, against the current definitions
  on one slow record (candidate: an `OrderedField` record, or `Formula` instances). Record
  the outcome as a row in Performance.md, with timings and heap. Hypothesis to test:
  irrelevance and `T (isYes d) = ⊤` (η) save only proof-body comparison, not data
  unfolding. *Done when* Performance.md says when each is worth using.
  *Status: **done** (2026-12-18)*: results in Performance.md ("Irrelevance, `Prop` and `Decidable`: measured"); benchmark script in `_scratch/IrrelExp/gen.py` (untracked scratch; the generated variants and the numbers are reproduced in Performance.md). Headline: irrelevance and `Prop` removed a > 100 s proof comparison in a ten-field ℚ record; `Decidable` gave no saving on closed ℚ; irrelevant `ℝ.regular` is blocked by `--irrelevant-projections` under `--safe`.
  *Consequences for the plan:* (i) M19a (explicit/implicit audit) need not treat irrelevance as a
  performance lever for fields like `ℝ.regular`; (ii) a candidate follow-up is to look for
  *carried-only* proof fields in large records (e.g. `OrderedField` laws, `Formula` instances)
  and make them `.irrelevant` or `Prop`, measuring each against the typecheck budget, one record
  at a time; not scheduled; (iii) M21 (algebra pilot) should measure the layered record
  declarations with and without `.irrelevant` law fields; (iv) the `Decidable` idea is dropped for
  closed ℚ facts, where `opaque` fractions remain the fix. Limits of the experiment: one machine,
  fixed workloads on closed rationals; the 3000-instance runs hit the 2 GB heap and measure
  declaration count more than proofs; the cause of the > 100 s case was found by removing the
  comparison, not by profiling.

**M20 – Reals objects by universal property** (proposed 2026-12-18; types first, from
`ChrisQs.md`). State `CauchyReals` as the initial object, and `DedekindReals` as the
terminal object, of the category of Archimedean (Cauchy-complete) ordered field objects in
𝒞. Keep the predicate bundles of `Specification` unchanged and prove the two forms
equivalent. Then approximability is a consequence of initiality, not a hypothesis.
- *Open question first:* terminal Dedekind needs cuts of size beyond the ambient universe
  (Setoids over `Set` puts them in `Set₁`), so decide the statement's universe levels
  before drafting. Possible answers: terminal among fields of a bounded size only; a
  topos-level statement; or keep the predicate form for Dedekind.
- *Order:* (a) the category of fields and field homs (types only, headline lemma
  statements); (b) initial ⇒ predicates (approximability from uniqueness); (c) predicates
  ⇒ initial (existing `Uniqueness`/`Transport` modules should supply most of it);
  (d) terminal Dedekind, if the universe question has an answer.
*Done when* the headline equivalences are stated and the universe decision is recorded
here. Proofs follow only on the user's sign-off.
*Design signed off (2026-12-20):*
- *Universe decision:* keep the universal properties internal in `𝒞 : Category o ℓ e` at
  level `o ⊔ ℓ ⊔ e` (no universe jump inside `𝒞`, since cuts are subobjects
  `Sub (Γ ×ᶜ ℚ)`); document the `Setoids 0ℓ 0ℓ` size caveat (cuts live in `Set₁`, so
  `ℝᴰ` is not an object of `Setoids 0ℓ 0ℓ`); keep `Data.Real.Specification` in predicate
  form on the stdlib side.
- *Cauchy converses:* implement **both** Route A (via `Construction.Cauchy`) and Route B
  (subfield `Iₐ ⊆ I` of rationally approximable elements, avoiding `EffectiveQuotients`),
  **plus** a **choice-free** version over `ℝℚ-Fields` (Archimedean, rationally
  Cauchy-complete ordered field objects: `RationallyCauchyReals` ↔
  `RationallyCauchyRealsᵁ`), alongside the `CountableChoice` version over `ℝ-Fields`.
- *Dedekind converse:* prove `universal⇒dedekind-from-construction` from
  `Construction.Dedekind.Reals.dedekindReals` (`HeytingSubobjects` + `PowerObject ℚ`,
  choice-free).
- *Wiring:* restore `--safe` on all M20 modules and wire them into
  `src/Everything/Categorical.agda`.
*Status: **done** (2026-12-20).* Modules (all `--safe`, imported by `Everything/Categorical.agda`, `10.43 s`, `1432 MiB`):
- `Categories/Object/Reals/Universal` (`5.97 s`, `768 MiB`): `Arch-Field`, `Arch-Fields`, `ℝℚ-Field`, `ℝℚ-Fields`, `RationallyCauchyReals`, `RationallyCauchyRealsᵁ`, `CauchyRealsᵁ`, `DedekindRealsᵁ`; `rationallyCauchy⇒universal`, `cauchy⇒universal`, `dedekind⇒universal`, `dedekindᵁ⇒terminalℝ`, and the existence-assisted converses (`universal⇒rationallyCauchy-with`, `universal⇒cauchy-with`, `universal⇒dedekindℝ-with`, `universal⇒dedekind-with`).
- `Categories/Object/Reals/Universal/FromConstruction` (`7.45 s`, `1008 MiB`): Route A converses `universal⇒rationallyCauchy-from-construction` (choice-free), `universal⇒cauchy-from-construction` (`CountableChoice`), and `universal⇒dedekind-from-construction` (choice-free, via `PowerObject ℚ`).
- `Categories/Object/Reals/Universal/Subfield/Base` (`20.90 s`, `1760 MiB`): opaque internal subobject `Approxₛ ⊆ I` of rationally approximable elements with choice-free closure under `0, 1, -, +, ·, #⇒invertible`.
- `Categories/Object/Reals/Universal/Subfield` (`14.76 s`, `1274 MiB`): Route B ordered field `Fₐ = Iₐ ↣ I` (no `EffectiveQuotients`), choice-free `approximable-from-initialℚ` and `universal⇒rationallyCauchy-subfield`, and `CountableChoice` `approximable-from-initial` and `universal⇒cauchy-subfield`.
- `make layout` passed; `make check` passed (`19m4s`). Deviations: none. Deferred: none.

**M21 – Algebra hierarchy pilot** (proposed 2026-12-18; investigation, from `ChrisQs.md`).
The questions: smaller `ElementLaws` records; elementwise structures declared first, with the
usual versions derived; a generic (Lawvere-theory) declaration that gives homs,
functoriality and naturality for free; the standard records kept as thin wrappers.
- *Pilot:* one equational chain, Monoid → Group → Ring. Layer the laws as stdlib does
  (`IsMagma → IsSemigroup → IsMonoid`). Read "elementwise" as a natural family over all
  stages Γ (Yoneda), not "instantiated at ⊤", which fails without enough points.
- *Measure:* typecheck time and heap per module against the budget, and boilerplate line
  count removed, before and after. Performance.md already records that record
  declarations mentioning our own operations can be slow.
- *Scope limit:* Lawvere theories cover only equational structure. Ordered fields (≤, #,
  inverses where nonzero) need coherent theories, so a generic framework would stop at
  rings unless that is extended.
- *Decision gate:* stop and report; do not convert the hierarchy without sign-off.
*Done when* the pilot is measured and a recommendation is written here.
*Status: **pilots done and merged into `main`** (2026-12-20 / 2026-12-21; layered/Lawvere pilots, Heyting/coherent/negative-fragment framework, `OrderedFields≃Models`, all `--safe`, in `Everything.Categorical`); stopped at decision gate (no production hierarchy converted).*
Equational pilot: seven `--without-K --safe` modules under `src/Categories/Object/Algebra/Pilot/` (zero warnings, holes, or forbidden tokens; `make layout` passed; production files and `Everything/*` untouched). Fresh checks (`+RTS -M2G -c -s -RTS --safe`, cold `.agdai`):
- Baseline `Categories/Object/CommutativeRing.agda`: 437 LOC, 3.91 s, 398 MiB (252.0 MB max res).
- Pilot A — layered Yoneda / elementwise-first: `Pilot/Layered` 476 LOC, 4.23 s, 450 MiB (247.7 MB max res); `Pilot/LayeredIrrel` 233 LOC, 2.62 s, 317 MiB (167.0 MB max res; omits `homRing`, `toIs*`, `fromIs*`, and homs).
- Pilot B — syntactic equational / Lawvere-style framework: `Pilot/Theory` 362 LOC, 2.95 s, 292 MiB (177.3 MB max res); `Pilot/Functorial` 211 LOC, 3.59 s, 353 MiB (254.7 MB max res); `Pilot/Examples` 423 LOC, 3.41 s, 368 MiB (222.4 MB max res); `Pilot/Wrappers` 357 LOC, 4.55 s, 440 MiB (287.3 MB max res); `Pilot/TheoryIrrel` 114 LOC, 3.10 s, 385 MiB (198.6 MB max res).
Heyting theory pilot (upgrading Pilot B to full first-order intuitionistic logic so `OrderedField` — including tightness `¬(y < x) ∧ ¬(x < y) ⊢ x ≐ y` — is captured): five `--without-K --safe` modules under `src/Categories/Object/Algebra/Pilot/Heyting/` (zero warnings, holes, or forbidden tokens; `make layout` passed; cold `.agdai` with `+RTS -M2G -c -s -RTS --safe`):
- Baseline `Categories/Object/OrderedField.agda`: 360 LOC, 12.37 s, 1288 MiB (652.6 MB max res).
- `Pilot/Heyting/Syntax.agda`: 136 LOC, 0.9 s, 114 MiB (59.0 MB max res) — `HSignature`, `Vec`-indexed `HTerm`, fragment flag `HFrag = coh | hey`, `HFm sig fr n` (`⇒ₕ`, `∀ₕ`, hence `¬ₕ`, `⇔ₕ`, only at `hey`), `HTheory fr`, `coh→hey`, `coh→heyT`, signature morphisms.
- `Pilot/Heyting/Semantics/Core.agda`: 300 LOC, 4.2 s, 386 MiB (217.8 MB max res) — powers, `Struct`, evidence `Ev fr` (`cohᵉ`, `heyᵉ H`), compilation `fmᶠ`/`subᴴ` into `Internal.Formula`, `pullStruct`; needs only regular + extensive.
- `Pilot/Heyting/Semantics.agda`: 216 LOC, 3.8 s, 388 MiB (245.7 MB max res) — `Model`, `Model⇒`, `Models T`, `_⇛_`, `forget`, at a fragment `fr` and evidence `ev`.
- `Pilot/Heyting/Embedding.agda`: 124 LOC, 4.3 s, 536 MiB (270.1 MB max res) — Heyting semantics of `coh→hey φ` equals the coherent semantics of `φ`; functors `⇑`, `⇓` between `Models T` and `Models (coh→heyT T)`.
- `Pilot/Heyting/Examples.agda`: 350 LOC, 5.8 s, 471 MiB (274.6 MB max res) — `CommRingT` (coherent), `CommRingT⁺` (coherent), `OrderedFieldT` (Heyting), `Forgetful`, `CommRingLift`, `OrderedFieldLift`.
- `Pilot/Heyting/Wrappers.agda`: 383 LOC, 6.2 s, 573 MiB (319.5 MB max res) — `OrderedFields` category, `OrderedFields≃Models : StrongEquivalence OrderedFields (Models OrderedFieldT)`, `CommRingT⁺⇛OrderedFieldT`.
- `Pilot/Heyting/HeytingFunctor.agda`: 150 LOC, 7.6 s, 685 MiB (424.4 MB max res) — `CoherentCategory`, `HeytingCategory`, `CoherentF`, `HeytingExt`, `HeytingF` (= `CoherentF` + `HeytingExt`), evidence `FEv`.
- `Pilot/Heyting/Functorial/Terms.agda`: 269 LOC, 5.1 s, 538 MiB (315.9 MB max res) — `pow-iso`, `ctx-iso` (+ `ctx-wk`, `ctx-top`), `liftStruct`, `term-lift` (for coherent functors).
- `Pilot/Heyting/Functorial/Forcing.agda`: 352 LOC, 27.7 s, 754 MiB (396.9 MB max res) — `⊩-lift` for any fragment, generic `∧/∨/≐/rel-core`, coherent `∃` case, module `Hey` for `⇒`/`∀`.
- `Pilot/Heyting/Functorial.agda`: 159 LOC, 4.6 s, 481 MiB (320.8 MB max res) — `Lift` (any fragment), `Functorial.Coherent.liftModels` and `Functorial.Heyting.liftModels`.
Key findings:
1. `agda-categories` 0.3.0's `Categories.Theory.Lawvere` ships only the semantic interface (`Identity`/`Triv`), with no syntactic presentation builder and no model-category/hom infrastructure.
2. `.irrelevant` law fields give `refl` proof-erasure (`trivialRing₁ ≡ trivialRing₂`, `ℤ-modelᴵ₁ ≡ ℤ-modelᴵ₂`) with negligible standalone speedup, but under `--safe` (no `--irrelevant-projections`) they cannot be projected into relevant `agda-categories`/`stdlib` records (`IsMonoid`, `IsCommutativeRing`, `CommutativeRingᴬ`).
3. In Pilot B, `Fin`-indexed terms and `X ^ 2 = X × (X × ⊤)` caused ~780 LOC of inclusion/wrapper boilerplate, and equational theories stopped at rings before `OrderedField`.
4. The Heyting pilot fixes both issues: `Vec`-indexed arguments make theory inclusions (`CommRingT↪OrderedFieldT`) one line per axiom, and arity-`0/1/2` special-cased powers eliminate power-unpacking wrappers completely (`Heyting/Wrappers.agda` is 236 LOC for `OrderedField` vs 357 LOC in equational `Wrappers.agda` for `CommutativeRing`, with definitional `refl` round-trips). All modules stay well under 1 min / 2 GB, with `Examples` + `Wrappers` checking in ~3 s each.
Tightening of the Heyting pilot (2026-12-21; same branch, all five modules cold-checked above):
- *Semantics and soundness reuse `Categories.Internal.Formula`.* `Semantics.fmᶠ : HFm sig n → Fmᴴ heyting (Xs (Carrier S) n)` compiles a formula into the production internal language (contexts `Xs X n = ∙ ▹ X ▹ … ▹ X`, terms via `Internal.Term` with `tupleᵗ`/`opᵗ`/`termᶠ`). `⟦_⟧ₕ`, `_[_]⊨ₕ_` and `soundₕ` are `⟦_⟧ᶠ`, `_⊨_` and `sound` of Formula; the bespoke evaluator (`projs`, `drop₀`, `evalₑ`, `eval`) and the second soundness proof are gone (Semantics 668 → 457 LOC, 25.8 s → 4.7 s).
- *Theory morphisms are semantic.* `T₁ ⇛ T₂` is a signature morphism plus a proof that every model of `T₂` satisfies the translated axioms of `T₁` (`mk⇛` from Kripke–Joyal proofs); `forget : T₁ ⇛ T₂ → Functor (Models T₂) (Models T₁)`. The syntactic `_⊢ₕ_⇒_` / `HTheory⇒` were dropped, so derived axioms are allowed without fixing a proof calculus. Example: `CommRingT⁺` (derived `distribʳ`) with `CommRingT⁺⇛OrderedFieldT`.
- *Wrappers is an equivalence, not `refl` round-trips.* `OrderedFields≃Models : StrongEquivalence OrderedFields (Models OrderedFieldT)` (via `niHelper`) replaces the earlier definitional round-trips, which only held on carriers and homs. `Wrappers` no longer imports `Pilot/Layered`.
- *Functorial ported to the new API* with the same headline statements (`liftStruct`, `liftModel`, `liftHom`, `liftModels`). New: `ctx-iso X n : F₀ ⟦Xs X n⟧ᶜ ≅ ⟦Xs (F₀ X) n⟧ᶜ` with squares `ctx-wk`, `ctx-top`; `var-lift`/`term-lift`/`terms-lift` (the term interpretation in the lifted structure is `F₁` of the original, up to `ctx-iso`; proved through `opᵗ-⟨⟩`, `tupleᵗ-⟨⟩`); `⊩-lift` is stated against `⟦ fmᶠ S φ ⟧ᶠ`. `pow-iso` is kept for operation and relation arities.
- *Performance cleanup (same day).* `Wrappers` 45 s → 5.6 s; `Functorial` 53 s / 1887 MiB → split into `HeytingFunctor` / `Functorial.Terms` / `Functorial.Forcing` / `Functorial`, worst module 25.8 s / 752 MiB. What worked: (1) `--profile=definitions` to locate the cost (one definition each: `OrderedFields≃Models` 38.7 s, `⊩-lift` 39.4 s). (2) In `Wrappers`, the cost was the *type* of the `G∘F≈id` components, not their proofs: Agda compares `fromModel (toModel F)` with the expected type at record type `OrderedField` by eta, and unfolds all of `fromElementLaws` when the arguments are not syntactically identical. Stating `field-round` at exactly the expected composite type, `OrderedField⇒ (Functor.F₀ (FromModels ∘F ToModels) F) F`, makes the comparison trivial (retyping to `fromModel (F₀ ToModels F)` or `fromModel (toModel F)` stays slow, ~19 s per component). Proving the ring fields of the round trip by hand (`idOp`) also avoids comparing F's ring with the one `fromElementLaws` builds. (3) In `Functorial`, one big `⊩-lift` with nested `let`s elaborated slowly; splitting into one lemma per connective taking the induction hypotheses as arguments (`Lift⊩ S φ`) did not help by itself, but proving each case once for *generic* subobjects/morphisms (`∧-core`, `⇒-core`, `≐-core`, `rel-core`, and `rel-eq` for the equation) removed most of the cost (53 → 37 s; the unifier no longer normalises `⟦ fmᶠ S φ ⟧ᶠ` and `termᶠ` terms), and splitting along the terms/forcing seam gave the rest. What did not help: making `toModel`/`fromModel` proof fields opaque (they already were); retyping the round-trip components to `fromModel (F₀ ToModels F)`.

Coherent fragment (2026-12-21; same branch): one syntax indexed by fragment, not separate frameworks.
- *Syntax.* `HFrag = coh | hey`; `HFm sig fr n` has `⊤ ⊥ ∧ ∨ ∃ ≐ rel` at every fragment and `⇒ₕ`, `∀ₕ` (hence `¬ₕ`, `⇔ₕ`) only at `hey`; `HTheory fr` has axioms in `HFm sig fr`. `coh→hey` and `coh→heyT` embed. `CommRingT`, `CommRingT⁺` are coherent; `OrderedFieldT` is Heyting, but only `f-≤-antisym` (¬ in the antecedent) needs it: every other axiom, including `f-<-cotrans`, `f-#⇒invertible` and `f-invertible⇒#` (∨, ∃), is coherent. The axiom statements are unchanged.
- *Semantics.* The production `Formula` already carries its fragment (`coherent` or `heyting H`) and is defined over a regular extensive category only. `Semantics.Core` (parameters: regular, extensive) compiles `HFm sig fr n` with an evidence value `ev : Ev fr` (`cohᵉ` carries nothing, `heyᵉ H` the Heyting subobjects) to `Formula (realize ev)`, so coherent semantics never mentions `HeytingSubobjects`. `Semantics regular extensive fr ev` gives `Model`, `Model⇒`, `Models T`, `_⇛_`, `forget` for either fragment. `Embedding` proves `subᴴ S (heyᵉ H) (coh→hey φ) ≡ subᴴ S cohᵉ φ` and gives functors `⇑`, `⇓` between `Models T` (coherent) and `Models (coh→heyT T)`, identity on structures and arrows. Theory morphisms `_⇛_` stay within one fragment, so `CommRingT` into `OrderedFieldT` is `coh→heyT CommRingT ⇛ OrderedFieldT` (composing with `⇓` gives coherent models: `OrderedField→CommRingᶜ`).
- *Functors.* `CoherentF` (cartesian functor with subobject lifting preserving `^*`, `⊤`, `⊥`, `∧`, `∨`, `∃`, `Eq`); `HeytingF` is `CoherentF` plus `HeytingExt` (`⇨`, `∀`), so `HeytingF → CoherentF` is a field projection. Terms, `ctx-iso` and the generic `∧/∨/≐/rel-core` lemmas are shared; `Functorial.Forcing.⊩-lift` is by induction over `HFm sig fr n` with evidence `FEv` (`cohᶠ`, or `heyᶠ ext` for the `⇒`/`∀` cases). `Functorial.Coherent.liftModels` lifts models of any coherent theory along any coherent functor (`CommRingLift.CommRingT-lift`); `Functorial.Heyting.liftModels` does the Heyting case (`OrderedFieldLift.OrderedFieldT-lift`).
- *Implementation notes.* Argument order matters for computation: `fmᶠ′` matches the formula before the evidence, so `fmᶠ ev φ` unfolds at a concrete connective whatever `ev` is (matching `ev` first leaves it stuck at a neutral `ev`). Module parameters cannot be refined by matching on a constructor index, so every recursion over `HFm` is generalised over `fr` and `ev` (`fmᶠ`, `fmᶠ-pull`, `⊩-lift`). Agda 2.7.0.1 crashes (`__IMPOSSIBLE__` in `Substitute`) when a record `Model` with a module-parameter-dependent type re-exports `Carrier`/`op` by `open Struct struct public`; the accessors are written `Carrier (struct M)`, `op (struct M)` instead.
- *Deferred.* Geometric theories (infinitary `∨`/`∃`) and multi-sorted signatures. The reason: preserving the reals along `f*` needs ℕ/ℚ-sorted `∃` (quantification over a second sort), not infinitary disjunction, so a one-sorted geometric layer would not capture the use case. Revisit with multi-sorted signatures if needed.

OrderedFieldT over coherent categories (2026-12-21; same branch). Gap closed: production's `OrderedField` lives in any regular extensive category (its `_≤_` is the stage-wise refutation `refute : ∀ g → y ∘ g < x ∘ g → IsInitial Δ`), but the pilot's `OrderedFieldT` was Heyting, so `OrderedFields≃Models` needed `HeytingSubobjects`. Now it needs `regular` and `extensive` only.
- *Design.* `Syntax.NTheory`: a coherent theory whose axioms are sequents `ant ∧ ¬n₁ ∧ … ∧ ¬nₖ ⊢ cons` with `ant`, `nᵢ`, `cons` coherent (`antⁿ`, `negⁿ : List`, `consⁿ`). `coh→N` embeds `HTheory coh`; `N→heyT : NTheory → HTheory hey` is the Heyting reading (`negs→hey`; with no negative hypotheses the antecedent is exactly `coh→hey ant`). `Negative` (parameters regular, extensive) gives satisfaction without Heyting subobjects: at every stage and environment `ρ`, `⟦ρ⟧ ⊩ ⟦ant⟧` and `Negs S ρ ns` (each `Refute (λ k → ⟦ρ⟧ ∘ k ⊩ ⟦χ⟧)`, `Internal.Local.Refute`) give `⟦ρ⟧ ⊩ ⟦cons⟧` (`Satisfies`). Models are `NModel T`; homomorphisms `NModel⇒` are those of the underlying structures (no ¬-preservation asked); `NModels T` is the category; `KSat`/`fromKripke`/`satisfiesₖ` give the Kripke form used to write and use axioms; `refute-K⇒F`/`refute-F⇒K` convert a refutation between the `_⊨_` and subobject forms (generic in `χ`, so only used at a concrete atom). The Kripke hypotheses are per axiom (`KSatAx`), not a type quantified over axioms, because the universe levels of `_⊨_` depend on the formula (a quantification over axioms lands in `Setω`).
- *Agreement with Heyting.* `Negative.Heyting` (adds `H`): `⊨-¬` says the Kripke reading of `¬ₕ χ` for coherent `χ` is `Refute` (this is `⊩-¬` unfolded, so it is proved directly), `⊨-negs` the whole antecedent; `toHey`/`fromHey` and `⇑ᴺ`/`⇓ᴺ` are the identity on structures and arrows; `NModels≃Models T : StrongEquivalence (NModels T) (Models (N→heyT T))` with identity components. Round-trip identities are typed at `Functor.F₀ (⇑ᴺ ∘F ⇓ᴺ)`, as in Wrappers.
- *Ordered fields.* `OrderedFieldN : NTheory` (only `f-≤-antisym` has negative hypotheses, `¬(y<x)`, `¬(x<y)`); `OrderedFieldT = N→heyT OrderedFieldN` is now derived, and equal to the old statement on all other axioms. `Wrappers` (parameters regular, extensive): `OrderedFields≃Models : StrongEquivalence OrderedFields (NModels OrderedFieldN)`; `≤-antisym` uses `_≤_.refute` through `refute-K⇒F`/`refute-F⇒K`. `WrappersHeyting` (adds `H`): `OrderedFields≃HeytingModels` (composition with `NModels≃Models`, derived, not duplicated) and the `CommRingT⁺ ⇛ OrderedFieldT` morphism with derived `distribʳ`.
- *Lifting.* Along `HeytingF`: `Examples.OrderedFieldLift.OrderedFieldT-lift` (Heyting models, unchanged) and new `OrderedFieldNLift.OrderedFieldN-lift` (= `⇓ᴺ ∘F OrderedFieldT-lift ∘F ⇑ᴺ`). Along `CoherentF`: only the negation-free `CommRingT` lift is provided. A lifting of `NModel`s along a coherent functor is not claimed: `Refute` is `IsInitial` at all later stages, which a coherent functor need not reflect (it need not preserve `¬`), and the axiom `¬(y<x) ∧ ¬(x<y) ⊢ x = y` genuinely uses it; nothing is proved either way. If wanted, the natural sufficient condition is a coherent functor that is conservative on initial objects (`F x` initial implies `x` initial) and preserves strict initial objects.
- *Benchmarks (cold, `-M2G -c -s`).* Syntax 181 LOC 0.8 s / 58 MB; Semantics/Core 300, 3.8 s / 288 MB; Semantics 216, 3.4 s / 243 MB; Embedding 124, 4.0 s / 273 MB; HeytingFunctor 150, 7.2 s / 424 MB; Functorial/Terms 269, 4.8 s / 320 MB; Functorial/Forcing 352, 26.7 s / 395 MB; Functorial 159, 4.3 s / 321 MB; **Negative** 158, 3.1 s / 263 MB; **Negative/Heyting** 173, 3.4 s / 235 MB; Examples 384, 7.1 s / 286 MB; **Wrappers** 371, 6.4 s / 398 MB; **WrappersHeyting** 64, 4.0 s / 261 MB. Performance note: `NModel⇒` must be a record, not a synonym for `Model⇒ (bare …)` (as a synonym, `FromModels` took 33 s unifying `NModel⇒ ?M ?N` through `struct ?M`); the `Bare`-theory `Model⇒` is reused only inside `id⇒ᴺ`/`_∘⇒ᴺ_`.

*Recommendation (updated 2026-12-21):* the production `CommutativeRing` / `OrderedField` records stay as they are (downstream proofs keep their direct API; do **not** convert them, and do not use `.irrelevant` on core algebraic law fields). The Heyting/coherent framework (`Pilot/Heyting/*`, indexed by `Categories.Object.Algebra.Pilot`, wired into `Everything.Categorical`) is now a mature companion: Formula-based semantics reusing `Internal.Formula` (no bespoke soundness), one syntax over the `coh`/`hey` fragments plus coherent theories with negative hypotheses (`NTheory`, read by `Refute`, so no Heyting subobjects), semantic theory morphisms, `OrderedFields≃Models : StrongEquivalence OrderedFields (NModels OrderedFieldN)` over any regular extensive category (a genuine equivalence with identity components, no `refl` round-trips, no Heyting requirement; `WrappersHeyting` adds the Heyting-category reading), and lifting of models along `HeytingF` (`OrderedFieldT-lift`, `OrderedFieldN-lift`) and along `CoherentF` for negation-free theories (`CommRingT-lift`). Open: lifting `NModel`s along a merely coherent functor (needs `F` to reflect/preserve initial objects; not proved either way). Adopt it where generic theory-level constructions (`Models T`, `forget`, `liftModels`) or new algebraic/relational theories are needed; promotion out of `Pilot/` is a separate decision (see the payoff test below, if recorded).

**M22 – Split out internal logic library** (proposed 2026-12-21; later milestone, see `LogiSplit.md`).
Extract the general `Categories.Internal.*` infrastructure (and optionally the generic core of the M21 `Pilot/Heyting/` framework, excluding `OrderedField` wrappers/examples) into a separate `--without-K --safe` Agda library depending only on `standard-library-2.3` and `agda-categories`, with `agda-reals` depending on it. Only two repo-local dependencies exist outside `Categories.Internal.*`: `NaturalNumbers.Recursion` (used by `Induction`) and `NaturalNumbers.Arithmetic` (used by `Tutorial`).
- *Done when* the open decisions in `LogiSplit.md` §5 are settled, both libraries pass `make layout` and `make check` under `--without-K --safe` and `+RTS -M2G -c -RTS`, and no domain objects (`OrderedField`, `CommutativeRing`, `Reals.*`, `Data.Real.*`) are imported by the extracted library.
*Status: **phase 1 done** (2026-12-21): all the logic is one self-contained hierarchy inside this
repository. `NaturalNumbers.{Recursion,Arithmetic}` are now `Categories.Internal.NaturalNumbers.*`,
and the generic M21 framework is `Categories.Internal.Theory.*` (`Examples` and the ordered-field
wrappers stay in `Pilot/Heyting/`). `make layout` fails if `Categories.Internal` imports anything
else from this library; `make layout` and `make check` pass.*
*Status: **phase 2 revised** (2026-12-22): the logic keeps its own folder,
`agda-internal-logic/`, but is part of the `agda-reals` library, so nothing extra has to be
registered. `make layout` fails if it imports anything from `src/`. (It was briefly a separate
library, `8775bd2`.)*
*Status: **phase 3 done** (2026-12-24): the repository `agda-logic`, used here as the submodule
`lib/agda-logic` at a pinned commit; see `LogiSplit.md`. `Tutorial.md`, `Logic.md` and `LogicDSL.md` moved
with it, except `Logic.md` §6, now `LogicUse.md`.*

**M23 – Lighter proofs in the internal language** (2026-12-21/23; see `LogicDSL.md`).
Question: can proofs about objects in a category read like ordinary Agda proofs?
- *In `src`:* `do`-notation over `Formula`, one level per amount of structure
  (`Categories.Internal.Do.{Base,Regular,Coherent,Heyting,Induction}`), and its order lemmas
  `Categories.Object.OrderedField.Do`. No existing proof was migrated.
- *In `src` since 2026-12-22 (`Categories.Internal.Proof.*`; prototypes `ProofLang`, `Rules` in
  `_scratch/LogicDSL/`):* a proof syntax with one soundness theorem
  (`ProofLang`), and on top of it `Rules`: lemmas applied to terms like functions inside a
  `do`-block, statements with named variables, `casesⁿ` for case splits. All of
  `Properties/Density` and the upper half of `IsMax` are ported (`DensityRules`, `MaxRules`),
  within the 1 min / 2 GB budget.
- *Findings:* proofs read step by step, but modules are not shorter (Density's logic: 171 lines
  against 95); contexts must never be computed from earlier conclusions (checking time grows
  exponentially); passing values as terms over the environment removes restriction equations
  without a tactic; errors are reported at the right place, and since 2026-12-22 show the formulas as written
  (`LogicDSL.md` §13).
- *Ruled out:* witnesses as values defined on their own covers (`GermCheck.agda`).
- *Named variables* (`Categories.Internal.Proof.Named`, `LogicDSL.md` §14): a front end with
  ordinary binders. First used for four proofs in `Reals/Properties/Sum` and `SumLaws`.
*Status: **core and named front end promoted** (2026-12-22). Migrate further where a proof becomes
clearly more legible and stays within budget; length alone does not decide (the user, 2026-12-22).
Since 2026-12-23 a file is migrated when it is altered in a nontrivial way; `Sum`, `SumLaws`,
`ProductCut`, `ProductDistrib` and `ProductLocated` are done.*

*Improvements made before migrating more* (2026-12-23, `LogicDSL.md` §15), in `Proof.Named`,
`OrderedField.Ring`, `Sum` and `SumLaws`:
1. *Terms found by unification:* `get L h` and `eq L`, not `get L p r s q h`.
2. *One definition per theorem:* `prove Θ statement (λ { … → do … }) qed`.
3. *Easier equations:* `congᵖ` and `pairᵖ` as evidence; ring equations stated once and proved by
   the ring solver (`ring 3 (λ r a s → … := …) solved`).
4. *Conjunctions taken apart by matching:* `(r , r∈ , s-r∈) ← find …`; `parts` for other evidence.

*Adopted* (2026-12-23, `LogicDSL.md` §16): `get` takes one argument
per premise, separated by `_&_` in the statement, and binds its conclusion taken apart. `find`,
`parts` and `_,,_` are gone. Items 5 and 6 use this form.

*Next, in order:*
5. Two trials, since all evidence before them was from sums of cuts.
   *`Properties/ProductCut`:* done, then migrated (item 6).
   *A small one in a category with no numbers:* done on 2026-12-23 (now agda-logic's `examples/`,
   `LogicDSL.md` §17). Relations, images and a case split; `Proof.Named` worked unchanged. Clearly
   more legible where covers and restrictions disappear, not for a plain lattice law. Missing:
   lemmas for membership in `∧ₛ`, `∨ₛ`, `f ^*` and `∃ₛ f`.
6. *`Properties/ProductCut`:* migrated on 2026-12-23. Inhabited, rounded, disjoint and the common
   point of two intervals are proved in the language; every exported name and type is unchanged
   (compared with the old file by `refl`), and its importers did not change. Times in
   `LogicDSL.md` §16.
   *`Properties/ProductDistrib` and `ProductLocated`:* migrated on 2026-12-23.
   Every exported name and type is unchanged (compared by `refl`), and `ProductPoints`, which uses
   `Inner.aboveL`, did not change. Both check faster than before. `Box-later`, `Box-resp`, `Below-later`,
   `Above-later` and `box-at`, unused since then, are deleted.
   *Automatic opaque marking:* tested on 2026-12-23, not possible with `Lemma` as it is, and not
   needed: a fact's proof has to be a named lemma, not an opaque one (`LogicDSL.md` §17).
   *When next altered, if they read well and stay within budget:* the other `Product*` files, and
   `OrderedField.Rules` and `MaxUpper` to `Proof.Named`, so that there is one style.
7. Only when a proof needs them: ≤ and negation, rules for induction, ⇒ and ∀.

**Possible improvement: a naturality tactic** (not scheduled; the user's decision of 2026-12-21 is
to avoid it for now). It was not needed in the M23 prototypes, where restriction is definitional;
it would still help element-level code and `do`-notation proofs that restrict compound values.

**Unattended-run rules (M16, M17; the user's decisions of 2026-12-12).**
- Commit and push to `main` after each stage that passes `make check` and `make layout`.
  A stage that fails is left uncommitted, with a written report.
- If `Everything` exceeds 2 GiB, split the aggregate check into two modules: an
  abstract-layer aggregate and the categorical rest. Keep the 2 GB rule for every module;
  only the Makefile and index modules change.
- Types first; no postulates, holes, `rewrite` or instance arguments. A law that proves
  much harder than planned is recorded as deferred, not weakened.
Performance: internal proofs check far more slowly than their abstract counterparts (seconds
against tens of seconds; see Performance.md), so plan for several modules per item.

**M29 – Approximation and Cauchy's functional equation** (2026-12-25, a request from `qbs`; the
first part moved from `agda-nn`, where it was proved).
- Lemmas staged there went into `Field/{Properties,Lattice,Abs}`, `Lattice/Properties`,
  `Order/Properties` and `Series/Base` under their names. To make room, `Series/{Convergence,Ratio}`
  hide the new `Series.Base.δ` and `Series/Product` hides `Field.Properties.x-y≤x`.
- `Continuity/Box`: `IsUniformlyContinuousᴮ`, and `uc⇒ucᴮ`, `ucᴮ⇒uc` for d = 1.
- `Approximation/Bernstein`: `bernstein` on [0, 1]ᵈ and `bernstein-box` (Bernstein 1912);
  `Bernstein/Coefficients`: `coeff`, `S-coeff`, `polynomial-approximation`.
- `Continuity/Additive`: `additive⇒linear₁`, `additive⇒linear` (Cauchy's equation on a box).
- Added on 2026-12-26, a second request from `qbs` (its plan 07, item 86): `Exp/Cosh`, `cosh-square`,
  cosh² x ≤ exp (x²) for a natural exponential on an Archimedean field. Its order lemmas `≤-diff`,
  `0≤*`, `≤-*ˡ` and `≤-*` belong in `Field/Properties`; they wait for the next change there, which
  rechecks most of the library.
- `qbs` relies on three properties of `Data.Real.Abstract`, to be kept, and announced before
  one changes: a carrier at any universe level with a setoid equality; imports of the standard
  library only (neither `agda-categories` nor `agda-logic`); no particular type of rationals.

## 6. Risks and open questions

- **Proof style for sequences.** `Categories.Object.Reals.Analysis.Seq` (Logic.md §4, "Sequences as
  evaluators") is the preferred way to write new inductions on n over arithmetic
  summands and families needing `-at` lemmas; trials gave 32–42% shorter proofs there.
  Point algebra and estimates stay morphism-level. Existing proofs are not migrated,
  except opportunistically when a module is being changed anyway.
- **Internal logic effort.** M2 is the bulk of the categorical work, since agda-categories
  has no internal language. Keeping formulas shallow (Kripke–Joyal over generalised
  elements) keeps it tractable; a deep-embedded internal type theory is out of scope.
- **Universe levels.** `Setoids o ℓ` is not a topos without raising levels, so the
  Dedekind construction is not instantiated in `Setoids`; a topos instance (e.g.
  presheaves) would be needed to exercise M7 concretely. For the internal universal-property
  characterisation (no universe jump inside `𝒞`), see M20 and `Universal.agda`.
- **Performance.** agda-categories proofs are slow to check; keep modules small (see
  Performance.md); `--lossy-unification` is not used.
- **Choice of minimal ambient structure.** The specification and M5–M6 use regular +
  extensive + PNNO; M7 adds Heyting subobjects and a power object of ℚ; a weaker setting (arithmetic universe) would need ∀ restated.
- **Reals objects: which categories have them** (added 2026-12-18). In a topos with an NNO,
  both Dedekind reals (power objects) and Cauchy reals (exponentials and quotients) exist,
  and NNO implies PNNO (Elephant D4.7); they can differ. For a pretopos with a PNNO
  existence is not automatic, because the constructions need exponential- or power-like
  structure. The specification only *states* the axioms in regular extensive categories
  with a PNNO and asserts no existence there. Not checked against the sources.
- **Topos versus pretopos for the logic** (added 2026-12-18). Every topos is a pretopos,
  and every pretopos is regular and extensive. Pretoposes add effective quotients but not
  ∀ or ⇒, which need locally cartesian closed structure (today's `HeytingSubobjects`
  parameter). In a topos `Sub X` is Heyting and Ω exists, so `H` would stop being a
  parameter and cuts could be maps into Ω. The cost is that the spec would no longer apply
  to regular extensive categories that are not toposes. Open: is that coverage wanted?
- **Upstreaming.** `Categories.Internal.*`, ring objects, the Setoids NNO are natural
  contributions back to agda-categories; the M1 reals to stdlib.
- **Models.** The Dedekind construction has no model here (M25), and nothing shows that the
  reals compute: no module evaluates a Bishop real, and several proofs on the way are
  `opaque`.
- **Conventions** (from the 2026-12-05 audit, whose findings are all resolved except limits
  of products in `Bishop/Completeness`; its text is in the git history of `Audit.md`):
  - Precomposition lemmas are named `∘-op`: `op x y ∘ g ≈ op (x ∘ g) (y ∘ g)`. Examples
    are `∘-max`, `∘-quot`, `∘-num`. Names like `pt-∘` or `⟦⟧-∘` are about semantics,
    not operations, and keep their names. `if-∘` is postcomposition.
  - `OrderedField/Properties` takes the field per lemma (`≤-resp-≈ F`), since many
    modules use it for two fields at once (Images, Uniqueness, Transport). `Bounds` and
    `Lattice` build structure for one field, so they take it in the module header.
  - `Within` lives in `OrderedField/Properties` (re-exported by `Specification`), so
    `Estimates` needs no NNO.
  - `Categories.Object.Reals.Properties.*` modules take ℚ and `isRationals` only when they need them.

## 7. References

- E. Bishop & D. Bridges, *Constructive Analysis*, Grundlehren 279, Springer, 1985, ch. 2
  (regular-sequence reals; M1).
- D. S. Bridges, Constructive mathematics: a foundation for computable analysis,
  *Theoret. Comput. Sci.* 219 (1999) 95–109; D. S. Bridges & L. S. Vîță, *Techniques of
  Constructive Analysis*, Springer, 2006 (pseudo-ordered / Heyting fields; M3).
- A. S. Troelstra & D. van Dalen, *Constructivism in Mathematics* vol. 1, North-Holland,
  1988, ch. 5 (§5.5 Dedekind reals).
- P. T. Johnstone, *Sketches of an Elephant*, OUP, 2002, D4.7 (reals objects in a topos)
  and D1 (internal logic).
- S. Mac Lane & I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, VI.8.
- The Univalent Foundations Program, *Homotopy Type Theory* (the HoTT book), 2013, ch. 11:
  Def. 11.2.1 (cuts), §11.2.1 (operations, incl. the product of cuts via the four corners),
  Def. 11.2.7 (ordered field axioms), §11.2.2–11.2.3 (Dedekind reals are Cauchy and
  Dedekind complete, terminal among Archimedean ordered fields), §11.3–11.4 (Cauchy
  reals; comparison with the Dedekind reals).
- C. J. Mulvey, Intuitionistic algebra and representations of rings, *Mem. AMS* 148
  (1974); L. N. Stout, Topological properties of the real numbers object in a topos,
  *Cahiers Top. Géom. Diff.* 17 (1976); M. P. Fourman & J. M. E. Hyland, Sheaf models
  for analysis, LNM 753 (1979) (reals in sheaf toposes).
- R. S. Lubarsky, On the Cauchy completeness of the constructive Cauchy reals, *MLQ* 53
  (2007) 396–414; R. S. Lubarsky & M. Rathjen, On the constructive Dedekind reals,
  *Logic and Analysis* 1 (2008) 131–152 (Cauchy ≠ Dedekind without choice).
- R. Paré, Colimits in topoi, *Bull. AMS* 80 (1974) 556–561 (finite colimits in a topos).
- F. Borceux, *Handbook of Categorical Algebra* vol. 2, CUP, 1994 (regular categories,
  ch. 2); A. Carboni, S. Lack & R. F. C. Walters, Introduction to extensive and
  distributive categories, *JPAA* 84 (1993) 145–158; L. Román, Cartesian categories with
  natural numbers object, *JPAA* 58 (1989) 267–278 (parametrised NNOs); J. Lambek &
  P. J. Scott, *Introduction to Higher Order Categorical Logic*, CUP, 1986 (NNOs,
  Kripke–Joyal semantics).
- The inverse of a positive cut (L⁻¹ = {q | ∃ u ∈ U. q u < 1}, U⁻¹ = {q | ∃ l ∈ L. 0 < l ∧ 1 < q l}) is folklore; see
  Troelstra–van Dalen §5.5 and the HoTT book §11.2.1.
- Lean `mathlib` and Coq `CoRN` for proof engineering patterns.
