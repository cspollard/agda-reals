# Comprehensive Codebase Audit: `agda-reals`

**Scope & Coverage:** Full read-only audit of all **95 `.agda` source files** in `src/` and all **4 documentation files** (`README.md`, `Logic.md`, `PLAN.md`, `Performance.md`).

---

## 1. Executive Summary

`agda-reals` is a highly disciplined, mathematically rigorous Agda codebase. Every module checks under `--without-K --safe`, typechecking performance is carefully engineered (and well-documented in [Performance.md](file:///Users/cspollard/Math/agda-reals/Performance.md)), and the separation between universal-property specifications, concrete constructions (Bishop reals in `Setoids`, Dedekind reals in a Heyting category with `PowerObject`), and constructive analysis is architecturally sound.

Status (2026-12-05): the cross-module duplicates (old §2.1), the missing index modules and
the documentation gaps (old §3) are resolved: shared ordered-field helpers live in
`OrderedField/Properties`, `⊩-⁂` in `Categories.Internal.Logic`, covers reuse `Image` and
`RegularEpi⇒Epi`, and `Everything` goes through index modules for each subsystem. What
remains is API consistency (§2) and missing convenience lemmas (§3).

---

## 2. Cross-Cutting Findings

### 2.1 API Consistency
**Status (2026-12-05): done.** Precomposition lemmas renamed to `∘-op`: `∘-max`, `∘-min`, `∘-∣∣`, `∘-quot`, `∘-rem`, `∘-euclid`, `∘-num`, `∘-den`, `∘-+1`. `Within` moved to `OrderedField/Properties`, and `Estimates` no longer takes `pnno`. Kept as intended: `OrderedField/Properties` takes `F` per lemma, since modules such as Images, Uniqueness and Transport use it for two fields. The 3- vs 5-parameter split in `Categories.Object.Reals.Properties` reflects which modules need ℚ. See PLAN §6.

- **Inconsistent module parameterization**:
  - `OrderedField/Properties.agda` takes `F` per-definition (`module _ (F : OrderedField)`), whereas `Bounds.agda` and `Lattice.agda` take `F` at the module header.
  - `Categories.Object.Reals.Properties.*` splits between 3-parameter (`regular, extensive, pnno`) and 5-parameter (`regular, extensive, pnno, ℚ, isRationals`) modules.
  - `Estimates.agda` takes `pnno` only because `Within` is under `pnno` in `Specification.agda`.
- **Name clashes & conventions**:
  - Precomposition naturality alternates between `∘-op` (`CommutativeRing`, `Arithmetic`, `Boolean`) and `op-∘` (`Division`, `Lattice`).

---

## 3. Subsystem Findings & Missing Lemmas

### 3.1 `Categories.Internal` (13 files)
**Status (2026-12-05): done**, except making `⊨-∃-intro`'s formula implicit: `_⊨_` computes on the formula, so it cannot be inferred at the call sites (a comment says so). `pullback-cover` returns the record `PulledBack`; `initial-from-map` wraps `strict`; `⊥ₛ`'s mono proof is an opaque `¡-mono` (this cut `^*-¬` from 20 s to 0.4 s).

- **Simplicity & Ergonomics**:
  - Make `pullback` in [Cover.agda](file:///Users/cspollard/Math/agda-reals/agda-internal-logic/src/Categories/Internal/Cover.agda#L100) `opaque` (matching `Subobject/Lattice.agda`) and wrap `pullback-cover`'s 3-tuple return type in a small record.
  - Deduplicate `ImS`/`AllS`/`restrictₛ` in [Instance/Setoids.agda](file:///Users/cspollard/Math/agda-reals/agda-internal-logic/src/Categories/Internal/Instance/Setoids.agda#L109-L249) into a shared `restrictSub`, and define `∈-⊥` via `initial⇒empty`.
  - Define `Term.⟦_⟧` in terms of `⟦_⟧⟨_⟩` ([Term.agda](file:///Users/cspollard/Math/agda-reals/agda-internal-logic/src/Categories/Internal/Term.agda#L59-L91)); share `eq′` in `Formula.sound` ([Formula.agda](file:///Users/cspollard/Math/agda-reals/agda-internal-logic/src/Categories/Internal/Formula.agda#L383-L403)).
  - Make `Formula.⊨-∃-intro`'s formula argument implicit, and expose `env-∘`, `⟦⟧ᵉ-cong`, `wkᵗ`.
- **Missing Lemmas**:
  - `Subobject/Base`: `≅ₛ-refl`/`sym`/`trans`/`isEquivalence`, `⊩-≅`, `⊩-witness-unique`.
  - `Subobject/Lattice`: `∃-mono`, `∃-id`, `∃-∘`, `^*-cong`, `∃-cong`, `^*-resp-≈`, `∃-resp-≈`, `initial-from-map`.
  - `Subobject/Heyting`: `⊩-⇨-now`, `⊩-∀-now`, `^*-¬`, `∀-id`, `∀-∘`, `∀-cong`.
  - `Local`: `Locally-Stable`, `Refute-Stable`, `zipᴸ`/`bothᴸ`, `mapᴿ`, `initial⇒Refute`, `≈-Stable`.
  - `Formula`: `⊨-initial`, `⊨-∨₁`/`⊨-∨₂`, `≈ᵉ-refl`/`trans`, `∘ᵉ-cong`, `⟪⟫-βᵉ`.
  - `Induction`: `N-ind-⊩₀` (parameterless) and `N-ind-⊨` (formula-level induction).
  - `PowerObject`: `ext-⇔`, `∈-resp`, `∈-stable`.

### 3.2 `Categories.Object` (18 files)
**Status (2026-12-05): done.** `·-nonneg` is `0≤-·`; `·-monoˡ/ʳ-≤`, `0≤-·`, `0≤-half` now live in `OrderedField/Properties` (Estimates re-exports them). ℚ's `inv-neg`/`inv-·`/`inv-inv` need `# 0#` (false at 0, as `invQ 0 = 1`); they and `maxQ` are in the new `Rationals/Properties`, `maxQ` via a generic `max-by` (the direct proof took over 3 minutes). Skipped: rewriting Order's `ν`/`cases` with the new `by-cases₀` (churn only).

- **Simplicity & Ergonomics**:
  - Deduplicate `elim!`, `intro-η`/`η-id`, `pushˡ′`, `glue-≈`/`cover-≈`, `q₁`/`q₂` (in `Integers.agda`), and `gf`/`cancel` (in `Rationals/Ordered.agda`).
  - Provide morphism-level `N-cases` / `by-cases₀` in `NaturalNumbers/Order.agda` to avoid `A = ⊤` + `identityʳ` boilerplate.
- **Missing Lemmas**:
  - `Boolean`: `not-true`, `not-false`, `not-involutive`, `∘-not`, `⊩-not`.
  - `NaturalNumbers`: `suc-cong`, `pred-cong`, `<-resp-≈`, `<-asym`, `0<suc`, `n≤0⇒n≈0`, `∘-≤?`/`∘-<?`/`∘-≟`.
  - `Integers`: **`≤-trans`** (currently missing!), `+-mono-≤`, `neg-<`/`neg-≤`, `<⇒0<-`, `≤⇒0≤-`, `nonneg-·`, `·-mono-≤` for `0# ≤ c`, `#-irrefl`/`sym`/`stable`/`resp-≈`/`tight`, `abs-neg`/`abs-·`, `sgn-sq`.
  - `OrderedField/Properties`: `·-nonneg` (`·-monoʳ-≤`/`·-monoˡ-≤` exist in `Analysis/Estimates`; could move down), `·-monoˡ-<`, `·-cancel-*`, `inv-neg`, `inv-antimono-<`, `+-cancelˡ-<`, `+-cancel-≤`.
  - `OrderedField/Lattice`: remaining `min-*` suite (`min-unique`, `min-comm`, `min-assoc`, `min-idem`, `min-mono-≤`, `min-+`, `min≤max`, `min+max`), `max-·-nonneg`, **`∣∣-·`**, `∣1∣`, `reverse-triangle`, `dist-refl`/`∘`/`cong`/`nonneg`/`pos`.
  - `Rationals`: `invQ-cong`/`inv-neg`/`inv-·`/`inv-inv`, `maxQ : Max`, `hom-≤`, `hom-OrderedField⇒`.

### 3.3 `Data.Real.Bishop`, `Data.Real.Rational`, & `Data.Real.Algebra.Solver.Ring` (13 files)
**Status (2026-12-05): done**, with new modules `Bishop/Properties/Monotone` and `Bishop/Properties/Lattice`. `≤-Reasoning` handles strict steps, so there is no separate `<-Reasoning`. `RingSolver` needed nothing. Still open: product limits (`limit-*`) in `Completeness`, which need bounds on the sequences.

- **Simplicity & Ergonomics**:
  - Remove/alias duplicate `*-pos` vs `0<-*` in [Bishop/Properties/Order.agda](file:///Users/cspollard/Math/agda-reals/src/Data/Real/Bishop/Properties/Order.agda#L302-L412); simplify `away-bound` via `pos-bound` in [Rational.agda](file:///Users/cspollard/Math/agda-reals/src/Data/Real/Rational.agda#L381-L391); extract shared `spread-close` from `eventuallyClose⇒≃` and `≤-antisym`.
  - Move `≤-respˡ-≃`/`≤-respʳ-≃` from `Properties/Abs.agda` to `Properties/Order.agda`, and `sub-add` (from `Properties/Field.agda`)/`neg-sub` to `Properties/Ring.agda`.
  - Unify `/1-*` names in `Data.Real.Rational` to `ℕ→ℚ-*` and export `fromℚ-+-homo`, `fromℚ--‿homo`, `fromℚ-0`, `fromℚ-1` standalone.
- **Missing Lemmas**:
  - `Field`: `_/_` (division), `inv-inverseˡ`, `0<-inv`, `inv<0`, `inv-1`, `inv-involutive`, `inv-*`, `inv-neg`, `#-*-cancel`.
  - `Order`: `+-monoʳ-<`, `+-mono-<`, `+-mono-≤`, `+-cancel-*`, `neg-antimono-<`/`≤`, `*-mono-<-pos`, `*-mono-≤-nonNeg`, `0≤⇒nonNegative`, `#-resp-≃`, bundled `≤-preorder`/`≤-poset`/`<-strictPartialOrder`/`#-apartnessRelation`, and `≤-Reasoning`/`<-Reasoning`.
  - `Order`/`Abs` (`_⊔_`, `_⊓_`, `∣_∣`): `⊔`/`⊓` lattice laws (currently **zero** order lemmas exist for `_⊔_`/`_⊓_`!), `0≤∣∣`, `∣-x∣≃∣x∣`, `∣x+y∣≤∣x∣+∣y∣` (real-valued), `∣x*y∣≃∣x∣*∣y∣`, `∣x∣≃x⊔-x`, `0<∣x∣⇔x#0`.
  - `Rational` & `Completeness`: `fromℕ` laws, `ConvergesTo-resp-≃`, limit arithmetic.

### 3.4 `Reals.Instance.Setoids` & `Categories.Object.Reals.Specification` (6 files)
**Status (2026-12-05): done.**

- **Simplicity & Ergonomics**:
  - Clean unused imports in [Specification.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/Reals/Specification.agda#L56-L81), [Setoids/OrderedField.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Instance/Setoids/OrderedField.agda#L44), and [Setoids/Cauchy.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Instance/Setoids/Cauchy.agda#L33-L53) (also drop unused `≤-≃ʳ` at L198).

### 3.5 `Categories.Object.Reals.Construction.Dedekind` (14 files)
**Status (2026-12-05): done.** Addition, Multiplication and Negation no longer import Rational. `⌜⌝-#` is in `Apart` (where ℝᴰ's `#` lives) rather than `Rational`; `⌜⌝-reflect-≤` was added as well.

- **Simplicity & Ergonomics**:
  - Move `lower-resp`, `upper-resp`, `lower-∘`, `upper-∘`, `ℝᴰ-ext`, `make`, `lower-make`, `upper-make` from `Rational.agda` to `Cut.agda` (breaking unnecessary `Addition`/`Multiplication` → `Rational` dependencies).
  - Move `<-stable` and `between-at` from `Positive.agda` to `Order.agda`; move `0<1ᴰ` out of `Negation.agda`.
  - Remove duplicate `refl⇔`/`≅id` in [Ring.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/Reals/Construction/Dedekind/Ring.agda#L108-L130) and add `Lo-resp`/`Up-resp` in `Cut.agda`.
- **Missing Lemmas / Exports**:
  - Make `⌜⌝-spec` public in [Reals.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/Reals/Construction/Dedekind/Reals.agda#L69-L70) and `·ᴰ-identityʳ` public in `Ring.agda` / `CommRing.agda` (L173–174).
  - Add `⌜⌝-inj`, `⌜⌝-mono-≤`, `⌜⌝-#` in `Rational.agda`; `fromCut-cutOf`, `cutOf-∘` in `Cut.agda`.

### 3.6 `Categories.Object.Reals.Properties`
**Status (2026-12-05): done**, with new modules `RealCuts` (shared Max/Sup cut setup), `CutValue` and `ImageLaws`. Skipped: cut-level `x · x⁻¹ ≈ 1` (exists as `·-inv⁺` in `Dedekind/Inverse`); `Product.zeroL`/`zeroU` (follows from the ring laws; a direct cut proof would be long and redundant); dual `Inf`/`inf` (needs a lower-located dual cut; nothing uses it yet). `IsCutValue-unique` needs `IsArchimedean`.

- **Simplicity & Ergonomics**:
  - Unify `ProductShift.Generic.cong` to take plain pointwise equivalence (eliminating `≅id` adapters in `Dedekind/Ring.agda`).
  - Simplify `CutIncl.L′⊆L` and `U′⊆U` to 1-line corollaries of `cross-L` / `cross-U`.
  - Deduplicate `MaxDedekind` and `SupDedekind` shared cut-alias/roundedness helpers; clean up unused imports across ~12 files.
  - Move `Dedekind.Lₓ`/`Uₓ`/`cutₓ` out of the `DedekindReals R` block (they don't use `R`).
- **Missing Lemmas**:
  - `Cuts`: `IsCut-^*`, `IsCutValue-unique`/`resp`/`stable`.
  - `CutIncl`: one-sided `L ⊆ L′ → U′ ⊆ U` (and converse).
  - `Density`: `Dense⁻`/`density⁻` ("room below") and arbitrary-`ε` rational approximation.
  - `Images`: `image--`, `image-sub`, `image-inv`, `image-≤`, converse `image-<`.
  - `SumLaws` / `ProductLaws` / `Inverse`: `Sum-zeroʳ`, `Sum-invL′`/`U′`, `Sum-neg`, `Product.zeroL`/`zeroU`, cut-level `x · x⁻¹ ≈ 1`.
  - `SupDedekind`: `sup-unique`, `sup-global` (via `descend`), `sup-stable`, dual `Inf`/`inf`.

### 3.7 `Categories.Object.Reals.Analysis`
**Status (2026-12-05): done** (`Products.choose` returns the record `Small`).

- **Simplicity & Ergonomics**:
  - Replace the unnamed 5-tuple returned by `Products.choose` with a small record.
- **Missing Lemmas** (done 2026-12-05: `limit-bounds`, `limit-squeeze`, `limit-max`/`min`/`abs`, `rate⇒cauchy`, `regular⇒cauchy`, `cauchy-converges`, `cont-resp`, `min-cont`, `abs-cont`, `cont-converges`, `approx-ivt′`, `approx-ivt-rev`, and `SeriesLimits`: `series-+`/`scale`/`vanish`, `comparison-converges`):
  - Also done: `glueᴸ` (Local), `cont-stable`, `div-cont`, `pow-cont`, `ContinuousOn` via clamping and `recip-on` (1/x on [a, b]), `approx-ivt≤` (f a ≤ 0 ≤ f b). `cont-rate` is dropped: a `LimitRate` needs a global index morphism, which a modulus of continuity does not supply without Archimedean choice; `cont-converges` covers the use.
  - Also done: `geo-rate`/`geo-cauchy` (a local `LimitRate` and `CauchyModulus` for the geometric series, index M (k + 1) with 1/(1 − q)² < M) and the alternating series test (`Alternating`: `alt-block`, `alternating`).
  - Beyond current scope: $n$-th roots ($\sqrt{x}$), transcendental functions ($\log$, $\sin$, $\cos$), differentiation, and integration. (Update: roots, transcendental functions including `exp`/`log`/`sin`/`cos`/`erf`, and derivatives were subsequently added at the abstract setoid level under `Data.Real.Abstract`, and power series / `exp` under `Categories.Object.Reals.Analysis`; integration remains out of scope.)
