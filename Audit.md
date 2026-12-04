# Comprehensive Codebase Audit: `agda-reals`

**Scope & Coverage:** Full read-only audit of all **95 `.agda` source files** in `src/` and all **4 documentation files** (`README.md`, `Logic.md`, `PLAN.md`, `Performance.md`).

---

## 1. Executive Summary

`agda-reals` is a highly disciplined, mathematically rigorous Agda codebase. Every module checks under `--without-K --safe`, typechecking performance is carefully engineered (and well-documented in [Performance.md](file:///Users/cspollard/Math/agda-reals/Performance.md)), and the separation between universal-property specifications, concrete constructions (Bishop reals in `Setoids`, Dedekind reals in a Heyting category with `PowerObject`), and constructive analysis is architecturally sound.

The primary opportunities for improvement fall into four areas:
1. **Cross-module duplication**: Small algebraic, order, and stage-restriction lemmas (`0<1′`, `∘-diff`, `sub-add`, `neg-anti`, `⌜_⌝ℕ`/`1/[1+_]`, `⊩-⁂`, `id-regular`) are re-proved in 3–6 places instead of being exported once from `OrderedField/Properties`, `Specification`, or `Categories/Internal`.
2. **Downstream ergonomics**: `Reals.Bishop` has a clean barrel module, whereas `Reals.Analysis`, `Reals.Properties`, `Reals.Construction.Dedekind`, `Categories.Object.Algebra`, and `Categories.Object.Numbers` lack barrel re-exports. Module-parameter conventions also vary across `OrderedField/*`, `Reals.Properties/*`, and `Reals.Analysis/*`.
3. **Documentation drift**: Several module headers (`Series.agda`, `Images.agda`, `Uniqueness.agda`, `Logic.md`, `PLAN.md`) reference stale symbol names, line counts, or unimplemented lemmas.
4. **Missing downstream lemmas**: Standard conveniences (e.g., `OrderedField` `·-nonneg`/`·-mono-≤`, `Lattice` `min-*` and `∣∣-·`, `Bishop` `⊔`/`⊓` order laws and `_/_`, `Dedekind` public `⌜⌝-spec`, `Analysis` squeeze/`cont-converges`/roots/calculus) are absent or kept `private`.

---

## 2. Cross-Cutting Findings

### 2.1 Duplicated Helpers Across Layers
- **Ordered-field micro-lemmas** (already in or belonging in [OrderedField/Properties.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/OrderedField/Properties.agda)):
  - `0<1′` and `<+1` are re-proved privately in [OrderedField/Naturals.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/OrderedField/Naturals.agda#L73-L125) and [Density.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Density.agda#L59-L63).
  - `≤-resp-≈`, `+-cancelʳ-<`, `+-monoʳ-≤`, `+-monoˡ-<`, `+-mono-<-<`, `neg-<` are duplicated in [Properties/Cauchy.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Cauchy.agda#L64-L72), [Properties/Images.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Images.agda#L109-L110), [Properties/Negation.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Negation.agda#L59-L63), [Properties/SumLaws.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/SumLaws.agda#L112-L116), and [OrderedField/Bounds.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/OrderedField/Bounds.agda#L465-L467).
  - `(a - b) ∘ h ≈ a ∘ h - b ∘ h` (`∘-diff` / `∘-sub` / `∘-−` / `sub-∘`) is defined **7 times** across [Density.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Density.agda#L68-L69), [Images.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Images.agda#L106-L107), [ProductLocated.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/ProductLocated.agda#L67-L68), [Sum.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Sum.agda#L71-L72), [SumLaws.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/SumLaws.agda#L95-L96), [Within.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Analysis/Within.agda#L61-L62), and [Series.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Analysis/Series.agda#L103-L104).
  - `sub-add` / `diff` / `cancelʳ` / `shift` are duplicated across `Density.agda`, `Sum.agda`, `SumLaws.agda`, `Images.agda`, and `Uniqueness.agda`.
  - `0<2` and `half` are built inside `dense` in `OrderedField/Properties.agda` and re-implemented in [Continuity.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Analysis/Continuity.agda#L193-L209) and [Inverses.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Analysis/Inverses.agda#L127-L128).
- **Naturals embedding & `1/[1+_]`**:
  - [Specification.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Specification.agda#L97-L102) defines `⌜_⌝ℕ` and `1/[1+_]`, yet `Reals.Analysis.{Bridge, Cauchy, Series, IVT}` redefine private `ι`, `r`, `1/[1+_]`, `2/[1+_]`.
  - `Bridge.agda` (`ind-≈`, L105–120) and `Series.agda` (`≈-ind`, L139–154) have identical `N`-induction-for-`≈` proofs.
- **Stage & cover helpers**:
  - `⊩-⁂` is defined identically in [Dedekind.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Dedekind.agda#L172-L178), [MaxDedekind.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/MaxDedekind.agda#L300-L306), and [SupDedekind.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/SupDedekind.agda#L327-L333).
  - `Cover.agda` (`id-regular`, `cover-epi`) duplicates `Image.agda` (`id-coequalizer`, `IsIso⇒RegularEpi`) and `Categories.Morphism.Regular.RegularEpi⇒Epi`.

### 2.2 Ergonomics & API Consistency
- **Missing barrel modules**: [Reals/Bishop.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Bishop.agda) is great, whereas:
  - `Categories.Internal`, `Categories.Object.Algebra`, and `Categories.Object.Numbers` omit newer modules (`Cover`, `Local`, `Term`, `Formula`, `Induction`, `PowerObject`, `Rationals.Ordered`).
  - `Reals.Analysis.*`, `Reals.Properties.*`, and `Reals.Construction.Dedekind.*` have no top-level barrel/facade modules, forcing downstream users to import 8–14 submodules and pass 4–7 parameters repeatedly.
- **Inconsistent module parameterization**:
  - `OrderedField/Properties.agda` takes `F` per-definition (`module _ (F : OrderedField)`), whereas `Bounds.agda` and `Lattice.agda` take `F` at the module header.
  - `Reals.Properties.*` splits between 3-parameter (`regular, extensive, pnno`) and 5-parameter (`regular, extensive, pnno, ℚ, isRationals`) modules.
  - `Estimates.agda` takes `pnno` only because `Within` is under `pnno` in `Specification.agda`.
- **Name clashes & conventions**:
  - Precomposition naturality alternates between `∘-op` (`CommutativeRing`, `Arithmetic`, `Boolean`) and `op-∘` (`Division`, `Lattice`).

---

## 3. Documentation Accuracy & Gaps

| File | Finding |
|---|---|
| [Logic.md](file:///Users/cspollard/Math/agda-reals/Logic.md) | Mentions non-existent `densityᴸ` (L114, L180), stale `unpackᴸ` in `rL→` (L111), and omits `Image`, `PowerObject`, `Instance.Setoids`, `Internal.agda` in §5. |
| [PLAN.md](file:///Users/cspollard/Math/agda-reals/PLAN.md) | Claims `--lossy-unification` is used (L100, L657; 0 occurrences in `src/`). |
| [Performance.md](file:///Users/cspollard/Math/agda-reals/Performance.md) | Lacks M6 `Setoids/Ring.agda` `opaque` note and M9 `MaxDedekind` note. |
| [Series.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Analysis/Series.agda#L13) | Header cites `tail-dom`; actual exported lemma is `block-dom` (L249). |
| [Images.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Images.agda#L12-L13) | Header says Cauchy images are in `Uniqueness.agda`; they are in `Cauchy.agda` (`fromCauchy`). |
| [Cauchy.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Cauchy.agda#L3-L13) | Header omits `dedekind⇒cauchy` (L280–578). |
| [Uniqueness.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Properties/Uniqueness.agda#L18) | Header claims `compare` is "an iso exactly when ℝᴰ is a CauchyReals", but no `compare-iso` is proved. |
| [OrderedField/Naturals.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/OrderedField/Naturals.agda#L3-L6) | Header omits `near-ℕ` (L109–225, over half the file). |
| [Dedekind/Field.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Construction/Dedekind/Field.agda#L6-L8) | L79–80 has a dangling section comment. |
| [Categories/Internal.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Internal.agda#L4-L16) | Omits `Cover`, `Local`, `Term`, `Formula`, `Induction`, `PowerObject`. |

---

## 4. Subsystem Findings & Missing Lemmas

### 4.1 `Categories.Internal` (13 files)
- **Simplicity & Ergonomics**:
  - Make `pullback` in [Cover.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Internal/Cover.agda#L100) `opaque` (matching `Subobject/Lattice.agda`) and wrap `pullback-cover`'s 3-tuple return type in a small record.
  - Deduplicate `ImS`/`AllS`/`restrictₛ` in [Instance/Setoids.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Internal/Instance/Setoids.agda#L109-L249) into a shared `restrictSub`, and define `∈-⊥` via `initial⇒empty`.
  - Define `Term.⟦_⟧` in terms of `⟦_⟧⟨_⟩` ([Term.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Internal/Term.agda#L59-L91)); share `eq′` in `Formula.sound` ([Formula.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Internal/Formula.agda#L383-L403)).
  - Make `Formula.⊨-∃-intro`'s formula argument implicit, and expose `env-∘`, `⟦⟧ᵉ-cong`, `wkᵗ`.
- **Missing Lemmas**:
  - `Subobject/Base`: `≅ₛ-refl`/`sym`/`trans`/`isEquivalence`, `⊩-≅`, `⊩-witness-unique`.
  - `Subobject/Lattice`: `∃-mono`, `∃-id`, `∃-∘`, `^*-cong`, `∃-cong`, `^*-resp-≈`, `∃-resp-≈`, `initial-from-map`.
  - `Subobject/Heyting`: `⊩-⇨-now`, `⊩-∀-now`, `^*-¬`, `∀-id`, `∀-∘`, `∀-cong`.
  - `Local`: `Locally-Stable`, `Refute-Stable`, `zipᴸ`/`bothᴸ`, `mapᴿ`, `initial⇒Refute`, `≈-Stable`.
  - `Formula`: `⊨-initial`, `⊨-∨₁`/`⊨-∨₂`, `≈ᵉ-refl`/`trans`, `∘ᵉ-cong`, `⟪⟫-βᵉ`.
  - `Induction`: `N-ind-⊩₀` (parameterless) and `N-ind-⊨` (formula-level induction).
  - `PowerObject`: `ext-⇔`, `∈-resp`, `∈-stable`.

### 4.2 `Categories.Object` (18 files)
- **Simplicity & Ergonomics**:
  - Deduplicate `elim!`, `intro-η`/`η-id`, `pushˡ′`, `glue-≈`/`cover-≈`, `q₁`/`q₂` (in `Integers.agda`), and `gf`/`cancel` (in `Rationals/Ordered.agda`).
  - Provide morphism-level `N-cases` / `by-cases₀` in `NaturalNumbers/Order.agda` to avoid `A = ⊤` + `identityʳ` boilerplate.
  - Export `OrderedField⇒` identity/composition (`id⇒ᶠ`, `_∘⇒ᶠ_`) from `OrderedField.agda`.
  - Fix misnamed local helper `max-∘′` inside `min-≤ˡ` ([Lattice.agda](file:///Users/cspollard/Math/agda-reals/src/Categories/Object/OrderedField/Lattice.agda#L360)).
- **Missing Lemmas**:
  - `Boolean`: `not-true`, `not-false`, `not-involutive`, `∘-not`, `⊩-not`.
  - `NaturalNumbers`: `suc-cong`, `pred-cong`, `<-resp-≈`, `<-asym`, `0<suc`, `n≤0⇒n≈0`, `∘-≤?`/`∘-<?`/`∘-≟`.
  - `Integers`: **`≤-trans`** (currently missing!), `+-mono-≤`, `neg-<`/`neg-≤`, `<⇒0<-`, `≤⇒0≤-`, `nonneg-·`, `·-mono-≤` for `0# ≤ c`, `#-irrefl`/`sym`/`stable`/`resp-≈`/`tight`, `abs-neg`/`abs-·`, `sgn-sq`.
  - `OrderedField/Properties`: `·-nonneg`, `·-monoʳ-≤`, `·-monoˡ-≤`, `·-monoˡ-<`, `·-cancel-*`, `inv-neg`, `inv-antimono-<`, `+-cancelˡ-<`, `+-cancel-≤`.
  - `OrderedField/Lattice`: full `min-*` suite (`min-unique`, `min-∘`, `min-cong`, `min-comm`, `min-assoc`, `min-idem`, `min-mono-≤`, `min-+`, `min≤max`, `min+max`), `max-·-nonneg`, **`∣∣-·`**, `∣1∣`, `reverse-triangle`, `dist-refl`/`∘`/`cong`/`nonneg`/`pos`.
  - `Rationals`: `invQ-cong`/`inv-neg`/`inv-·`/`inv-inv`, `maxQ : Max`, `hom-≤`, `hom-OrderedField⇒`.

### 4.3 `Reals.Bishop`, `Reals.Rational`, & `Reals.RingSolver` (13 files)
- **Simplicity & Ergonomics**:
  - Remove/alias duplicate `*-pos` vs `0<-*` in [Bishop/Properties/Order.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Bishop/Properties/Order.agda#L302-L412); simplify `away-bound` via `pos-bound` in [Rational.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Rational.agda#L381-L391); extract shared `spread-close` from `eventuallyClose⇒≃` and `≤-antisym`.
  - Move `≤-respˡ-≃`/`≤-respʳ-≃` from `Properties/Abs.agda` to `Properties/Order.agda`, and `sub-add` (from `Properties/Field.agda`)/`neg-sub` to `Properties/Ring.agda`.
  - Unify `/1-*` names in `Reals.Rational` to `ℕ→ℚ-*` and export `fromℚ-+-homo`, `fromℚ--‿homo`, `fromℚ-0`, `fromℚ-1` standalone.
- **Missing Lemmas**:
  - `Field`: `_/_` (division), `inv-inverseˡ`, `0<-inv`, `inv<0`, `inv-1`, `inv-involutive`, `inv-*`, `inv-neg`, `#-*-cancel`.
  - `Order`: `+-monoʳ-<`, `+-mono-<`, `+-mono-≤`, `+-cancel-*`, `neg-antimono-<`/`≤`, `*-mono-<-pos`, `*-mono-≤-nonNeg`, `0≤⇒nonNegative`, `#-resp-≃`, bundled `≤-preorder`/`≤-poset`/`<-strictPartialOrder`/`#-apartnessRelation`, and `≤-Reasoning`/`<-Reasoning`.
  - `Order`/`Abs` (`_⊔_`, `_⊓_`, `∣_∣`): `⊔`/`⊓` lattice laws (currently **zero** order lemmas exist for `_⊔_`/`_⊓_`!), `0≤∣∣`, `∣-x∣≃∣x∣`, `∣x+y∣≤∣x∣+∣y∣` (real-valued), `∣x*y∣≃∣x∣*∣y∣`, `∣x∣≃x⊔-x`, `0<∣x∣⇔x#0`.
  - `Rational` & `Completeness`: `fromℕ` laws, `ConvergesTo-resp-≃`, limit arithmetic.

### 4.4 `Reals.Instance.Setoids` & `Reals.Specification` (6 files)
- **Simplicity & Ergonomics**:
  - Clean unused imports in [Specification.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Specification.agda#L56-L81), [Setoids/OrderedField.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Instance/Setoids/OrderedField.agda#L44), and [Setoids/Cauchy.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Instance/Setoids/Cauchy.agda#L33-L53) (also drop unused `≤-≃ʳ` at L198).
  - Move `SetoidsQ` out of [Setoids/NaturalNumbers.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Instance/Setoids/NaturalNumbers.agda#L82) so importing `Setoids-PNNO` doesn't pull in `Categories.Object.Rationals`.
- **Missing Lemmas / Exports**:
  - `Setoids`: `DedekindReals` instance under countable choice (noted as unimplemented in `PLAN.md`).

### 4.5 `Reals.Construction.Dedekind` (14 files)
- **Simplicity & Ergonomics**:
  - Move `lower-resp`, `upper-resp`, `lower-∘`, `upper-∘`, `ℝᴰ-ext`, `make`, `lower-make`, `upper-make` from `Rational.agda` to `Cut.agda` (breaking unnecessary `Addition`/`Multiplication` → `Rational` dependencies).
  - Move `<-stable` and `between-at` from `Positive.agda` to `Order.agda`; move `0<1ᴰ` out of `Negation.agda`.
  - Remove duplicate `refl⇔`/`≅id` in [Ring.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Construction/Dedekind/Ring.agda#L108-L130) and add `Lo-resp`/`Up-resp` in `Cut.agda`.
  - Provide a `Reals.Construction.Dedekind` facade exporting `ℝᴰ`, `cutOf`, `Lo`, `Up`, `isCut`, `make`, `fromCut`, `⌜_⌝ᴰ`, `ringᴰ`, `orderedFieldᴰ`, `dedekindReals`, etc.
- **Missing Lemmas / Exports**:
  - Make `⌜⌝-spec` public in [Reals.agda](file:///Users/cspollard/Math/agda-reals/src/Reals/Construction/Dedekind/Reals.agda#L69-L70) and `·ᴰ-identityʳ` public in `Ring.agda` / `CommRing.agda` (L173–174).
  - Add `⌜⌝-inj`, `⌜⌝-mono-≤`, `⌜⌝-#` in `Rational.agda`; `fromCut-cutOf`, `cutOf-∘` in `Cut.agda`.

### 4.6 `Reals.Properties`
- **Simplicity & Ergonomics**:
  - Unify `ProductShift.Generic.cong` to take plain pointwise equivalence (eliminating `≅id` adapters in `Dedekind/Ring.agda`).
  - Simplify `CutIncl.L′⊆L` and `U′⊆U` to 1-line corollaries of `cross-L` / `cross-U`.
  - Deduplicate `MaxDedekind` and `SupDedekind` shared cut-alias/roundedness helpers; clean up unused imports across ~12 files.
  - Move `Dedekind.Lₓ`/`Uₓ`/`cutₓ` out of the `DedekindReals R` block (they don't use `R`).
  - Move `id⇒ᴼ`/`_∘⇒ᴼ_`/`_≅ᴼ_` from `Uniqueness.agda` to `Categories/Object/OrderedField.agda`.
- **Missing Lemmas**:
  - `Cuts`: `IsCut-^*`, `⊩-⁂`, `IsCutValue-unique`/`resp`/`stable`.
  - `CutIncl`: one-sided `L ⊆ L′ → U′ ⊆ U` (and converse).
  - `Density`: `Dense⁻`/`density⁻` ("room below") and arbitrary-`ε` rational approximation.
  - `Images`: `image--`, `image-sub`, `image-inv`, `image-≤`, converse `image-<`.
  - `SumLaws` / `ProductLaws` / `Inverse`: `Sum-zeroʳ`, `Sum-invL′`/`U′`, `Sum-neg`, `Product.zeroL`/`zeroU`, cut-level `x · x⁻¹ ≈ 1`.
  - `Uniqueness`: `compare-iso` (under `IsRationallyApproximable D`).
  - `SupDedekind`: `sup-unique`, `sup-global` (via `descend`), `sup-stable`, dual `Inf`/`inf`.

### 4.7 `Reals.Analysis`
- **Simplicity & Ergonomics**:
  - Add a `Reals.Analysis` barrel module; move `max-within` from `Continuity.agda` to `Within.agda`.
  - Replace the unnamed 5-tuple returned by `Products.choose` with a small record.
  - Reuse `Specification.⌜_⌝ℕ` / `1/[1+_]` and `Bridge.ind-≈` instead of redefining them across `Cauchy`, `Bridge`, `Series`, `IVT`.
- **Missing Lemmas**:
  - `Limits`: `limit-bounds`, `limit-squeeze`, `limit-max`/`min`/`abs`.
  - `Cauchy` / `Bridge`: `rate⇒cauchy`, `regular⇒cauchy`, `cauchy-converges`, `ι-*`.
  - `Continuity`: `cont-converges`, `cont-rate`, `min-cont`, `abs-cont`, `div-cont`, `cont-stable`, `pow-cont`, and continuity on closed intervals `[a, b]` (for `1/x`).
  - `IVT`: reversed signs (`f b < 0 < f a`), non-strict endpoint signs (`f a ≤ 0 ≤ f b`), unstaged `g = id` wrapper.
  - `Series`: `series-+`/`scale`/`vanish`, `LimitRate`/`CauchyModulus` for `geometric`, `Converges` wrapper for `comparison`, alternating series test.
  - Beyond current scope: $n$-th roots ($\sqrt{x}$), transcendental functions ($\log$, $\sin$, $\cos$), differentiation, and integration.
