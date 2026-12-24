# How ℚ and ℝ use the internal logic

The logic is the library [agda-logic](https://github.com/cspollard/agda-logic), whose `Logic.md` describes it.
This file was §6 of that document until the split (2026-12-24).

## Audit: is the machinery used?

Snapshot of `src/` after closing the six gaps found in the earlier audit. All six are
resolved without changing any public exported type, and every touched module stays well
under the 1 min / 2 GB budget (in fact, every touched module checks faster than before).

**Where it is used as intended.**
- `OrderedField.Relations` exports `#⇔`, so every ordered-field builder (`Rationals`,
  `Rationals/Ordered`, `Dedekind/Inverse`, `Cauchy/Order`, `Universal/Subfield`) eliminates
  apartness through `#⇔` rather than unpacking `swap ^* <ₛ` and `⊩-∨`.
- `Integers` defines `<ₛ`, `≤ₛ′`, and `#ₛ` as formulas (`<ᶠ`, `≤ᶠ`, `#ᶠ`), with `<-diff`,
  `≤-diff`, `#-intro`, `#-elim`, `#-inl`, and `#-inr` going through `sound`, `⊨-∨₁`, and
  `⊨-∨₂`. `Rationals` defines `<ₛ` as `<ᶠ = (cross ⊚ ‵⟨ v₁ , v₀ ⟩) ∈ᶠ ℤ.<ₛ`, proves
  `<-cross` and `<?-correct` via `sound`, simplifies `#-split` via `QR.#⇔`, and proves
  `≟-split′` via the disjunction formula `(v₁ ≐ v₀) ∨ᶠ (‵⟨ v₁ , v₀ ⟩ ∈ᶠ QR.#ₛ)`.
  `Rationals/Ordered` defines `<ₛᴿ` as `‵⟨ f ⊚ v₁ , f ⊚ v₀ ⟩ ∈ᶠ S.<ₛ` (keeping
  `toConcrete` and `isOrderedField` `opaque`) and simplifies `#-up` via `Rel.#⇔`.
- `Dedekind/Order` proves `<-cotrans` via a `∨ᶠ` formula and `⊨-local`, removing the
  hand-built `φ₁`, `φ₂`, `into`, `outof`, and `⊩-∨` boilerplate.
- `Properties/Cauchy` proves `loc` (the Dedekind located axiom) via a `∨ᶠ` formula and
  `⊨-local`, removing the hand-built `φ₁`, `φ₂`, `into`, `outof`, `⊩-local′`, `⊩-[]`,
  and `⊩-∨₁/₂` calls.
- `Cauchy/Order` defines `<ℝₛ` as an `opaque` formula (`<ℝᶠ = ∃ᶠ (R ×ᶜ R) (((q ⁂ q) ⊚ v₀ ≐ ‵⟨ v₂ , v₁ ⟩) ∧ᶠ (v₀ ∈ᶠ Ltₛ))`)
  exposed by `<ℝ-⇔`, proves `lt-intro` and `lt-elim` via `<ℝ-⇔`, proves `<ℝ-cotrans` via
  a `∨ᶠ` formula and `⊨-descends`, and simplifies `#⇒sq` via `ℝR.#⇔`.
- `Dedekind/Rational` defines `Lᵠ` and `Uᵠ` as formulas (`‵⟨ v₀ , q ⊚ v₁ ⟩ ∈ᶠ ℚo.<ₛ` and
  `‵⟨ q ⊚ v₁ , v₀ ⟩ ∈ᶠ ℚo.<ₛ`) with `⊩-Lᵠ` and `⊩-Uᵠ` proved directly by `sound`;
  `Dedekind/Inverse` simplifies `#⇒invertibleᴰ` via `Relations.#⇔`;
  `Dedekind/Multiplication` and `Dedekind/CommRing` already consume `Properties/Product`'s
  formula-based cuts (with no remaining `^*`, `∃ₛ`, `∨ₛ`, `⊩-∨`, or `⊩-∃`); `Negₛ` is left
  untouched as a single pullback.
- `Universal/Subfield` simplifies `#ₐ⇔` via `Rel.#⇔`.
- `Analysis/Extreme` proves both `sweep` (via `Walkᶠ`) and `hit` (via `Hitᶠ`) directly
  with `N-ind-⊨`, and `Analysis/Bridge` proves both `climb` and `≈-ind` directly with
  `N-ind-⊨`.

**Measurements (fresh check, `+RTS -M2G -c -s -RTS --safe`).**

| module | lines (before → after) | elapsed s (before → after) | peak MiB (before → after) |
|---|---|---|---|
| `Categories/Object/OrderedField.agda` | 360 → 360 | 12.55 → 12.40 | 1311 → 1288 |
| `Categories/Object/Integers.agda` | 1073 → 1074 | 16.52 → 14.79 | 1227 → 1311 |
| `Categories/Object/Rationals.agda` | 1128 → 1144 | 17.11 → 14.71 | 1259 → 1464 |
| `Categories/Object/Rationals/Ordered.agda` | 284 → 288 | 7.85 → 6.70 | 850 → 660 |
| `Reals/Construction/Dedekind/Order.agda` | 309 → 300 | 13.15 → 12.36 | 986 → 925 |
| `Reals/Properties/Cauchy.agda` | 568 → 559 | 13.54 → 13.13 | 1138 → 1138 |
| `Reals/Construction/Cauchy/Order.agda` | 398 → 393 | 14.47 → 12.45 | 1239 → 1251 |
| `Reals/Construction/Dedekind/Rational.agda` | 207 → 203 | 14.22 → 12.07 | 904 → 760 |
| `Reals/Construction/Dedekind/Inverse.agda` | 270 → 269 | 14.84 → 13.50 | 1289 → 1267 |
| `Reals/Universal/Subfield.agda` | 460 → 458 | 14.50 → 14.37 | 1186 → 1212 |
| `Reals/Analysis/Extreme.agda` | 650 → 622 | 17.06 → 16.00 | 1419 → 1287 |
| `Reals/Analysis/Bridge.agda` | 339 → 326 | 9.04 → 8.64 | 938 → 865 |

(The `Reals/` rows live under `src/Categories/Object/`.)

**Not gaps.**
- `Data/Real/Rational.agda` and `Rational/Represent.agda` are stdlib-ℚ facts (unit fractions,
  estimates on ∣ p - q ∣), with no internal logic to use.
- Integer/ℚ arithmetic proofs are equations between morphisms; Term/`⟦⟧-∘` is the tool
  there, not Formula.
- `Dedekind/Negation`, `Addition`, `Ring`, `Group` use only `Locally` and re-exported
  lemmas, and are small.

No open gaps remain in this audit.

## Where to look

| Module | Contents |
|---|---|
| `Categories/Object/OrderedField.agda` | `<ₛ`, `_<_`, `_≤_`, `#`, `#⇔` (in `Relations`), axioms in unpacked form |
| `Categories/Object/Reals/Universal/Subfield{,/Base}.agda` | `Approxₛ` via `Formula`, `#ₐ⇔` via `OrderedField.Relations.#⇔`, Route B universal-property converses |
| `Categories/Object/Reals/Analysis/Seq.agda` | sequences as evaluators: `Seq` (`mor`/`at`/`spec`), `_≈ˢ_`, `_≤ˢ_`, combinators, `≈-indˢ`, `≤-indˢ`, `ev`; ternary families `Tm` with `sub`, `bind` |
