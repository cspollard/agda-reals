{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the additive group laws of Dedekind reals that need cut
-- arithmetic: 0 + x ≈ x, x + (−x) ≈ 0 and associativity
-- (Reals.Properties.SumLaws).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Internal.PowerObject as PO

module Reals.Construction.Dedekind.Group
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Reals.Properties.Sum regular extensive pnno isRationals using (Sumₛ)
open import Reals.Properties.SumLaws regular extensive pnno isRationals
  using (Sum-zeroˡ-L; Sum-zeroˡ-U; Sum-invL; Sum-invU; Sum-assoc; Sum-between)
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Addition regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Negation regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ
  using (<ₛ; _<_; Between; ⊩-<; between)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

  ⇔-trans : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → A ⇔ B → B ⇔ C → A ⇔ C
  ⇔-trans f g = mk⇔ (λ x → to g (to f x)) (λ z → from f (from g z))

  ⇔-sym : ∀ {a b} {A : Set a} {B : Set b} → A ⇔ B → B ⇔ A
  ⇔-sym f = mk⇔ (from f) (to f)

  Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  Lo x = lower (cutOf x)
  Up x = upper (cutOf x)

  <-local : ∀ {a b : Γ ⇒ ℝᴰ} (c : Cover Γ) → a ∘ Cover.cover c < b ∘ Cover.cover c → a < b
  <-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = <ₛ} c (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) p)

  0ᴰ : Γ ⇒ ℝᴰ
  0ᴰ = ⌜ ℚ.0# ⌝ᴰ

  -- The cut of 0, as forcing clauses.
  lower-0 : ∀ (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Lo (0ᴰ {Γ}) ⇔ r ℚo.< ℚ.0#
  lower-0 g r = mk⇔ (λ m → ℚo.<-resp-≈ refl (ℚ.∘-0 g) (to (lower-⌜⌝ ℚ.0# g r) m))
                    (λ p → from (lower-⌜⌝ ℚ.0# g r) (ℚo.<-resp-≈ refl (⟺ (ℚ.∘-0 g)) p))

  upper-0 : ∀ (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Up (0ᴰ {Γ}) ⇔ ℚ.0# ℚo.< r
  upper-0 g r = mk⇔ (λ m → ℚo.<-resp-≈ (ℚ.∘-0 g) refl (to (upper-⌜⌝ ℚ.0# g r) m))
                    (λ p → from (upper-⌜⌝ ℚ.0# g r) (ℚo.<-resp-≈ (⟺ (ℚ.∘-0 g)) refl p))

+ᴰ-identityˡ : ∀ (x : Γ ⇒ ℝᴰ) → ⌜ ℚ.0# ⌝ᴰ +ᴰ x ≈ x
+ᴰ-identityˡ x = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-+ 0ᴰ x g s) (Sum-zeroˡ-L (isCut x) {Z = Lo 0ᴰ} lower-0 g s))
  (λ g s → ⇔-trans (upper-+ 0ᴰ x g s) (Sum-zeroˡ-U (isCut x) {Z = Up 0ᴰ} upper-0 g s))

+ᴰ-identityʳ : ∀ (x : Γ ⇒ ℝᴰ) → x +ᴰ ⌜ ℚ.0# ⌝ᴰ ≈ x
+ᴰ-identityʳ x = +ᴰ-comm x 0ᴰ ○ +ᴰ-identityˡ x

+ᴰ-inverseʳ : ∀ (x : Γ ⇒ ℝᴰ) → x +ᴰ (-ᴰ x) ≈ ⌜ ℚ.0# ⌝ᴰ
+ᴰ-inverseʳ x = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-+ x (-ᴰ x) g s)
             (⇔-trans (Sum-invL (isCut x) {N = Lo (-ᴰ x)} (lower-neg x) g s) (⇔-sym (lower-0 g s))))
  (λ g s → ⇔-trans (upper-+ x (-ᴰ x) g s)
             (⇔-trans (Sum-invU (isCut x) {M = Up (-ᴰ x)} (upper-neg x) g s) (⇔-sym (upper-0 g s))))

+ᴰ-inverseˡ : ∀ (x : Γ ⇒ ℝᴰ) → (-ᴰ x) +ᴰ x ≈ ⌜ ℚ.0# ⌝ᴰ
+ᴰ-inverseˡ x = +ᴰ-comm (-ᴰ x) x ○ +ᴰ-inverseʳ x

+ᴰ-assoc : ∀ (x y z : Γ ⇒ ℝᴰ) → (x +ᴰ y) +ᴰ z ≈ x +ᴰ (y +ᴰ z)
+ᴰ-assoc x y z = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-+ (x +ᴰ y) z g s)
             (⇔-trans (Sum-assoc {φ₁₂ = Lo (x +ᴰ y)} {φ₂₃ = Lo (y +ᴰ z)} (lower-+ x y) (lower-+ y z) g s)
                      (⇔-sym (lower-+ x (y +ᴰ z) g s))))
  (λ g s → ⇔-trans (upper-+ (x +ᴰ y) z g s)
             (⇔-trans (Sum-assoc {φ₁₂ = Up (x +ᴰ y)} {φ₂₃ = Up (y +ᴰ z)} (upper-+ x y) (upper-+ y z) g s)
                      (⇔-sym (upper-+ x (y +ᴰ z) g s))))

------------------------------------------------------------------------
-- Addition preserves the order

+ᴰ-mono-< : ∀ {x y : Γ ⇒ ℝᴰ} (z : Γ ⇒ ℝᴰ) → x < y → x +ᴰ z < y +ᴰ z
+ᴰ-mono-< {Γ} {x} {y} z p = go (to ⊩-< p)
  where
  open Cover using (Γ′; cover)
  go : Between x y → x +ᴰ z < y +ᴰ z
  go (c , q , u , l) = go₂ (Sum-between (isCut x) (isCut z) {φ₂ = Lo y} (cover c) q u l)
    where
    go₂ : Σ[ d ∈ Cover (Γ′ c) ] Σ[ d′ ∈ Cover (Γ′ d) ] Σ[ r ∈ Γ′ d′ ⇒ Qᶜ ]
            (⟨ (cover c ∘ cover d) ∘ cover d′ , r ⟩ ⊩ Sumₛ (Up x) (Up z) ×
             ⟨ (cover c ∘ cover d) ∘ cover d′ , r ⟩ ⊩ Sumₛ (Lo y) (Lo z)) →
          x +ᴰ z < y +ᴰ z
    go₂ (d , d′ , r , su , sl) =
      <-local {a = x +ᴰ z} {y +ᴰ z} c (<-local {a = (x +ᴰ z) ∘ cover c} {(y +ᴰ z) ∘ cover c} d
        (<-local {a = ((x +ᴰ z) ∘ cover c) ∘ cover d} {((y +ᴰ z) ∘ cover c) ∘ cover d} d′
          (⊩-resp-≈ {φ = <ₛ} (⟨⟩-cong₂ E E)
            (between (x +ᴰ z) (y +ᴰ z) ((cover c ∘ cover d) ∘ cover d′) r
              (from (upper-+ x z _ r) su) (from (lower-+ y z _ r) sl)))))
      where
      E : ∀ {w : Γ ⇒ ℝᴰ} → w ∘ ((cover c ∘ cover d) ∘ cover d′) ≈ ((w ∘ cover c) ∘ cover d) ∘ cover d′
      E = sym-assoc ○ (sym-assoc ⟩∘⟨refl)
