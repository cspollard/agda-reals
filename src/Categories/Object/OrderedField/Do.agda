{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The order of an ordered field in do-notation
-- (Categories.Internal.Do.Coherent): x <ᵈ y and x ≤ᵈ y are goals, so x
-- and y are inferred; cotransitivity is a bind with two cases. The
-- order lemmas of OrderedField are restated as examples of the style.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.OrderedField.Do
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (case_of_)

open import Categories.Object.OrderedField regular extensive
open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive using (Fm; ∙; _▹_; _∈ᶠ_; v₀; v₁)
open import Categories.Internal.Do.Coherent regular extensive public

open Category 𝒞
open HomReasoning

module _ (F : OrderedField) where
  private module F = OrderedField F
  open F using (Carrier; _<_; _≤_; mk≤)

  private variable
    Γ : Obj
    x y z : Γ ⇒ Carrier

  ltᶠ : Fm (∙ ▹ Carrier ▹ Carrier)
  ltᶠ = F._‵<_ v₁ v₀

  infix 4 _<ᵈ_ _≤ᵈ_

  _<ᵈ_ : (x y : Γ ⇒ Carrier) → Set (ℓ ⊔ e)
  x <ᵈ y = ((tt , x) , y) ⊪ ltᶠ

  -- ¬ (y < x)
  _≤ᵈ_ : (x y : Γ ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
  x ≤ᵈ y = ((tt , y) , x) ⊮ ltᶠ

  -- To and from the order of the structure.
  from-≤ : x ≤ y → x ≤ᵈ y
  from-≤ (mk≤ h) = proved (refuted h)

  to-≤ : x ≤ᵈ y → x ≤ y
  to-≤ (proved (refuted h)) = mk≤ h

  cotrans : x <ᵈ y → (z : Γ ⇒ Carrier) →
            ◇ (λ k → (x ∘ k <ᵈ z ∘ k) ⊎ (z ∘ k <ᵈ y ∘ k))
  cotrans (proved p) z =
    let (c , l , r) = F.<-cotrans p z
    in two c (inj₁ (proved l)) (inj₂ (proved r))

  asym : {x y : Γ ⇒ Carrier} → x <ᵈ y → y <ᵈ x → ⊢ false {Γ}
  asym (proved p) (proved q) = proved (F.<-asym p q)

  ----------------------------------------------------------------------
  -- Examples; compare the same lemmas in OrderedField.

  <-transᵈ : x <ᵈ y → y <ᵈ z → x <ᵈ z
  <-transᵈ {z = z} p q = do
    k , h ← cotrans p z
    case h of λ where
      (inj₁ x<z) → x<z
      (inj₂ z<y) → exfalso (asym (q ↑ k) z<y)

  <-≤-transᵈ : x <ᵈ y → y ≤ᵈ z → x <ᵈ z
  <-≤-transᵈ {z = z} p q = do
    k , h ← cotrans p z
    case h of λ where
      (inj₁ x<z) → x<z
      (inj₂ z<y) → exfalso (q ↑ k ↯ z<y)

  ≤-transᵈ : x ≤ᵈ y → y ≤ᵈ z → x ≤ᵈ z
  ≤-transᵈ {y = y} p q = refute λ k z<x → do
    j , h ← cotrans z<x (y ∘ k)
    case h of λ where
      (inj₁ z<y) → q ↑ k ↑ j ↯ z<y
      (inj₂ y<x) → p ↑ k ↑ j ↯ y<x
