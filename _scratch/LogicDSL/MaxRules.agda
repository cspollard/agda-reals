{-# OPTIONS --without-K --safe #-}

-- Test of Rules.agda on case splits: the upper half of a maximum
-- suffices (OrderedField/Lattice: z < max x y ⇔ z < x ∨ z < y follows
-- from max-< by cotransitivity).

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module MaxRules
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (F : OF.OrderedField regular extensive) where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.List.Base using ([]; _∷_)
open import Function.Bundles using (_⇔_; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Lattice regular extensive F using (_<_∨_<_)
open import Rules regular extensive
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩; _⊚_)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

module _ {m : Carrier ×ᶜ Carrier ⇒ Carrier}
         (max-<′ : ∀ {Γ} {x y z : Γ ⇒ Carrier} → m ∘ ⟨ x , y ⟩ < z ⇔ (x < z × y < z)) where

  private
    C = Carrier

    infix 5.5 _<′_
    _<′_ : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    _<′_ = _‵<_

    M : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Tmᶠ Ξ C
    M a b = m ⊚ ‵⟨ a , b ⟩

    ------------------------------------------------------------------
    -- Facts

    cotrans : Lemma
    cotrans = fact (∙ ▹ C ▹ C ▹ C) (λ a b c → a <′ b ⟹ a <′ c ∨ᶠ c <′ b)
      λ a b c p → <-cotrans p c

    irrefl : Lemma
    irrefl = fact (∙ ▹ C) (λ a → a <′ a ⟹ ⊥ᶠ) λ a p → <-irrefl p

    max-intro : Lemma
    max-intro = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → x <′ z ∧ᶠ y <′ z ⟹ M x y <′ z)
      λ x y z p → from max-<′ p

    below-maxˡ : ∀ {Γ} (x y : Γ ⇒ C) → x ≤ m ∘ ⟨ x , y ⟩
    below-maxˡ x y = mk≤ λ g p → <-irrefl (proj₁ (to max-<′ (<-resp-≈ (pullʳ ⟨⟩∘) refl p)))

    below-maxʳ : ∀ {Γ} (x y : Γ ⇒ C) → y ≤ m ∘ ⟨ x , y ⟩
    below-maxʳ x y = mk≤ λ g p → <-irrefl (proj₂ (to max-<′ (<-resp-≈ (pullʳ ⟨⟩∘) refl p)))

    maxˡ : Lemma
    maxˡ = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ x ⟹ z <′ M x y)
      λ x y z p → <-≤-trans p (below-maxˡ x y)

    maxʳ : Lemma
    maxʳ = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ y ⟹ z <′ M x y)
      λ x y z p → <-≤-trans p (below-maxʳ x y)

    ------------------------------------------------------------------
    -- Proofs

    fwdᵖ : Theorem (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ M x y ⟹ z <′ x ∨ᶠ z <′ y)
    fwdᵖ = suppose λ z<M → do
      let x = var 0 ; y = var 1 ; z = var 2
      split₁ ← get cotrans z (M x y) x z<M
      casesⁿ split₁
        (λ z<x → done (inl z<x))
        λ x<M → do
          split₂ ← get cotrans z (M x y) y z<M
          casesⁿ split₂
            (λ z<y → done (inr z<y))
            λ y<M → do
              M<M    ← get max-intro x y (M x y) (x<M ,, y<M)
              bottom ← get irrefl (M x y) M<M
              absurd bottom

    bwdᵖ : Theorem (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ x ∨ᶠ z <′ y ⟹ z <′ M x y)
    bwdᵖ = suppose λ either → do
      let x = var 0 ; y = var 1 ; z = var 2
      casesⁿ either
        (λ z<x → do
          z<M ← get maxˡ x y z z<x
          done z<M)
        λ z<y → do
          z<M ← get maxʳ x y z z<y
          done z<M

  --------------------------------------------------------------------
  -- The library's statements

  fwd : ∀ {Γ} {x y z : Γ ⇒ C} → z < m ∘ ⟨ x , y ⟩ → z < x ∨ z < y
  fwd {x = x} {y} {z} p = soundness (derivation fwdᵖ) (((_ , x) , y) , z) (p , tt)

  bwd : ∀ {Γ} {x y z : Γ ⇒ C} → z < x ∨ z < y → z < m ∘ ⟨ x , y ⟩
  bwd {x = x} {y} {z} p = soundness (derivation bwdᵖ) (((_ , x) , y) , z) (p , tt)
