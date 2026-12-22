{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The upper half of a maximum suffices: if max x y < z ⇔ x < z ∧ y < z,
-- then z < max x y ⇔ z < x ∨ z < y, by cotransitivity (z < x, or
-- x < max; then z < y, or y < max, and x, y < max forces max < max).
--
-- Used by Categories.Object.OrderedField.Lattice (mkIsMax).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module Categories.Object.OrderedField.MaxUpper
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (F : OF.OrderedField regular extensive) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive using (BinaryCover)
open import Categories.Internal.Formula regular extensive
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)
open import Categories.Internal.Proof.Rules regular extensive
open OF regular extensive using (cartesian)
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩; _⊚_)
import Categories.Object.OrderedField.Rules regular extensive F as O
open O using (_<′_)

open Category 𝒞
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryCover using (e₁; e₂)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F using (_<_; _≤_; mk≤; <-irrefl; <-resp-≈; <-≤-trans)
  renaming (Carrier to C)

module _ {m : C ×ᶜ C ⇒ C}
         (max-< : ∀ {Γ} {x y z : Γ ⇒ C} → m ∘ ⟨ x , y ⟩ < z ⇔ (x < z × y < z)) where

  private
    M : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Tmᶠ Ξ C
    M a b = m ⊚ ‵⟨ a , b ⟩

    max-intro : Lemma
    max-intro = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → x <′ z ∧ᶠ y <′ z ⟹ M x y <′ z) ≡-refl
      λ x y z p → from max-< p

    -- x, y ≤ max x y
    below-maxˡ : ∀ {Γ} (x y : Γ ⇒ C) → x ≤ m ∘ ⟨ x , y ⟩
    below-maxˡ x y = mk≤ λ g p → <-irrefl (proj₁ (to max-< (<-resp-≈ (pullʳ ⟨⟩∘) refl p)))

    below-maxʳ : ∀ {Γ} (x y : Γ ⇒ C) → y ≤ m ∘ ⟨ x , y ⟩
    below-maxʳ x y = mk≤ λ g p → <-irrefl (proj₂ (to max-< (<-resp-≈ (pullʳ ⟨⟩∘) refl p)))

    <-maxˡ : Lemma
    <-maxˡ = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ x ⟹ z <′ M x y) ≡-refl
      λ x y z p → <-≤-trans p (below-maxˡ x y)

    <-maxʳ : Lemma
    <-maxʳ = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ y ⟹ z <′ M x y) ≡-refl
      λ x y z p → <-≤-trans p (below-maxʳ x y)

    fwdᵖ : Theorem (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ M x y ⟹ z <′ x ∨ᶠ z <′ y)
    fwdᵖ = suppose λ z<M → do
      let x = var 0 ; y = var 1 ; z = var 2
      split₁ ← get O.<-cotrans z (M x y) x z<M
      cases split₁
        (λ z<x → done (inl z<x))
        λ x<M → do
          split₂ ← get O.<-cotrans z (M x y) y z<M
          cases split₂
            (λ z<y → done (inr z<y))
            λ y<M → do
              M<M    ← get max-intro x y (M x y) (x<M ,, y<M)
              bottom ← get O.<-irrefl (M x y) M<M
              absurd bottom

    bwdᵖ : Theorem (∙ ▹ C ▹ C ▹ C) (λ x y z → z <′ x ∨ᶠ z <′ y ⟹ z <′ M x y)
    bwdᵖ = suppose λ either → do
      let x = var 0 ; y = var 1 ; z = var 2
      cases either
        (λ z<x → do
          z<M ← get <-maxˡ x y z z<x
          done z<M)
        λ z<y → do
          z<M ← get <-maxʳ x y z z<y
          done z<M

  <-max⇒ : ∀ {Γ} {x y z : Γ ⇒ C} → z < m ∘ ⟨ x , y ⟩ →
           Σ[ k ∈ BinaryCover Γ ] (z ∘ e₁ k < x ∘ e₁ k × z ∘ e₂ k < y ∘ e₂ k)
  <-max⇒ {x = x} {y} {z} = at-elements fwdᵖ x y z

  <-max⇐ : ∀ {Γ} {x y z : Γ ⇒ C} →
           Σ[ k ∈ BinaryCover Γ ] (z ∘ e₁ k < x ∘ e₁ k × z ∘ e₂ k < y ∘ e₂ k) →
           z < m ∘ ⟨ x , y ⟩
  <-max⇐ {x = x} {y} {z} = at-elements bwdᵖ x y z
