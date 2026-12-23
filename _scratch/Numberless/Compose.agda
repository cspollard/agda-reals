{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Trial (M23, item 5), shared by the two versions: composition of
-- relations in a regular extensive category, and its forcing clause.
-- Nothing from src/ is imported: no rationals, field or natural numbers.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Compose
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive

open Category 𝒞

cartesian : Cartesian
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian using (‵⟨_,_⟩)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; g-η) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)

private
  variable
    X Y Z Δ : Obj

infixr 7 _⨾_

private
  module _ (R : Sub (X ×ᶜ Y)) (S : Sub (Y ×ᶜ Z)) where
    ⨾ᶠ : Fm (∙ ▹ X ▹ Z)
    ⨾ᶠ = ∃ᶠ _ (‵⟨ v₂ , v₀ ⟩ ∈ᶠ R ∧ᶠ ‵⟨ v₀ , v₁ ⟩ ∈ᶠ S)

-- x (R ⨾ S) z when x R y and y S z for some y. Opaque, as Sumₛ is:
-- comparing two of them must not unfold the image.
opaque
  _⨾_ : Sub (X ×ᶜ Y) → Sub (Y ×ᶜ Z) → Sub (X ×ᶜ Z)
  R ⨾ S = ⟦ ⨾ᶠ R S ⟧ᶠ

  ⊩-⨾ : (R : Sub (X ×ᶜ Y)) (S : Sub (Y ×ᶜ Z)) {x : Δ ⇒ X} {z : Δ ⇒ Z} →
        ⟨ x , z ⟩ ⊩ R ⨾ S ⇔
        Locally (λ k → Σ[ y ∈ _ ⇒ Y ] (⟨ x ∘ k , y ⟩ ⊩ R × ⟨ y , z ∘ k ⟩ ⊩ S))
  ⊩-⨾ R S {x} {z} = sound (⨾ᶠ R S) ((tt , x) , z)

-- Inclusion of relations, from pairs of elements
≤-pairs : {φ ψ : Sub (X ×ᶜ Z)} →
          (∀ {Δ} (x : Δ ⇒ X) (z : Δ ⇒ Z) → ⟨ x , z ⟩ ⊩ φ → ⟨ x , z ⟩ ⊩ ψ) → φ ≤ₛ ψ
≤-pairs {φ = φ} {ψ} h = ⊩⇒≤ {φ = φ} {ψ}
  (⊩-resp-≈ {φ = ψ} g-η (h (π₁ ∘ ιₛ φ) (π₂ ∘ ιₛ φ) (⊩-resp-≈ {φ = φ} (Equiv.sym g-η) (⊩-ι φ))))
