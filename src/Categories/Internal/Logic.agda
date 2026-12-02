{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- Kripke–Joyal semantics over generalised elements (Johnstone, Elephant
-- D1.2 and A1.4; Mac Lane–Moerdijk VI.6–7).
--
-- A predicate on X is a subobject φ of X. A generalised element
-- a : Γ ⇒ X forces φ, a ⊩ φ, when a factors through φ. The clauses
-- below characterise forcing of each connective by covers of the stage
-- Γ: this is how axioms with ∨ and ∃ (cotransitivity, Archimedes) are
-- stated and checked in M5–M7.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Logic
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Function.Bundles using (_⇔_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Subobject.Lattice regular extensive
open import Categories.Internal.Subobject.Heyting regular extensive

open Category 𝒞
open BinaryProducts (Cartesian.products (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open Cocartesian (Extensive.cocartesian extensive) using (_+_; [_,_])

private
  variable
    Γ Δ X Y : Obj

------------------------------------------------------------------------
-- Forcing

infix 4 _⊩_

record _⊩_ (a : Γ ⇒ X) (φ : Sub X) : Set (ℓ ⊔ e) where
  constructor mk⊩
  field
    witness : Γ ⇒ domₛ φ
    factors : ιₛ φ ∘ witness ≈ a

-- Covers of a stage: a single regular epi (for ∃), and a pair that is
-- jointly a regular epi (for ∨).
record Cover (Γ : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    {Γ′}   : Obj
    cover  : Γ′ ⇒ Γ
    covers : RegularEpi cover

record BinaryCover (Γ : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    {Γ₁ Γ₂} : Obj
    e₁      : Γ₁ ⇒ Γ
    e₂      : Γ₂ ⇒ Γ
    covers  : RegularEpi [ e₁ , e₂ ]

-- Equality, the diagonal subobject of X ×ᶜ X (the categorical product;
-- _×_ is the product of types).
Eqₛ : (X : Obj) → Sub (X ×ᶜ X)
Eqₛ = {!!}

------------------------------------------------------------------------
-- Structural properties

⊩-resp-≈ : ∀ {a b : Γ ⇒ X} {φ} → a ≈ b → a ⊩ φ → b ⊩ φ
⊩-resp-≈ = {!!}

-- Monotone in the predicate, and φ ≤ ψ is forcing at the generic element.
⊩-≤ : ∀ {a : Γ ⇒ X} {φ ψ} → φ ≤ₛ ψ → a ⊩ φ → a ⊩ ψ
⊩-≤ = {!!}

⊩⇒≤ : ∀ {φ ψ : Sub X} → ιₛ φ ⊩ ψ → φ ≤ₛ ψ
⊩⇒≤ = {!!}

-- Monotone in the stage
⊩-stable : ∀ {a : Γ ⇒ X} {φ} (g : Δ ⇒ Γ) → a ⊩ φ → a ∘ g ⊩ φ
⊩-stable = {!!}

-- Local character: forcing descends along covers.
⊩-local : ∀ {a : Γ ⇒ X} {φ} (c : Cover Γ) → a ∘ Cover.cover c ⊩ φ → a ⊩ φ
⊩-local = {!!}

-- Substitution
⊩-^* : ∀ {a : Γ ⇒ X} (f : X ⇒ Y) {φ} → a ⊩ f ^* φ ⇔ f ∘ a ⊩ φ
⊩-^* = {!!}

------------------------------------------------------------------------
-- Kripke–Joyal clauses for the coherent connectives

⊩-⊤ : ∀ {a : Γ ⇒ X} → a ⊩ ⊤ₛ
⊩-⊤ = {!!}

⊩-∧ : ∀ {a : Γ ⇒ X} {φ ψ} → a ⊩ φ ∧ₛ ψ ⇔ (a ⊩ φ × a ⊩ ψ)
⊩-∧ = {!!}

-- Only the initial stage forces ⊥.
⊩-⊥ : ∀ {a : Γ ⇒ X} → a ⊩ ⊥ₛ ⇔ IsInitial Γ
⊩-⊥ = {!!}

⊩-∨ : ∀ {a : Γ ⇒ X} {φ ψ} →
      a ⊩ φ ∨ₛ ψ ⇔ (Σ[ c ∈ BinaryCover Γ ]
                      (a ∘ BinaryCover.e₁ c ⊩ φ × a ∘ BinaryCover.e₂ c ⊩ ψ))
⊩-∨ = {!!}

⊩-∃ : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ} →
      a ⊩ ∃ₛ f φ ⇔ (Σ[ c ∈ Cover Γ ] Σ[ b ∈ Cover.Γ′ c ⇒ X ]
                      (f ∘ b ≈ a ∘ Cover.cover c × b ⊩ φ))
⊩-∃ = {!!}

⊩-Eq : ∀ {a b : Γ ⇒ X} → ⟨ a , b ⟩ ⊩ Eqₛ X ⇔ a ≈ b
⊩-Eq = {!!}

------------------------------------------------------------------------
-- Kripke–Joyal clauses for ⇨ and ∀, in a Heyting category

module _ (H : HeytingSubobjects) where
  open HeytingSubobjects H
  open HeytingSubobjects-Properties H

  ⊩-⇨ : ∀ {a : Γ ⇒ X} {φ ψ} →
        a ⊩ φ ⇨ₛ ψ ⇔ (∀ {Δ} (g : Δ ⇒ Γ) → a ∘ g ⊩ φ → a ∘ g ⊩ ψ)
  ⊩-⇨ = {!!}

  ⊩-∀ : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ} →
        a ⊩ ∀ₛ f φ ⇔ (∀ {Δ} (g : Δ ⇒ Γ) (b : Δ ⇒ X) → f ∘ b ≈ a ∘ g → b ⊩ φ)
  ⊩-∀ = {!!}
