{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Power objects, in Kripke–Joyal form (M7).
--
-- P X classifies predicates on X with a parameter: a subobject
-- φ ⊆ Γ × X has a name Γ ⇒ P X, whose members are those of φ, and two
-- maps into P X are equal when they have the same members at every
-- later stage. In a topos, P X = Ω^X and ∈ is the evaluation pullback
-- of true (Elephant A2.1); we take the structure as given, so the
-- construction of the Dedekind reals needs only this, ∀, and a PNNO.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.PowerObject
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)

open import Categories.Internal.Logic regular extensive

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  using (⟨_,_⟩; _⁂_; ⁂∘⟨⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  variable
    Γ Δ : Obj

record PowerObject (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    P    : Obj
    ∈ₛ   : Sub (P ×ᶜ X)
    name : Sub (Γ ×ᶜ X) → Γ ⇒ P
    -- the members of name φ are those of φ
    name-∈ : ∀ (φ : Sub (Γ ×ᶜ X)) {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ X) →
             ⟨ name φ ∘ g , x ⟩ ⊩ ∈ₛ ⇔ ⟨ g , x ⟩ ⊩ φ
    -- extensionality
    ext : ∀ (a b : Γ ⇒ P) →
          (∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ X) → ⟨ a ∘ g , x ⟩ ⊩ ∈ₛ → ⟨ b ∘ g , x ⟩ ⊩ ∈ₛ) →
          (∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ X) → ⟨ b ∘ g , x ⟩ ⊩ ∈ₛ → ⟨ a ∘ g , x ⟩ ⊩ ∈ₛ) →
          a ≈ b

  -- Extensionality, with the two directions as one equivalence.
  ext-⇔ : ∀ (a b : Γ ⇒ P) →
          (∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ X) → ⟨ a ∘ g , x ⟩ ⊩ ∈ₛ ⇔ ⟨ b ∘ g , x ⟩ ⊩ ∈ₛ) →
          a ≈ b
  ext-⇔ a b h = ext a b (λ g x → to (h g x)) (λ g x → from (h g x))

  -- Membership respects equality of names and of elements, and is
  -- stable under restriction.
  ∈-resp : ∀ {a a′ : Γ ⇒ P} {x x′ : Γ ⇒ X} → a ≈ a′ → x ≈ x′ → ⟨ a , x ⟩ ⊩ ∈ₛ → ⟨ a′ , x′ ⟩ ⊩ ∈ₛ
  ∈-resp e e′ = ⊩-resp-≈ {φ = ∈ₛ} (⟨⟩-cong₂ e e′)

  ∈-stable : ∀ {a : Γ ⇒ P} {x : Γ ⇒ X} (k : Δ ⇒ Γ) → ⟨ a , x ⟩ ⊩ ∈ₛ → ⟨ a ∘ k , x ∘ k ⟩ ⊩ ∈ₛ
  ∈-stable k = ⊩-later {φ = ∈ₛ} k

  -- The predicate on Γ × X that a : Γ ⇒ P names.
  extent : Γ ⇒ P → Sub (Γ ×ᶜ X)
  extent a = (a ⁂ id) ^* ∈ₛ

  ⊩-extent : ∀ (a : Γ ⇒ P) (g : Δ ⇒ Γ) (x : Δ ⇒ X) →
             ⟨ g , x ⟩ ⊩ extent a ⇔ ⟨ a ∘ g , x ⟩ ⊩ ∈ₛ
  ⊩-extent a g x = mk⇔
    (λ h → ⊩-resp-≈ eq (to (⊩-^* (a ⁂ id) {∈ₛ}) h))
    (λ h → from (⊩-^* (a ⁂ id) {∈ₛ}) (⊩-resp-≈ (⟺ eq) h))
    where
    eq : (a ⁂ id) ∘ ⟨ g , x ⟩ ≈ ⟨ a ∘ g , x ⟩
    eq = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ Equiv.refl identityˡ

  name-extent : ∀ (a : Γ ⇒ P) → name (extent a) ≈ a
  name-extent a = ext (name (extent a)) a
    (λ g x h → to (⊩-extent a g x) (to (name-∈ (extent a) g x) h))
    (λ g x h → from (name-∈ (extent a) g x) (from (⊩-extent a g x) h))

  -- Names are natural in the stage.
  name-natural : ∀ {Γ Δ} (φ : Sub (Γ ×ᶜ X)) (k : Δ ⇒ Γ) → name φ ∘ k ≈ name ((k ⁂ id) ^* φ)
  name-natural {Γ} {Δ} φ k = ext (name φ ∘ k) (name ((k ⁂ id) ^* φ))
    (λ g x h → from (name-∈ ((k ⁂ id) ^* φ) g x) (pull g x (to (name-∈ φ (k ∘ g) x) (⊩-resp-≈ (⟨⟩-cong₂ assoc Equiv.refl) h))))
    (λ g x h → ⊩-resp-≈ (⟨⟩-cong₂ sym-assoc Equiv.refl) (from (name-∈ φ (k ∘ g) x) (push g x (to (name-∈ ((k ⁂ id) ^* φ) g x) h))))
    where
    eq : ∀ {Δ′} (g : Δ′ ⇒ Δ) (x : Δ′ ⇒ X) → (k ⁂ id) ∘ ⟨ g , x ⟩ ≈ ⟨ k ∘ g , x ⟩
    eq g x = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ Equiv.refl identityˡ
    pull : ∀ {Δ′} (g : Δ′ ⇒ Δ) (x : Δ′ ⇒ X) → ⟨ k ∘ g , x ⟩ ⊩ φ → ⟨ g , x ⟩ ⊩ (k ⁂ id) ^* φ
    pull g x h = from (⊩-^* (k ⁂ id) {φ}) (⊩-resp-≈ (⟺ (eq g x)) h)
    push : ∀ {Δ′} (g : Δ′ ⇒ Δ) (x : Δ′ ⇒ X) → ⟨ g , x ⟩ ⊩ (k ⁂ id) ^* φ → ⟨ k ∘ g , x ⟩ ⊩ φ
    push g x h = ⊩-resp-≈ (eq g x) (to (⊩-^* (k ⁂ id) {φ}) h)

  -- Same members, same name.
  name-cong : ∀ {φ ψ : Sub (Γ ×ᶜ X)} →
              (∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ X) → ⟨ g , x ⟩ ⊩ φ ⇔ ⟨ g , x ⟩ ⊩ ψ) →
              name φ ≈ name ψ
  name-cong {φ = φ} {ψ} h = ext (name φ) (name ψ)
    (λ g x m → from (name-∈ ψ g x) (to (h g x) (to (name-∈ φ g x) m)))
    (λ g x m → from (name-∈ φ g x) (from (h g x) (to (name-∈ ψ g x) m)))
