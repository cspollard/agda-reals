{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Kripke–Joyal semantics over generalised elements (Johnstone, Elephant
-- D1.2 and A1.4; Mac Lane–Moerdijk VI.6–7).
--
-- A predicate on X is a subobject φ of X. A generalised element
-- a : Γ ⇒ X forces φ, a ⊩ φ, when a factors through φ. The clauses
-- below characterise forcing of each connective by covers of the stage
-- Γ: this is how axioms with ∨ and ∃ (cotransitivity, Archimedes) are
-- stated and checked in M5–M7.
--
-- This module collects the clauses in one place. They are proved where
-- the connectives are built:
--
--   Subobject.Base      _⊩_, ⊩-resp-≈, ⊩-stable, ⊩-≤, ⊩⇒≤, ≤⇒⊩,
--                       Cover, BinaryCover, ⊩-local
--   Subobject.Lattice   ⊩-^*, ⊩-⊤, ⊩-∧, ⊩-⊥, ⊩-∨, ⊩-∃, ⊩-ext
--   Subobject.Heyting   ⊩-⇨, ⊩-∀   (in HeytingSubobjects-Properties)
--
-- and equality, the diagonal, is defined here.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Logic
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)

open import Categories.Internal.Subobject.Lattice regular extensive public
open import Categories.Internal.Subobject.Heyting regular extensive public

open Category 𝒞
open Category.HomReasoning 𝒞
open BinaryProducts (Cartesian.products (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  variable
    Γ X : Obj

------------------------------------------------------------------------
-- Equality, the diagonal subobject of X ×ᶜ X (the categorical product;
-- _×_ is the product of types).

δ : (X : Obj) → X ⇒ X ×ᶜ X
δ X = ⟨ id , id ⟩

δ-mono : ∀ {Γ} (g h : Γ ⇒ X) → δ X ∘ g ≈ δ X ∘ h → g ≈ h
δ-mono {X} g h eq = begin
  g                ≈⟨ π₁∘δ g ⟨
  π₁ ∘ (δ X ∘ g)   ≈⟨ refl⟩∘⟨ eq ⟩
  π₁ ∘ (δ X ∘ h)   ≈⟨ π₁∘δ h ⟩
  h                ∎
  where
  π₁∘δ : ∀ {Γ} (k : Γ ⇒ X) → π₁ ∘ (δ X ∘ k) ≈ k
  π₁∘δ k = sym-assoc ○ (project₁ ⟩∘⟨refl) ○ identityˡ

Eqₛ : (X : Obj) → Sub (X ×ᶜ X)
Eqₛ X = X , record { mor = δ X ; mono = δ-mono }

⊩-Eq : ∀ {a b : Γ ⇒ X} → ⟨ a , b ⟩ ⊩ Eqₛ X ⇔ a ≈ b
⊩-Eq {a = a} {b} = mk⇔
  (λ (mk⊩ w fac) → begin
     a                  ≈⟨ project₁ ⟨
     π₁ ∘ ⟨ a , b ⟩     ≈⟨ refl⟩∘⟨ fac ⟨
     π₁ ∘ (δ _ ∘ w)     ≈⟨ sym-assoc ○ (project₁ ⟩∘⟨refl) ⟩
     id ∘ w             ≈⟨ (project₂ ⟩∘⟨refl) ⟨
     (π₂ ∘ δ _) ∘ w     ≈⟨ assoc ○ (refl⟩∘⟨ fac) ⟩
     π₂ ∘ ⟨ a , b ⟩     ≈⟨ project₂ ⟩
     b                  ∎)
  (λ a≈b → mk⊩ a (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (identityˡ ○ a≈b)))
