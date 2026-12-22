{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Kripke–Joyal semantics over generalised elements (Johnstone, Elephant
-- D1.2 and A1.4; Mac Lane–Moerdijk VI.6–7; Shulman, Stack semantics).
--
-- A predicate on X is a subobject φ of X. A generalised element
-- a : Γ ⇒ X forces φ, a ⊩ φ, when a factors through φ. The clauses
-- below characterise forcing of each connective by covers of the stage
-- Γ: this is how axioms with ∨ and ∃ (cotransitivity, Archimedes) are
-- stated and checked in the specification and the Dedekind construction.
--
-- This module collects the logic in one place. It is proved where the
-- pieces are built:
--
--   Subobject.Base      _⊩_, ⊩-resp-≈, ⊩-stable, ⊩-≤, ⊩-≅, ⊩⇒≤, ≤⇒⊩,
--                       ⊩-witness-unique, Cover, BinaryCover, ⊩-local
--   Subobject.Lattice   ⊩-^*, ⊩-⊤, ⊩-∧, ⊩-⊥, ⊩-∨, ⊩-∃, ⊩-ext;
--                       ^*-cong, ∃-mono, ∃-cong, ∃-id, ∃-∘, …
--   Subobject.Heyting   ⊩-⇨, ⊩-∀, ⊩-⇨-now, ⊩-∀-now; ∀-cong, ∀-id, ∀-∘
--                       (in HeytingSubobjects-Properties)
--   Cover               idᶜ, _⊙_, _⊙ᵇ_, swapᵇ, pullback-cover (PulledBack),
--                       descend, cover-epi
--   Local               ⊩-glue, glue⟨⟩, ⊩-later, ⊩-local⟨⟩,
--                       initial-local, initial-glue; Stable (≈-Stable,
--                       Locally-Stable, Refute-Stable);
--                       Locally (pureᴸ mapᴸ _>>=ᴸ_ restrictᴸ joinᴸ
--                       zipᴸ bothᴸ), Descends (runᴸ recᴸ), ⊩-∃-elim;
--                       Refute (mapᴿ initial⇒Refute)
--
-- Equality (the diagonal), the forcing clause of ¬ and reindexing along
-- k ⁂ id at a pair (⊩-⁂) are defined here.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Logic
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)

open import Categories.Internal.Subobject.Lattice regular extensive public
open import Categories.Internal.Subobject.Heyting regular extensive public
open import Categories.Internal.Cover regular extensive public
open import Categories.Internal.Local regular extensive public

open Category 𝒞
open Category.HomReasoning 𝒞
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)

private
  variable
    Γ X : Obj

------------------------------------------------------------------------
-- Reindexing along k ⁂ id, at a pair of elements.

⊩-⁂ : ∀ {Γ′ Δ} {φ : Sub (Γ ×ᶜ X)} (k : Γ′ ⇒ Γ) (g : Δ ⇒ Γ′) (q : Δ ⇒ X) →
      ⟨ g , q ⟩ ⊩ (k ⁂ id) ^* φ ⇔ ⟨ k ∘ g , q ⟩ ⊩ φ
⊩-⁂ {φ = φ} k g q = mk⇔ (λ p → ⊩-resp-≈ {φ = φ} eq (to (⊩-^* _ {φ}) p))
                         (λ p → from (⊩-^* _ {φ}) (⊩-resp-≈ {φ = φ} (⟺ eq) p))
  where
  eq : (k ⁂ id) ∘ ⟨ g , q ⟩ ≈ ⟨ k ∘ g , q ⟩
  eq = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ Equiv.refl identityˡ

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

------------------------------------------------------------------------
-- Negation forces as refutation: a ⊩ ¬ φ when φ holds of a only at
-- initial stages (Elephant D1.2.13; Shulman, Stack semantics, §7).

module _ (H : HeytingSubobjects) where
  open HeytingSubobjects-Properties H using (¬ₛ_; ⊩-⇨)

  ⊩-¬ : ∀ {a : Γ ⇒ X} {φ : Sub X} → a ⊩ ¬ₛ φ ⇔ Refute (λ k → a ∘ k ⊩ φ)
  ⊩-¬ {a = a} {φ} = mk⇔
    (λ p → refuted λ k x → to (⊩-⊥ {a = a ∘ k}) (to (⊩-⇨ {a = a} {φ = φ} {⊥ₛ}) p k x))
    (λ r → from (⊩-⇨ {a = a} {φ = φ} {⊥ₛ}) λ k x → from (⊩-⊥ {a = a ∘ k}) (refuteᴿ r k x))
