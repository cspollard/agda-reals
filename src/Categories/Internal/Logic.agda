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

open import Data.Product.Base using (_,_; Σ-syntax)
open import Function.Bundles using (_⇔_; mk⇔)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)

open import Categories.Internal.Subobject.Lattice regular extensive public
open import Categories.Internal.Subobject.Heyting regular extensive public
open import Categories.Internal.Image regular using (RegularEpi-∘)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)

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

------------------------------------------------------------------------
-- Covers compose: a cover of a piece of a cover is a cover. This is how
-- several local steps (each ∃ or ∨) chain into one.

idᶜ : Cover Γ
idᶜ = record { cover = id ; covers = id-regular }
  where
  -- id is the coequaliser of id and id.
  id-regular : RegularEpi id
  id-regular = record
    { h = id ; g = id
    ; coequalizer = record
      { equality   = refl
      ; coequalize = λ {_} {k} _ → k
      ; universal  = sym identityʳ
      ; unique     = λ eq → sym identityʳ ○ sym eq
      }
    }
    where open Equiv

infixr 9 _⊙_
_⊙_ : (c : Cover Γ) → Cover (Cover.Γ′ c) → Cover Γ
c ⊙ d = record
  { cover  = Cover.cover c ∘ Cover.cover d
  ; covers = RegularEpi-∘ (Cover.covers d) (Cover.covers c)
  }

------------------------------------------------------------------------
-- Initial stages descend along covers

open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Function.Bundles using (module Equivalence)

initial-local : (c : Cover Γ) → IsInitial (Cover.Γ′ c) → IsInitial Γ
initial-local c i = Equivalence.to ⊩-⊥ (⊩-local {a = id} {φ = ⊥ₛ} c (⊩-initial i))

initial-glue : (c : BinaryCover Γ) → IsInitial (BinaryCover.Γ₁ c) → IsInitial (BinaryCover.Γ₂ c) →
               IsInitial Γ
initial-glue c i₁ i₂ =
  Equivalence.to ⊩-⊥ (⊩-local′ {a = id} {φ = ⊥ₛ} (BinaryCover.covers c)
                 (⊩-[] {a = id} {φ = ⊥ₛ} (⊩-initial i₁) (⊩-initial i₂)))

------------------------------------------------------------------------
-- Descent: an element on a cover that agrees with itself wherever two
-- stages of the cover lie over the same stage of Γ comes from Γ.

open import Categories.Diagram.Coequalizer 𝒞 using (IsCoequalizer)

module _ {X} (c : Cover Γ) where
  private
    module c = Cover c
    module R = RegularEpi c.covers
    module Q = IsCoequalizer R.coequalizer

  descend : (x : c.Γ′ ⇒ X) →
            (∀ {D} (h g : D ⇒ c.Γ′) → c.cover ∘ h ≈ c.cover ∘ g → x ∘ h ≈ x ∘ g) →
            Σ[ y ∈ Γ ⇒ X ] y ∘ c.cover ≈ x
  descend x agree = Q.coequalize (agree R.h R.g Q.equality) , ⟺ Q.universal

  -- Covers are epi.
  cover-epi : ∀ {y z : Γ ⇒ X} → y ∘ c.cover ≈ z ∘ c.cover → y ≈ z
  cover-epi {y} {z} eq = Q.unique {eq = eq′} (⟺ eq) ○ ⟺ (Q.unique {eq = eq′} Equiv.refl)
    where
    eq′ : (z ∘ c.cover) ∘ R.h ≈ (z ∘ c.cover) ∘ R.g
    eq′ = assoc ○ (refl⟩∘⟨ Q.equality) ○ sym-assoc

------------------------------------------------------------------------
-- Covers pull back along any map.

open import Categories.Diagram.Pullback 𝒞 using (Pullback)

pullback-cover : ∀ {Δ} (c : Cover Γ) (g : Δ ⇒ Γ) →
                 Σ[ d ∈ Cover Δ ] Σ[ k ∈ Cover.Γ′ d ⇒ Cover.Γ′ c ] g ∘ Cover.cover d ≈ Cover.cover c ∘ k
pullback-cover c g =
    record { cover  = P.p₂
           ; covers = Regular.pullback-of-regularepi-is-regularepi regular (Cover.cover c) (Cover.covers c) pb }
  , P.p₁ , ⟺ P.commute
  where
  pb = FinitelyComplete.pullback (Regular.finitely-complete regular) (Cover.cover c) g
  module P = Pullback pb
