{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Subobjects, forcing and covers: the vocabulary shared by the lattice
-- of subobjects and the internal logic (Johnstone, Elephant A1.3, D1.2).
--
-- A generalised element a : Γ ⇒ X forces φ : Sub X when a factors
-- through the mono of φ. Subobject inclusion is forcing by the generic
-- element: φ ≤ₛ ψ iff ιₛ φ ⊩ ψ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Subobject.Base
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; proj₁; proj₂; _,_)
open import Relation.Binary.Bundles using (Poset)

open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.Slice 𝒞 using (Slice⇒; slicearr)
open import Categories.Morphism 𝒞 using (_↣_; Mono)
open import Categories.Morphism.Reasoning 𝒞
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)
open import Categories.Object.Subobject 𝒞 using (Subobjects)

open import Categories.Internal.Image regular using (cover-lift)

open Category 𝒞
open HomReasoning
open _↣_
open Cocartesian (Extensive.cocartesian extensive) using (_+_; [_,_])

private
  variable
    Γ Δ X : Obj

------------------------------------------------------------------------
-- Subobjects

-- The carrier of agda-categories' poset; it is definitionally
-- Σ[ A ∈ Obj ] (A ↣ X), so the projections below compute.
Sub : Obj → Set (o ⊔ ℓ ⊔ e)
Sub X = Poset.Carrier (Subobjects X)

domₛ : Sub X → Obj
domₛ = proj₁

ιₛ : (S : Sub X) → domₛ S ⇒ X
ιₛ S = mor (proj₂ S)

ιₛ-mono : (S : Sub X) → Mono (ιₛ S)
ιₛ-mono S = mono (proj₂ S)

infix 4 _≤ₛ_ _≅ₛ_

_≤ₛ_ : Sub X → Sub X → Set (ℓ ⊔ e)
_≤ₛ_ {X} = Poset._≤_ (Subobjects X)

_≅ₛ_ : Sub X → Sub X → Set (ℓ ⊔ e)
_≅ₛ_ {X} = Poset._≈_ (Subobjects X)

module _ {X : Obj} where
  open Poset (Subobjects X) public
    using () renaming (refl to ≤ₛ-refl; trans to ≤ₛ-trans; antisym to ≤ₛ-antisym;
                       reflexive to ≅ₛ⇒≤ₛ; isPartialOrder to ≤ₛ-isPartialOrder;
                       isEquivalence to ≅ₛ-isEquivalence)
  open Poset.Eq (Subobjects X) public
    using () renaming (refl to ≅ₛ-refl; sym to ≅ₛ-sym; trans to ≅ₛ-trans)

------------------------------------------------------------------------
-- Forcing

infix 4 _⊩_

record _⊩_ (a : Γ ⇒ X) (φ : Sub X) : Set (ℓ ⊔ e) where
  constructor mk⊩
  field
    witness : Γ ⇒ domₛ φ
    factors : ιₛ φ ∘ witness ≈ a

open _⊩_ public

⊩-resp-≈ : ∀ {a b : Γ ⇒ X} {φ} → a ≈ b → a ⊩ φ → b ⊩ φ
⊩-resp-≈ a≈b (mk⊩ w fac) = mk⊩ w (fac ○ a≈b)

⊩-stable : ∀ {a : Γ ⇒ X} {φ} (g : Δ ⇒ Γ) → a ⊩ φ → a ∘ g ⊩ φ
⊩-stable g (mk⊩ w fac) = mk⊩ (w ∘ g) (pullˡ fac)

-- The generic element of φ.
⊩-ι : (φ : Sub X) → ιₛ φ ⊩ φ
⊩-ι φ = mk⊩ id identityʳ

⊩-≤ : ∀ {a : Γ ⇒ X} {φ ψ} → φ ≤ₛ ψ → a ⊩ φ → a ⊩ ψ
⊩-≤ (slicearr {h} △) (mk⊩ w fac) = mk⊩ (h ∘ w) (pullˡ △ ○ fac)

⊩⇒≤ : ∀ {φ ψ : Sub X} → ιₛ φ ⊩ ψ → φ ≤ₛ ψ
⊩⇒≤ (mk⊩ w fac) = slicearr fac

≤⇒⊩ : ∀ {φ ψ : Sub X} → φ ≤ₛ ψ → ιₛ φ ⊩ ψ
≤⇒⊩ {φ = φ} p = ⊩-≤ p (⊩-ι φ)

⊩-≅ : ∀ {a : Γ ⇒ X} {φ ψ} → φ ≅ₛ ψ → a ⊩ φ → a ⊩ ψ
⊩-≅ {φ = φ} {ψ} eq = ⊩-≤ {φ = φ} {ψ} (≅ₛ⇒≤ₛ eq)

-- The witness is unique, since ιₛ φ is mono.
⊩-witness-unique : ∀ {a : Γ ⇒ X} {φ} (p q : a ⊩ φ) → witness p ≈ witness q
⊩-witness-unique {φ = φ} p q = ιₛ-mono φ _ _ (factors p ○ ⟺ (factors q))

------------------------------------------------------------------------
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

-- Local character: forcing can be checked on a cover.
⊩-local′ : ∀ {Γ′} {a : Γ ⇒ X} {φ} {c : Γ′ ⇒ Γ} → RegularEpi c → a ∘ c ⊩ φ → a ⊩ φ
⊩-local′ {φ = φ} r (mk⊩ w fac) =
  let (d , _ , ιd≈a) = cover-lift r (ιₛ-mono φ) fac in mk⊩ d ιd≈a

⊩-local : ∀ {a : Γ ⇒ X} {φ} (c : Cover Γ) → a ∘ Cover.cover c ⊩ φ → a ⊩ φ
⊩-local c = ⊩-local′ (Cover.covers c)
