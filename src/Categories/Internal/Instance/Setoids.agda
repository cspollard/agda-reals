{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- The internal logic of Setoids: a sanity check of the M2 layer.
--
-- Setoids is regular and extensive (agda-categories), and Heyting. A
-- subobject is a setoid embedding, and the logical operations agree
-- with the pointwise ones: x ∈ φ ∨ ψ iff x ∈ φ or x ∈ ψ, and so on.
-- Forcing at a : Γ ⇒ X means every a γ lies in φ.
------------------------------------------------------------------------

open import Level using (Level)

module Categories.Internal.Instance.Setoids (ℓ : Level) where

open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ-syntax; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_)
open import Relation.Binary.Bundles using (Setoid)

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)

𝒮 : Category _ _ _
𝒮 = Setoids ℓ ℓ

open import Categories.Internal.Subobject.Lattice (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Internal.Subobject.Heyting (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)

open Category 𝒮 using (Obj; _⇒_; _∘_)
open Setoid using (Carrier)

private
  variable
    Γ X Y : Obj

------------------------------------------------------------------------
-- Membership

infix 4 _∈_

_∈_ : Carrier X → Sub X → Set ℓ
_∈_ {X} x φ = Σ[ s ∈ Carrier (domₛ φ) ] Setoid._≈_ X (ιₛ φ ⟨$⟩ s) x

-- Forcing is pointwise membership.
⊩⇔∈ : ∀ {a : Γ ⇒ X} {φ} → a ⊩ φ ⇔ (∀ γ → a ⟨$⟩ γ ∈ φ)
⊩⇔∈ = {!!}

------------------------------------------------------------------------
-- Setoids is a Heyting category

Setoids-Heyting : HeytingSubobjects
Setoids-Heyting = {!!}

open HeytingSubobjects Setoids-Heyting
open HeytingSubobjects-Properties Setoids-Heyting

------------------------------------------------------------------------
-- The operations are the pointwise ones

∈-⊤ : ∀ {x : Carrier X} → x ∈ ⊤ₛ {X}
∈-⊤ = {!!}

∈-⊥ : ∀ {x : Carrier X} → x ∈ ⊥ₛ {X} → ⊥
∈-⊥ = {!!}

∈-∧ : ∀ {x : Carrier X} {φ ψ : Sub X} → x ∈ φ ∧ₛ ψ ⇔ (x ∈ φ × x ∈ ψ)
∈-∧ = {!!}

∈-∨ : ∀ {x : Carrier X} {φ ψ : Sub X} → x ∈ φ ∨ₛ ψ ⇔ (x ∈ φ ⊎ x ∈ ψ)
∈-∨ = {!!}

∈-^* : ∀ (f : X ⇒ Y) {x : Carrier X} {φ : Sub Y} → x ∈ f ^* φ ⇔ f ⟨$⟩ x ∈ φ
∈-^* = {!!}

∈-∃ : ∀ (f : X ⇒ Y) {y : Carrier Y} {φ : Sub X} →
      y ∈ ∃ₛ f φ ⇔ (Σ[ x ∈ Carrier X ] (Setoid._≈_ Y (f ⟨$⟩ x) y × x ∈ φ))
∈-∃ = {!!}

∈-⇨ : ∀ {x : Carrier X} {φ ψ : Sub X} → x ∈ φ ⇨ₛ ψ ⇔ (x ∈ φ → x ∈ ψ)
∈-⇨ = {!!}

∈-∀ : ∀ (f : X ⇒ Y) {y : Carrier Y} {φ : Sub X} →
      y ∈ ∀ₛ f φ ⇔ (∀ x → Setoid._≈_ Y (f ⟨$⟩ x) y → x ∈ φ)
∈-∀ = {!!}
