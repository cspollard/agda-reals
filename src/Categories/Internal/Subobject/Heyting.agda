{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- Heyting categories: a coherent category in which every reindexing f^*
-- has a right adjoint ∀_f (Johnstone, Elephant A1.4.10–13).
--
-- Implication is derived, S ⇨ T = ∀_{ι S} (ι S)^* T (Elephant A1.4.13),
-- making each Sub X a Heyting algebra. Toposes and regular LCCCs (for
-- example Setoids) are Heyting categories.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Subobject.Heyting
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Function.Bundles using (_⇔_)
open import Relation.Binary.Lattice using (IsHeytingAlgebra)

open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Internal.Subobject.Lattice regular extensive

open Category 𝒞

private
  variable
    X Y : Obj

record HeytingSubobjects : Set (o ⊔ ℓ ⊔ e) where
  field
    ∀ₛ    : (f : X ⇒ Y) → Sub X → Sub Y
    -- f^* ⊣ ∀_f
    ^*⊣∀ : ∀ (f : X ⇒ Y) {S T} → f ^* S ≤ₛ T ⇔ S ≤ₛ ∀ₛ f T

module HeytingSubobjects-Properties (H : HeytingSubobjects) where
  open HeytingSubobjects H

  infixr 5 _⇨ₛ_

  _⇨ₛ_ : Sub X → Sub X → Sub X
  _⇨ₛ_ = {!!}

  ¬ₛ_ : Sub X → Sub X
  ¬ₛ S = S ⇨ₛ ⊥ₛ

  ∀-mono : ∀ (f : X ⇒ Y) {S T} → S ≤ₛ T → ∀ₛ f S ≤ₛ ∀ₛ f T
  ∀-mono = {!!}

  Sub-isHeytingAlgebra : IsHeytingAlgebra (_≅ₛ_ {X}) _≤ₛ_ _∨ₛ_ _∧ₛ_ _⇨ₛ_ ⊤ₛ ⊥ₛ
  Sub-isHeytingAlgebra = {!!}

  -- Stability under reindexing
  ^*-⇨ : ∀ (f : X ⇒ Y) {S T} → f ^* (S ⇨ₛ T) ≅ₛ f ^* S ⇨ₛ f ^* T
  ^*-⇨ = {!!}

  ∀-Beck–Chevalley : ∀ {A B C} {f : A ⇒ B} {g : C ⇒ B} (p : Pullback f g) {S} →
                     g ^* ∀ₛ f S ≅ₛ ∀ₛ (Pullback.p₂ p) (Pullback.p₁ p ^* S)
  ∀-Beck–Chevalley = {!!}
