{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pseudo-ordered lattices: a pseudo-order (Troelstra–van Dalen,
-- Def. 5.2.1) with binary join and meet that are the least upper and
-- greatest lower bounds in the constructive sense of Bridges–Vîță,
-- Techniques of Constructive Analysis, §2.1:
--
--   x ≤ x ⊔ y,   y ≤ x ⊔ y,   z < x ⊔ y → z < x ∨ z < y
--   x ⊓ y ≤ x,   x ⊓ y ≤ y,   x ⊓ y < z → x < z ∨ y < z
--
-- where  x ≤ y  is  ¬ y < x.  No apartness relation is needed. From the
-- axioms the semilattice laws and distributivity are derived in
-- Data.Real.Abstract.Lattice.Properties.
------------------------------------------------------------------------

open import Relation.Binary.Core using (Rel)

module Data.Real.Abstract.Lattice.Structures
  {a ℓ} {A : Set a} (_≈_ : Rel A ℓ) where

open import Level renaming (_⊔_ to _⊔ˡ_)
open import Algebra.Core using (Op₂)
open import Algebra.Definitions using (Congruent₂)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Abstract.Order.Structures using (IsPseudoOrder)

record IsPseudoOrderedLattice {ℓ₂} (_<_ : Rel A ℓ₂) (_⊔_ _⊓_ : Op₂ A)
                              : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₂) where
  field
    isPseudoOrder : IsPseudoOrder _≈_ _<_
    ⊔-cong        : Congruent₂ _≈_ _⊔_
    ⊓-cong        : Congruent₂ _≈_ _⊓_
    x≤x⊔y         : ∀ x y → ¬ (x ⊔ y) < x
    y≤x⊔y         : ∀ x y → ¬ (x ⊔ y) < y
    ⊔-<-split     : ∀ {x y z} → z < (x ⊔ y) → z < x ⊎ z < y
    x⊓y≤x         : ∀ x y → ¬ x < (x ⊓ y)
    x⊓y≤y         : ∀ x y → ¬ y < (x ⊓ y)
    ⊓-<-split     : ∀ {x y z} → (x ⊓ y) < z → x < z ⊎ y < z

  open IsPseudoOrder isPseudoOrder public
