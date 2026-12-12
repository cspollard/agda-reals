{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's pointwise max and min make _<_ a pseudo-ordered lattice.
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Lattice where

open import Level using (0ℓ)

open import Data.Real.Bishop.Base using (ℝ; _≃_; _<_; _⊔_; _⊓_)
open import Data.Real.Bishop.Properties.Order
  using (⊔-cong; ⊓-cong; ≤⇒≯)
open import Data.Real.Bishop.Properties.Lattice
  using (x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y; ⊔-<-split; ⊓-<-split)
open import Data.Real.Bishop.Instances.Order using (isPseudoOrder)
open import Data.Real.Abstract.Lattice.Structures _≃_
  using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Lattice.Bundles using (PseudoOrderedLattice)

isPseudoOrderedLattice : IsPseudoOrderedLattice _<_ _⊔_ _⊓_
isPseudoOrderedLattice = record
  { isPseudoOrder = isPseudoOrder
  ; ⊔-cong        = ⊔-cong
  ; ⊓-cong        = ⊓-cong
  ; x≤x⊔y         = λ x y → ≤⇒≯ (x≤x⊔y x y)
  ; y≤x⊔y         = λ x y → ≤⇒≯ (y≤x⊔y x y)
  ; ⊔-<-split     = λ {x} {y} {z} → ⊔-<-split {x} {y} {z}
  ; x⊓y≤x         = λ x y → ≤⇒≯ (x⊓y≤x x y)
  ; x⊓y≤y         = λ x y → ≤⇒≯ (x⊓y≤y x y)
  ; ⊓-<-split     = λ {x} {y} {z} → ⊓-<-split {x} {y} {z}
  }

pseudoOrderedLattice : PseudoOrderedLattice 0ℓ 0ℓ 0ℓ
pseudoOrderedLattice = record { isPseudoOrderedLattice = isPseudoOrderedLattice }
