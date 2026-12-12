{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bundles for pseudo-ordered lattices, in the style of
-- Algebra.Lattice.Bundles; they project to stdlib's StrictPartialOrder,
-- Poset, Lattice and DistributiveLattice.
------------------------------------------------------------------------

module Data.Real.Abstract.Lattice.Bundles where

open import Level using (suc) renaming (_⊔_ to _⊔ˡ_)
open import Algebra.Core using (Op₂)
open import Algebra.Lattice.Bundles using (Lattice; DistributiveLattice)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (StrictPartialOrder; Poset)

open import Data.Real.Abstract.Order.Bundles using (PseudoOrder)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
import Data.Real.Abstract.Lattice.Properties as Properties

record PseudoOrderedLattice c ℓ₁ ℓ₂ : Set (suc (c ⊔ˡ ℓ₁ ⊔ˡ ℓ₂)) where
  infix 4 _≈_ _<_
  field
    Carrier                : Set c
    _≈_                    : Rel Carrier ℓ₁
    _<_                    : Rel Carrier ℓ₂
    _⊔_                    : Op₂ Carrier
    _⊓_                    : Op₂ Carrier
    isPseudoOrderedLattice : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_

  open IsPseudoOrderedLattice isPseudoOrderedLattice public
    hiding (module Eq)

  pseudoOrder : PseudoOrder c ℓ₁ ℓ₂
  pseudoOrder = record { isPseudoOrder = isPseudoOrder }

  open PseudoOrder pseudoOrder public
    using (module Eq; strictPartialOrder; poset)

  open Properties isPseudoOrderedLattice public

  lattice : Lattice c ℓ₁
  lattice = record { isLattice = isLattice }

  distributiveLattice : DistributiveLattice c ℓ₁
  distributiveLattice = record { isDistributiveLattice = isDistributiveLattice }
