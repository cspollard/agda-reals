{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bundles for pseudo-orders, in the style of Relation.Binary.Bundles.
------------------------------------------------------------------------

module Data.Real.Abstract.Order.Bundles where

open import Level using (suc; _⊔_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles
  using (StrictPartialOrder; Poset; ApartnessRelation)

open import Data.Real.Abstract.Order.Structures

record PseudoOrder c ℓ₁ ℓ₂ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂)) where
  infix 4 _≈_ _<_
  field
    Carrier       : Set c
    _≈_           : Rel Carrier ℓ₁
    _<_           : Rel Carrier ℓ₂
    isPseudoOrder : IsPseudoOrder _≈_ _<_

  open IsPseudoOrder isPseudoOrder public
    hiding (module Eq)

  strictPartialOrder : StrictPartialOrder c ℓ₁ ℓ₂
  strictPartialOrder = record { isStrictPartialOrder = isStrictPartialOrder }

  poset : Poset c ℓ₁ ℓ₂
  poset = record { isPartialOrder = ≤-isPartialOrder }

  open StrictPartialOrder strictPartialOrder public using (module Eq)

record ApartnessPseudoOrder c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  infix 4 _≈_ _#_ _<_
  field
    Carrier                : Set c
    _≈_                    : Rel Carrier ℓ₁
    _#_                    : Rel Carrier ℓ₂
    _<_                    : Rel Carrier ℓ₃
    isApartnessPseudoOrder : IsApartnessPseudoOrder _≈_ _#_ _<_

  open IsApartnessPseudoOrder isApartnessPseudoOrder public
    hiding (module Eq)

  pseudoOrder : PseudoOrder c ℓ₁ ℓ₃
  pseudoOrder = record { isPseudoOrder = isPseudoOrder }

  strictPartialOrder : StrictPartialOrder c ℓ₁ ℓ₃
  strictPartialOrder = record { isStrictPartialOrder = isStrictPartialOrder }

  poset : Poset c ℓ₁ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

  apartnessRelation : ApartnessRelation c ℓ₁ ℓ₂
  apartnessRelation = record { isApartnessRelation = isApartnessRelation }

  open StrictPartialOrder strictPartialOrder public using (module Eq)
