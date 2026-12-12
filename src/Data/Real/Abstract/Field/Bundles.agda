{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bundle for ordered Heyting fields, in the style of
-- Algebra.Apartness.Bundles; it projects to stdlib's HeytingField,
-- CommutativeRing, Ring, Semiring, RawSemiring, StrictPartialOrder,
-- Poset and ApartnessRelation, and to the pseudo-order bundles.
------------------------------------------------------------------------

module Data.Real.Abstract.Field.Bundles where

open import Level using (suc; _⊔_)
open import Algebra.Core using (Op₁; Op₂)
open import Algebra.Bundles
  using (CommutativeRing; Ring; Semiring; RawSemiring)
open import Algebra.Apartness.Bundles using (HeytingField)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles
  using (StrictPartialOrder; Poset; ApartnessRelation)

open import Data.Real.Abstract.Order.Bundles
  using (PseudoOrder; ApartnessPseudoOrder)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
import Data.Real.Abstract.Field.Properties as Properties

record OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  infix  4 _≈_ _#_ _<_
  infixl 7 _*_
  infixl 6 _+_
  infix  8 -_
  field
    Carrier                : Set c
    _≈_                    : Rel Carrier ℓ₁
    _#_                    : Rel Carrier ℓ₂
    _<_                    : Rel Carrier ℓ₃
    _+_                    : Op₂ Carrier
    _*_                    : Op₂ Carrier
    -_                     : Op₁ Carrier
    0#                     : Carrier
    1#                     : Carrier
    isOrderedHeytingField  : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_

  open IsOrderedHeytingField isOrderedHeytingField public
    hiding (module Eq)

  open Properties isOrderedHeytingField public

  heytingField : HeytingField c ℓ₁ ℓ₂
  heytingField = record { isHeytingField = isHeytingField }

  commutativeRing : CommutativeRing c ℓ₁
  commutativeRing = record { isCommutativeRing = isCommutativeRing }

  open HeytingField heytingField public
    using (apartnessRelation)

  open CommutativeRing commutativeRing public
    using (ring; semiring)

  open Semiring semiring public using (rawSemiring)

  apartnessPseudoOrder : ApartnessPseudoOrder c ℓ₁ ℓ₂ ℓ₃
  apartnessPseudoOrder = record { isApartnessPseudoOrder = isApartnessPseudoOrder }

  pseudoOrder : PseudoOrder c ℓ₁ ℓ₃
  pseudoOrder = record { isPseudoOrder = isPseudoOrder }

  strictPartialOrder : StrictPartialOrder c ℓ₁ ℓ₃
  strictPartialOrder = record { isStrictPartialOrder = isStrictPartialOrder }

  poset : Poset c ℓ₁ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

  open StrictPartialOrder strictPartialOrder public using (module Eq)
