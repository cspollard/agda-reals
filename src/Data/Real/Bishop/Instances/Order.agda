{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's _<_ is a pseudo-order; with _#_ (defined as x < y ⊎ y < x) an
-- apartness pseudo-order.
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Order where

open import Level using (0ℓ)
open import Function.Base using (id)
open import Function.Bundles using (mk⇔)

open import Data.Real.Bishop.Base using (ℝ; _≃_; _<_; _#_)
open import Data.Real.Bishop.Properties.Equality using (≃-isEquivalence)
open import Data.Real.Bishop.Properties.Order
  using (<-resp-≃; <-asym; <-cotrans; ≯⇒≤; ≤-antisym)
open import Data.Real.Abstract.Order.Structures _≃_
  using (IsPseudoOrder; IsApartnessPseudoOrder)
open import Data.Real.Abstract.Order.Bundles
  using (PseudoOrder; ApartnessPseudoOrder)

isPseudoOrder : IsPseudoOrder _<_
isPseudoOrder = record
  { isEquivalence = ≃-isEquivalence
  ; <-resp-≈      = <-resp-≃
  ; asym          = λ {x} {y} → <-asym {x} {y}
  ; cotrans       = <-cotrans
  ; ≤-antisym     = λ {x} {y} y≮x x≮y → ≤-antisym {x} {y} (≯⇒≤ y≮x) (≯⇒≤ x≮y)
  }

isApartnessPseudoOrder : IsApartnessPseudoOrder _#_ _<_
isApartnessPseudoOrder = record
  { isPseudoOrder = isPseudoOrder
  ; #⇔<⊎>         = mk⇔ id id
  }

pseudoOrder : PseudoOrder 0ℓ 0ℓ 0ℓ
pseudoOrder = record { isPseudoOrder = isPseudoOrder }

apartnessPseudoOrder : ApartnessPseudoOrder 0ℓ 0ℓ 0ℓ 0ℓ
apartnessPseudoOrder = record { isApartnessPseudoOrder = isApartnessPseudoOrder }
