{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Properties of pseudo-orders (Troelstra–van Dalen, Def. 5.2.1 and
-- §5.2; Bridges–Vîță, §2.1). Every pseudo-order carries the canonical
-- apartness  x < y ∨ y < x,  and with it the order can be tested
-- against stdlib's apartness relations.
------------------------------------------------------------------------

module Data.Real.Abstract.Order.Properties where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (id)
open import Function.Bundles using (mk⇔)
open import Relation.Binary.Core using (Rel)

open import Data.Real.Abstract.Order.Structures

module _ {a ℓ ℓ₂} {A : Set a} {_≈_ : Rel A ℓ} {_<_ : Rel A ℓ₂} where

  -- The apartness relation induced by the order.
  canonical : IsPseudoOrder _≈_ _<_ →
              IsApartnessPseudoOrder _≈_ (λ x y → x < y ⊎ y < x) _<_
  canonical isPO = record
    { isPseudoOrder = isPO
    ; #⇔<⊎>         = mk⇔ id id
    }
