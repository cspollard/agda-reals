{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Properties of pseudo-orders (Troelstra–van Dalen, Def. 5.2.1 and
-- §5.2; Bridges–Vîță, §2.1). Every pseudo-order carries the canonical
-- apartness  x < y ∨ y < x,  and with it the order can be tested
-- against stdlib's apartness relations.
--
-- x ≤ y is ¬ (y < x), so a ≤ goal may use a ¬¬ hypothesis, and with
--
--   ≤⊎>-¬¬   ¬¬ (x ≤ y ⊎ y < x)
--   ¬¬-≤     ¬¬ P → (P → x ≤ y) → x ≤ y
--
-- one may split on the order wherever the goal is a ≤.
------------------------------------------------------------------------

module Data.Real.Abstract.Order.Properties where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (id)
open import Function.Bundles using (mk⇔)
open import Relation.Nullary.Negation using (DoubleNegation)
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

-- Case splits on the order under double negation.
module _ {a ℓ ℓ₂} {A : Set a} {_≈_ : Rel A ℓ} {_<_ : Rel A ℓ₂}
         (P : IsPseudoOrder _≈_ _<_) where

  open IsPseudoOrder P using (_≤_)

  ≤⊎>-¬¬ : ∀ x y → DoubleNegation (x ≤ y ⊎ y < x)
  ≤⊎>-¬¬ x y k = k (inj₁ (λ y<x → k (inj₂ y<x)))

  ¬¬-≤ : ∀ {p} {Q : Set p} {x y} → DoubleNegation Q → (Q → x ≤ y) → x ≤ y
  ¬¬-≤ nnq f y<x = nnq (λ q → f q y<x)
