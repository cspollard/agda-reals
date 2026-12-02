{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- A parametrised natural numbers object in Setoids (absent upstream):
-- ℕ with propositional equality, lifted to level ℓ.
--
-- It is stated for the cartesian structure that Setoids-Regular
-- carries (Setoids-Cartesian), so that it plugs into the M4 modules,
-- which take the cartesian structure from the regular one.
------------------------------------------------------------------------

open import Level using (Level; Lift; lift; lower)

module Reals.Instance.Setoids.NaturalNumbers (ℓ : Level) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (Func)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

𝒮 : Category _ _ _
𝒮 = Setoids ℓ ℓ

cartesian = FinitelyComplete.cartesian (Regular.finitely-complete (Setoids-Regular ℓ))

ℕₛ : Setoid ℓ ℓ
ℕₛ = ≡.setoid (Lift ℓ ℕ)

private
  iterate : ∀ {a} {B : Set a} → (B → B) → ℕ → B → B
  iterate f zero    x = x
  iterate f (suc n) x = f (iterate f n x)

Setoids-PNNO : ParametrizedNNO 𝒮 cartesian
Setoids-PNNO = record
  { N = ℕₛ
  ; isParametrizedNNO = record
    { z = record { to = λ _ → lift zero ; cong = λ _ → ≡.refl }
    ; s = record { to = λ n → lift (suc (lower n)) ; cong = ≡.cong (λ n → lift (suc (lower n))) }
    ; universal = λ {A} {X} f g → record
      { to   = λ (a , n) → iterate (Func.to g) (lower n) (Func.to f a)
      ; cong = {!!}
      }
    ; commute₁ = {!!}
    ; commute₂ = {!!}
    ; unique   = {!!}
    }
  }

------------------------------------------------------------------------
-- The number objects of M4, in Setoids (a check that the parameters
-- line up).

open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
import Categories.Object.Rationals

module SetoidsQ = Categories.Object.Rationals (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO
