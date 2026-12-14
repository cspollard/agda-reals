{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- DRAFT: restore --safe and drop the last flag when the holes are filled

------------------------------------------------------------------------
-- TYPES-FIRST DRAFT (PLAN.md, power-series milestone, step 2).
-- Entire power series  Σ c n * x ^ n  over the abstract field, with
-- termwise derivative and antiderivative.
--
--   IsEntire c      for every K, Σ ∣ c n ∣ * K ^ n is absolutely summable
--   eval E x        the sum at x          (summable at every x by comparison)
--   deriv c         (deriv c) n = (n + 1) * c (n + 1)
--   integ c         (integ c) 0 = 0,  (integ c) (n + 1) = c n * 1/[1+ n ]
--
-- Headline theorems:  deriv and integ preserve IsEntire;
-- eval (deriv E) is the derivative of eval E on every [ l , u ]
-- (IsDerivative, Data.Real.Abstract.Derivative.Base); hence
-- eval (integ E) has derivative eval E, with no integration theory.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.PowerSeries.Entire
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete; 1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.PowerSeries.Sum F L

-- the terms at x
term : (ℕ → A) → A → ℕ → A
term c x n = c n * (x ^ n)

record IsEntire (c : ℕ → A) : Set (a ⊔ˡ ℓ₃) where
  field
    summable : ∀ K → IsAbsSummable (λ n → ∣ c n ∣ * (fromℕ K ^ n))

deriv : (ℕ → A) → ℕ → A
deriv c n = fromℕ (suc n) * c (suc n)

integ : (ℕ → A) → ℕ → A
integ c zero    = 0#
integ c (suc n) = c n * 1/[1+ n ]

module Entire (arch : IsArchimedean) (C : IsCauchyComplete) where
  open Sums arch C

  -- summability at a point, by comparison with K ≥ ∣ x ∣
  term-summable : ∀ {c} → IsEntire c → ∀ x → IsAbsSummable (term c x)
  term-summable = ?

  eval : ∀ {c} → IsEntire c → A → A
  eval E x = Σ∞ (term-summable E x)

  deriv-entire : ∀ {c} → IsEntire c → IsEntire (deriv c)
  deriv-entire = ?
  integ-entire : ∀ {c} → IsEntire c → IsEntire (integ c)
  integ-entire = ?

  -- algebra of coefficients:  deriv (integ c) ≈ c  pointwise
  deriv-integ : ∀ c n → deriv (integ c) n ≈ c n
  deriv-integ = ?

  -- congruence in the coefficients
  eval-cong : ∀ {c d} (E : IsEntire c) (E′ : IsEntire d) → (∀ n → c n ≈ d n) → ∀ x → eval E x ≈ eval E′ x
  eval-cong = ?

  -- headline: termwise differentiation on every compact interval
  entire-derivative : ∀ {c} (E : IsEntire c) l u → IsDerivative l u (eval E) (eval (deriv-entire E))
  entire-derivative = ?

  -- headline: the antiderivative
  integ-derivative : ∀ {c} (E : IsEntire c) l u → IsDerivative l u (eval (integ-entire E)) (eval E)
  integ-derivative = ?
