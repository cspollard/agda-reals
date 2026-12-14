{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- DRAFT: restore --safe and drop the last flag when the holes are filled

------------------------------------------------------------------------
-- TYPES-FIRST DRAFT (PLAN.md, power-series milestone, step 3).
-- The error function as the antiderivative power series of the Gaussian.
--
--   erf₀ x = Σ (-1)^k x^(2k+1) / (k! (2k+1))       (= ∫₀ˣ exp (- t²) dt)
--   erf x  = κ * erf₀ x   with  κ * √π = 2          (κ = 2/√π)
--
-- gcoef is the coefficient sequence of exp (- x²) (no division proofs:
-- only the numbers 1/[1+ k ]); erf₀'s coefficients are  integ gcoef.
-- Design choice: exp is a parameter with its series model, as sin and cos
-- are in Trig.Series; κ is a parameter with its specification, as no
-- division is built into IsSqrt.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Root.Structures using (IsSqrt)

module Data.Real.Abstract.Erf
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Base using (⌊_/2⌋)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete; 1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing)
open import Data.Real.Abstract.Series.Standard F L using (expTerm)
open import Data.Real.Abstract.Series.Convergence F L using (Converges)
open import Data.Real.Abstract.PowerSeries.Entire F L

-- coefficients of exp (- x²):  g (2k) = (-1)^k / k!,  g (2k+1) = 0
gcoef : ℕ → A
gcoef zero            = 1#
gcoef (suc zero)      = 0#
gcoef (suc (suc n))   = - (gcoef n * 1/[1+ ⌊ n /2⌋ ])

-- coefficients of erf₀
ecoef : ℕ → A
ecoef = integ gcoef

module Erfs (arch : IsArchimedean) (C : IsCauchyComplete)
            {exp : A → A} (N : IsNaturalExp F exp)
            (exp-series : ∀ x → Converges (expTerm x) (exp x))
            {√_ : A → A} (S : IsSqrt F L √_) (π : A) (0<π : 0# < π)
            (κ : A) (κ-spec : (κ * (√ π)) ≈ (1# + 1#)) where
  open Entire arch C

  gcoef-entire : IsEntire gcoef
  gcoef-entire = ?

  ecoef-entire : IsEntire ecoef
  ecoef-entire = integ-entire gcoef-entire

  erf₀ : A → A
  erf₀ = eval ecoef-entire

  erf : A → A
  erf x = κ * erf₀ x

  -- the Gaussian series is exp (- x²)
  gauss : ∀ x → eval gcoef-entire x ≈ exp (- (x * x))
  gauss = ?

  erf₀-0 : erf₀ 0# ≈ 0#
  erf₀-0 = ?
  erf₀-odd : ∀ x → erf₀ (- x) ≈ (- erf₀ x)
  erf₀-odd = ?

  -- headline: erf′ = κ * exp (- x²) on every compact interval
  erf-derivative : ∀ l u → IsDerivative l u erf (λ x → κ * exp (- (x * x)))
  erf-derivative = ?

  -- strictly increasing (erf′ > 0 as κ > 0) and uniformly continuous
  κ-pos : 0# < κ
  κ-pos = ?
  erf-increasing : ∀ l u → IsStrictlyIncreasing l u erf
  erf-increasing = ?
  erf-uc : ∀ l u → IsUniformlyContinuous l u erf
  erf-uc l u = IsStrictlyIncreasing.uc (erf-increasing l u)
