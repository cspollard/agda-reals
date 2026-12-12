{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's reals have square roots and n-th roots: the instance of
-- Data.Real.Abstract.Root (existence from the exact intermediate value
-- theorem for the Archimedean Cauchy-complete field of Instances.Complete).
--
--   √_      ℝ → ℝ, total (negative arguments go to 0)
--   isSqrt  its laws: IsSqrt √_
--   root n  the (suc n)-th root, isRoot n : IsRoot n (root n)
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Root where

open import Data.Nat.Base using (ℕ)

open import Data.Real.Bishop.Base using (ℝ)
open import Data.Real.Bishop.Instances.Field using (isOrderedHeytingField)
open import Data.Real.Bishop.Instances.Lattice using (isPseudoOrderedLattice)
open import Data.Real.Bishop.Instances.Complete using (isArchimedean; isCauchyComplete)
open import Data.Real.Abstract.Root.Structures isOrderedHeytingField isPseudoOrderedLattice
  using (IsSqrt; IsRoot)
import Data.Real.Abstract.Root.Existence isOrderedHeytingField isPseudoOrderedLattice as Existence

private
  module R = Existence.Roots isArchimedean isCauchyComplete

root : ℕ → ℝ → ℝ
root = R.root

isRoot : ∀ n → IsRoot n (root n)
isRoot = R.isRoot

√_ : ℝ → ℝ
√_ = R.√_

isSqrt : IsSqrt √_
isSqrt = R.isSqrt
