{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: Bishop's reals with an exponential.
--
-- The series exp (Categories.Object.Reals.Analysis.Exp), computed in
-- Setoids 0ℓ 0ℓ, where Bishop's reals are Cauchy reals
-- (Data.Real.Bishop.Instances), read back as an external IsExp
-- (Reals.Instance.Setoids.Exp). It depends on the categorical layer,
-- so it is not under Data.Real (`make layout`).
------------------------------------------------------------------------

module Reals.Instance.Setoids.BishopExp where

open import Level using (0ℓ)

open import Data.Real.Bishop.Instances
  using (cauchyReals; isPseudoOrderedLattice)
open import Data.Real.Bishop.Base using (_⊔_; _⊓_)
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithExp; OrderedHeytingFieldWithNaturalExp)
import Data.Real.Specification.Bundles as Spec
import Reals.Instance.Setoids.Exp as Exp

private
  module X = Exp cauchyReals
  module S = X.Series _⊔_ _⊓_ isPseudoOrderedLattice

-- exp on Bishop's reals
exp = S.expₚ

orderedHeytingFieldWithExp : OrderedHeytingFieldWithExp 0ℓ 0ℓ 0ℓ 0ℓ
orderedHeytingFieldWithExp = record
  { orderedHeytingField = Spec.CauchyReals.orderedHeytingField cauchyReals
  ; exp                 = S.expₚ
  ; isExp               = S.isExp
  }

orderedHeytingFieldWithNaturalExp : OrderedHeytingFieldWithNaturalExp 0ℓ 0ℓ 0ℓ 0ℓ
orderedHeytingFieldWithNaturalExp = record
  { orderedHeytingField = Spec.CauchyReals.orderedHeytingField cauchyReals
  ; exp                 = S.expₚ
  ; isNaturalExp        = S.isNaturalExp
  }
