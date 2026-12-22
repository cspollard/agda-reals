{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's reals are Dedekind reals in Setoids: the model of
-- Categories.Object.Reals.Specification.DedekindReals over SetoidsQ
-- (PLAN.md M24).  The ordered field is the one of
-- Reals.Instance.Setoids.Cauchy, so in Setoids the Cauchy and Dedekind
-- reals coincide.
--
-- The argument is Reals.Instance.Setoids.DedekindCuts; here only the
-- fact about SetoidsQ that it asks for: every element p is (a − b)/(d+1),
-- read off the representation of p (Rationals.diff-fraction).
------------------------------------------------------------------------

module Reals.Instance.Setoids.Dedekind where

open import Level using (0ℓ)

open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)

import Data.Real.Bishop.Instances.Complete as Bishop
open import Reals.Instance.Setoids.External.CauchyReals Bishop.cauchyReals
  using (orderedField; isArchimedean)
open import Reals.Instance.Setoids.DedekindCuts using (module Cuts)
open import Reals.Instance.Setoids.NaturalNumbers 0ℓ using (Setoids-PNNO)
open import Reals.Instance.Setoids.Rationals 0ℓ using (module SetoidsQ)
open import Categories.Internal.Instance.Setoids 0ℓ using (pt)
open import Categories.Object.OrderedField (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)
  using (cartesian)
import Categories.Object.Reals.Specification (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as S

module SQ = SetoidsQ

private
  fraction : ∀ p → SQ.Fraction SQ.ℚ-ring (pt {SQ.Q} p)
  fraction p = SQ.diff-fraction (pt p)

open Cuts SQ.ℚ-ring SQ.isRationals fraction using (isDedekindComplete) public

dedekindReals : S.DedekindReals SQ.isRationals
dedekindReals = record
  { orderedField       = orderedField
  ; isArchimedean      = isArchimedean
  ; isDedekindComplete = isDedekindComplete
  }
