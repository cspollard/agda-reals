{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M6 / M13: Bishop's reals are Cauchy reals in Setoids.
--
-- Bishop's reals are an external CauchyReals (Data.Real.Bishop.Instances:
-- Archimedean-derived, Cauchy complete, every element a limit of its
-- rational approximations), and the bridge
-- Reals.Instance.Setoids.External.CauchyReals turns any such structure
-- into a Cauchy reals object in Setoids 0ℓ 0ℓ over SetoidsQ. This module
-- is that bridge applied to Bishop's reals; the proofs on the discrete
-- cover (choices of representatives, limits, natural bounds) are in the
-- bridge.
------------------------------------------------------------------------

module Reals.Instance.Setoids.Cauchy where

import Data.Real.Bishop.Instances as Bishop
open import Reals.Instance.Setoids.External.CauchyReals Bishop.cauchyReals public
  using (orderedField; isArchimedean; isCauchyComplete; isRationallyApproximable; cauchyReals)
