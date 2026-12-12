{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M6 / M13: Bishop's reals as an ordered field object in Setoids.
--
-- This is the external-to-internal bridge (Reals.Instance.Setoids.External)
-- applied to Bishop's ordered Heyting field (Data.Real.Bishop.Instances),
-- which is what the hand-built ordered field of M6 used to be. The
-- pointwise lemmas (<⇔, ≤⇔, #⇔, +-pt, ·-pt) and the carrier ℝₛ,
-- ring object ℝᴿ and orderedField come from the bridge.
------------------------------------------------------------------------

module Reals.Instance.Setoids.OrderedField where

open import Data.Real.Bishop.Instances using (orderedHeytingField)
open import Reals.Instance.Setoids.External orderedHeytingField public
