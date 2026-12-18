{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The rationals object (Categories.Object.Rationals), in Setoids (SetoidsQ). Kept apart from
-- NaturalNumbers so that importing Setoids-PNNO does not pull in
-- Categories.Object.Rationals.
------------------------------------------------------------------------

open import Level using (Level)

module Reals.Instance.Setoids.Rationals (ℓ : Level) where

open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Reals.Instance.Setoids.NaturalNumbers ℓ using (Setoids-PNNO)
import Categories.Object.Rationals

module SetoidsQ = Categories.Object.Rationals (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO
