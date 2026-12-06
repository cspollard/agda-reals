{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- In Setoids, Bishop's reals (M6, Reals.Instance.Setoids.Cauchy) and the
-- quotient construction (M8, Reals.Instance.Setoids.CauchyConstruction)
-- are both Cauchy reals objects over the same rationals object, so they
-- are isomorphic as ordered fields (Uniqueness.cauchy-unique), by the
-- unique maps between them.
------------------------------------------------------------------------

module Reals.Instance.Setoids.Comparison where

open import Level using (0ℓ)

open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)

open import Reals.Instance.Setoids.NaturalNumbers 0ℓ using (Setoids-PNNO)
open import Reals.Instance.Setoids.Rationals 0ℓ using (module SetoidsQ)
import Reals.Instance.Setoids.Cauchy as Bishop
import Reals.Instance.Setoids.CauchyConstruction 0ℓ as Quotient
import Categories.Object.Reals.Specification (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as S
open import Categories.Object.OrderedField (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) using (_≅ᴼ_)
open import Categories.Object.Reals.Properties.Uniqueness (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO
  using (cauchy-unique)

bishop≅quotient : S.CauchyReals.orderedField Bishop.cauchyReals ≅ᴼ
                  S.CauchyReals.orderedField Quotient.cauchyReals
bishop≅quotient = cauchy-unique SetoidsQ.isRationals Bishop.cauchyReals Quotient.cauchyReals
