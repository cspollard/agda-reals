{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The headline theorem, in one place.
--
-- Bishop's regular-sequence reals (Data.Real.Bishop, stdlib only), seen
-- as a Cauchy reals object in Setoids 0ℓ 0ℓ, are isomorphic as an
-- ordered field to the quotient construction ℝ = R/Null built from the
-- categorical development (Categories.Object.Reals.Construction.Cauchy).
-- Both are Cauchy reals objects over the same rationals object, so the
-- isomorphism is the one given by Uniqueness.cauchy-unique; see
-- Comparison for the proof.
------------------------------------------------------------------------

module Reals.Instance.Setoids.Headline where

open import Level using (0ℓ)

open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)

open import Reals.Instance.Setoids.NaturalNumbers 0ℓ using (Setoids-PNNO)
import Reals.Instance.Setoids.Cauchy as Bishop
import Reals.Instance.Setoids.CauchyConstruction 0ℓ as Quotient
import Categories.Object.Reals.Specification (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as S
open import Categories.Object.OrderedField (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) using (_≅ᴼ_)
import Reals.Instance.Setoids.Comparison as Comparison

-- The two ordered fields.
BishopReals = S.CauchyReals.orderedField Bishop.cauchyReals
QuotientReals = S.CauchyReals.orderedField Quotient.cauchyReals

-- The theorem.
headline : BishopReals ≅ᴼ QuotientReals
headline = Comparison.bishop≅quotient
