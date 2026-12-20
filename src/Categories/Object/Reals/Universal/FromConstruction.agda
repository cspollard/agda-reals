{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Existence-free converses for universal-property reals, via the
-- explicit Cauchy and Dedekind constructions.
--
--   universal⇒rationallyCauchy-from-construction
--     choice-free; needs HeytingSubobjects, SequenceObject ℚ,
--     and EffectiveQuotients.
--
--   universal⇒cauchy-from-construction
--     needs HeytingSubobjects, SequenceObject ℚ, EffectiveQuotients,
--     and CountableChoice.
--
--   universal⇒dedekind-from-construction
--     choice-free; needs HeytingSubobjects and PowerObject ℚ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Universal.FromConstruction
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

import Categories.Internal.Logic as Logic
import Categories.Internal.Sequence as Seq
import Categories.Internal.PowerObject as PO

open import Categories.Object.OrderedField regular extensive
  using (cartesian; CommutativeRing)
open import Categories.Object.NumberObjects cartesian pnno
  using (IsRationals)
open import Categories.Object.Reals.Specification regular extensive pnno
  using (CauchyReals; DedekindReals)
open import Categories.Object.Reals.Universal regular extensive pnno
  using (RationallyCauchyReals; RationallyCauchyRealsᵁ;
         CauchyRealsᵁ; DedekindRealsᵁ;
         universal⇒rationallyCauchy-with;
         universal⇒cauchy-with;
         universal⇒dedekind-with)

import Categories.Object.Reals.Construction.Cauchy as ConstrC
import Categories.Object.Reals.Construction.Dedekind.Reals as ConstrD

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  -- Choice-free: construct ℝᶜ via Construction.Cauchy (without full
  -- Cauchy completeness) and transport approximability along the
  -- unique isomorphism in ℝℚ-Fields.
  universal⇒rationallyCauchy-from-construction :
    Logic.HeytingSubobjects regular extensive →
    Seq.SequenceObject regular extensive pnno (CommutativeRing.Carrier ℚ) →
    Seq.EffectiveQuotients regular extensive pnno →
    RationallyCauchyRealsᵁ isRationals →
    RationallyCauchyReals isRationals
  universal⇒rationallyCauchy-from-construction heyting ℚ^N quotients U =
    universal⇒rationallyCauchy-with isRationals witness U
    where
    module C = ConstrC regular extensive pnno heyting isRationals ℚ^N quotients
    witness : RationallyCauchyReals isRationals
    witness = record
      { orderedField               = C.orderedField
      ; isRationallyCauchyComplete = C.isRationallyComplete
      ; isRationallyApproximable   = C.isApproximable
      }

  -- With CountableChoice: construct ℝᶜ via Construction.Cauchy and
  -- apply universal⇒cauchy-with.
  universal⇒cauchy-from-construction :
    Logic.HeytingSubobjects regular extensive →
    Seq.SequenceObject regular extensive pnno (CommutativeRing.Carrier ℚ) →
    Seq.EffectiveQuotients regular extensive pnno →
    Seq.CountableChoice regular extensive pnno →
    CauchyRealsᵁ isRationals →
    CauchyReals isRationals
  universal⇒cauchy-from-construction heyting ℚ^N quotients cc U =
    universal⇒cauchy-with isRationals
      (ConstrC.cauchyReals regular extensive pnno heyting isRationals ℚ^N quotients cc) U

  -- Choice-free: construct ℝᴰ via Construction.Dedekind.Reals and
  -- apply universal⇒dedekind-with.
  universal⇒dedekind-from-construction :
    Logic.HeytingSubobjects regular extensive →
    PO.PowerObject regular extensive (CommutativeRing.Carrier ℚ) →
    DedekindRealsᵁ isRationals →
    DedekindReals isRationals
  universal⇒dedekind-from-construction heyting PQ U =
    universal⇒dedekind-with isRationals
      (ConstrD.dedekindReals regular extensive pnno heyting isRationals PQ) U
