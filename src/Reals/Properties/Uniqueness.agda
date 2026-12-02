{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- Universal properties of the reals objects (PLAN.md §3.3, M5).
--
--   DedekindReals is terminal among Archimedean ordered fields:
--     every Archimedean F has a unique OrderedField⇒ F ⇒ ℝᴰ
--     (x ↦ the cut ({q | q < x}, {q | x < q})).
--
--   CauchyReals is initial among Archimedean Cauchy-complete ordered
--   fields: a unique OrderedField⇒ ℝᶜ ⇒ F (extend ℚ ⇒ F by limits).
--
-- Hence each is unique up to unique isomorphism, and
-- Archimedean + Dedekind complete ⇒ Cauchy complete gives the canonical
-- comparison ℝᶜ ⇒ ℝᴰ (an iso exactly when ℝᴰ is a CauchyReals).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.Uniqueness
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Reals.Specification regular extensive pnno

open Category 𝒞
open HomReasoning
open OrderedField⇒ using (arr; ring⇒; preserves-<)

------------------------------------------------------------------------
-- The category of ordered field objects

id⇒ᴼ : ∀ {F} → OrderedField⇒ F F
id⇒ᴼ {F} = record
  { ring⇒       = id⇒
  ; preserves-< = λ p → F.<-resp-≈ (⟺ identityˡ) (⟺ identityˡ) p
  }
  where module F = OrderedField F

infixr 9 _∘⇒ᴼ_
_∘⇒ᴼ_ : ∀ {F G H} → OrderedField⇒ G H → OrderedField⇒ F G → OrderedField⇒ F H
_∘⇒ᴼ_ {H = H} g f = record
  { ring⇒       = ring⇒ g ∘⇒ ring⇒ f
  ; preserves-< = λ p → H.<-resp-≈ sym-assoc sym-assoc (preserves-< g (preserves-< f p))
  }
  where module H = OrderedField H

infix 4 _≅ᴼ_
record _≅ᴼ_ (F G : OrderedField) : Set (o ⊔ ℓ ⊔ e) where
  field
    from : OrderedField⇒ F G
    to   : OrderedField⇒ G F
    isoˡ : arr to ∘ arr from ≈ id
    isoʳ : arr from ∘ arr to ≈ id

------------------------------------------------------------------------

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  ----------------------------------------------------------------------
  -- Lemmas on the three axioms

  -- Approximation by rationals bounds every element by an integer.
  approximable⇒archimedean : ∀ F → IsRationallyApproximable isRationals F → IsArchimedean F
  approximable⇒archimedean F approx = {!!}

  -- A regular sequence determines a cut; its value is the limit.
  archimedean-dedekind⇒cauchy : ∀ F → IsArchimedean F → IsDedekindComplete isRationals F →
                                IsCauchyComplete F
  archimedean-dedekind⇒cauchy F arch ded = {!!}

  ----------------------------------------------------------------------
  -- Dedekind reals: terminal among Archimedean ordered fields

  module _ (R : DedekindReals isRationals) where
    private
      module R = DedekindReals R

    toDedekind : ∀ F → IsArchimedean F → OrderedField⇒ F R.orderedField
    toDedekind F arch = {!!}

    -- Any two maps agree: both send x to the value of x's cut.
    toDedekind-unique : ∀ F → IsArchimedean F → (f g : OrderedField⇒ F R.orderedField) →
                        arr f ≈ arr g
    toDedekind-unique F arch f g = {!!}

  dedekind-unique : (R S : DedekindReals isRationals) →
                    DedekindReals.orderedField R ≅ᴼ DedekindReals.orderedField S
  dedekind-unique R S = record
    { from = toDedekind S R.orderedField R.isArchimedean
    ; to   = toDedekind R S.orderedField S.isArchimedean
    ; isoˡ = toDedekind-unique R R.orderedField R.isArchimedean
               (toDedekind R S.orderedField S.isArchimedean ∘⇒ᴼ toDedekind S R.orderedField R.isArchimedean)
               id⇒ᴼ
    ; isoʳ = toDedekind-unique S S.orderedField S.isArchimedean
               (toDedekind S R.orderedField R.isArchimedean ∘⇒ᴼ toDedekind R S.orderedField S.isArchimedean)
               id⇒ᴼ
    }
    where
    module R = DedekindReals R
    module S = DedekindReals S

  ----------------------------------------------------------------------
  -- Cauchy reals: initial among Archimedean Cauchy-complete ordered fields

  module _ (R : CauchyReals isRationals) where
    private
      module R = CauchyReals R

    isArchimedean : IsArchimedean R.orderedField
    isArchimedean = approximable⇒archimedean R.orderedField R.isRationallyApproximable

    fromCauchy : ∀ F → IsArchimedean F → IsCauchyComplete F → OrderedField⇒ R.orderedField F
    fromCauchy F arch cc = {!!}

    -- Any two maps agree on ℚ, hence (approximation, uniqueness of
    -- limits in an Archimedean F) everywhere.
    fromCauchy-unique : ∀ F → IsArchimedean F → (f g : OrderedField⇒ R.orderedField F) →
                        arr f ≈ arr g
    fromCauchy-unique F arch f g = {!!}

  cauchy-unique : (R S : CauchyReals isRationals) →
                  CauchyReals.orderedField R ≅ᴼ CauchyReals.orderedField S
  cauchy-unique R S = record
    { from = fromCauchy R S.orderedField S-arch S.isCauchyComplete
    ; to   = fromCauchy S R.orderedField R-arch R.isCauchyComplete
    ; isoˡ = fromCauchy-unique R R.orderedField R-arch
               (fromCauchy S R.orderedField R-arch R.isCauchyComplete ∘⇒ᴼ fromCauchy R S.orderedField S-arch S.isCauchyComplete)
               id⇒ᴼ
    ; isoʳ = fromCauchy-unique S S.orderedField S-arch
               (fromCauchy R S.orderedField S-arch S.isCauchyComplete ∘⇒ᴼ fromCauchy S R.orderedField R-arch R.isCauchyComplete)
               id⇒ᴼ
    }
    where
    module R = CauchyReals R
    module S = CauchyReals S
    R-arch = isArchimedean R
    S-arch = isArchimedean S

  ----------------------------------------------------------------------
  -- The comparison map ℝᶜ ⇒ ℝᴰ

  compare : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
            OrderedField⇒ (CauchyReals.orderedField C) (DedekindReals.orderedField D)
  compare C D = toDedekind D (CauchyReals.orderedField C) (isArchimedean C)
