{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- Every rationals object is an ordered field.
--
-- A rationals object (NumberObjects.IsRationals) is defined by a
-- universal property among commutative ring objects, so it carries no
-- order. The concrete reduced-fraction Q (Categories.Object.Rationals) is
-- an ordered field, and any rationals object is isomorphic to it by a
-- unique ring isomorphism (rationals-unique). The order is pulled back
-- along that isomorphism: x < y iff φ x < φ y in the concrete Q.
--
-- The transport is general: an ordered field structure pulls back along
-- any ring isomorphism.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Rationals.Ordered
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Function.Bundles using (_⇔_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
import Categories.Object.Rationals as Concrete

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (_⁂_)
open CommutativeRing⇒ using (arr)

private
  variable
    Γ : Obj

  module C = Concrete regular extensive pnno

------------------------------------------------------------------------
-- Transport along a ring isomorphism

module _ {R S : CommutativeRing} (φ : R ≅ᴿ S) (S-ordered : IsOrderedField S) where
  private
    module R = CommutativeRing R
    module S = IsOrderedField S-ordered
    f : R.Carrier ⇒ CommutativeRing.Carrier S
    f = arr (_≅ᴿ_.from φ)

  transport : IsOrderedField R
  transport = record
    { <ₛ           = (f ⁂ f) ^* S.<ₛ
    ; <-asym       = {!!}
    ; <-cotrans    = {!!}
    ; ≤-antisym    = {!!}
    ; 0<1          = {!!}
    ; +-mono-<     = {!!}
    ; ·-pos        = {!!}
    ; #⇒invertible = {!!}
    ; invertible⇒# = {!!}
    }

  -- The order of R is the order of S along the isomorphism.
  transport-<⇔ : ∀ {x y : Γ ⇒ R.Carrier} →
                 IsOrderedField._<_ transport x y ⇔ f ∘ x S.< f ∘ y
  transport-<⇔ = {!!}

------------------------------------------------------------------------
-- Any rationals object

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  -- Opaque: unfolding these drags in the whole concrete construction of Q
  -- (Specification.agda ran out of heap). Use transport-<⇔ to compute.
  opaque
    -- The unique ring isomorphism with the concrete Q.
    toConcrete : ℚ ≅ᴿ C.ℚ-ring
    toConcrete = rationals-unique isRationals C.isRationals

    isOrderedField : IsOrderedField ℚ
    isOrderedField = transport toConcrete C.isOrderedField

  orderedField : OrderedField
  orderedField = record { commutativeRing = ℚ ; isOrderedField = isOrderedField }
