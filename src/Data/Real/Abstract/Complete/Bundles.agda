{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bundle for Archimedean Cauchy-complete ordered Heyting fields: the
-- objects of the category ℝ-Fields of PLAN.md (the external form of the
-- ordered fields satisfying IsArchimedean and IsCauchyComplete of
-- Categories.Object.Reals.Specification).  It extends
-- OrderedHeytingField by the two predicates and projects back to it.
------------------------------------------------------------------------

module Data.Real.Abstract.Complete.Bundles where

open import Level using (suc; _⊔_)

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
import Data.Real.Abstract.Archimedean as Archimedean
import Data.Real.Abstract.Complete as Complete

record CauchyCompleteArchimedeanField c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  field
    orderedHeytingField : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃

  open OrderedHeytingField orderedHeytingField public

  open Archimedean isOrderedHeytingField public
  open Complete isOrderedHeytingField public

  field
    isArchimedean    : IsArchimedean
    isCauchyComplete : IsCauchyComplete

  open IsArchimedean isArchimedean public
  open IsCauchyComplete isCauchyComplete public

  limit-unique′ : ∀ {x l l′} → IsLimit x l → IsLimit x l′ → l ≈ l′
  limit-unique′ = limit-unique isArchimedean
