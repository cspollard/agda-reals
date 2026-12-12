{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The two bundles of Categories.Object.Reals.Specification, externally:
--
--   DedekindReals  Archimedean + Dedekind complete: terminal among
--                  Archimedean ordered fields (HoTT book, §11.2).
--   CauchyReals    Cauchy complete + every element a limit of rationals:
--                  initial among Archimedean Cauchy-complete ordered
--                  fields (HoTT book, §11.3-11.4).  Without rational
--                  approximation the Dedekind reals would qualify, and
--                  they need not be initial.
--
-- Unlike the internal CauchyReals, this one carries isArchimedean as a
-- field.  It is derivable (x is within 1 of a rational, and every
-- rational is below some natural), but the derivation is not done; it is
-- needed anyway for the uniqueness of limits.  CauchyReals projects to
-- CauchyCompleteArchimedeanField.
------------------------------------------------------------------------

module Data.Real.Specification.Bundles where

open import Level using (suc; _⊔_)

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Abstract.Complete.Bundles using (CauchyCompleteArchimedeanField)
import Data.Real.Abstract.Archimedean as Archimedean
import Data.Real.Abstract.Complete as Complete
import Data.Real.Specification as Specification

record DedekindReals c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  field
    orderedHeytingField : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃

  open OrderedHeytingField orderedHeytingField public
  open Archimedean isOrderedHeytingField public
  open Specification isOrderedHeytingField public

  field
    isArchimedean      : IsArchimedean
    isDedekindComplete : IsDedekindComplete

  open IsArchimedean isArchimedean public
  open IsDedekindComplete isDedekindComplete public

record CauchyReals c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  field
    orderedHeytingField : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃

  open OrderedHeytingField orderedHeytingField public
  open Archimedean isOrderedHeytingField public
  open Complete isOrderedHeytingField public
  open Specification isOrderedHeytingField public

  field
    isArchimedean            : IsArchimedean
    isCauchyComplete         : IsCauchyComplete
    isRationallyApproximable : IsRationallyApproximable

  open IsArchimedean isArchimedean public
  open IsCauchyComplete isCauchyComplete public
  open IsRationallyApproximable isRationallyApproximable public

  cauchyCompleteArchimedeanField : CauchyCompleteArchimedeanField c ℓ₁ ℓ₂ ℓ₃
  cauchyCompleteArchimedeanField = record
    { orderedHeytingField = orderedHeytingField
    ; isArchimedean       = isArchimedean
    ; isCauchyComplete    = isCauchyComplete
    }
