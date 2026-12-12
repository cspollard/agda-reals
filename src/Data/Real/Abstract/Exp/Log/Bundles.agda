{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A logarithm from a natural exponential: every Archimedean
-- Cauchy-complete ordered Heyting field with a pseudo-ordered lattice and
-- a natural exponential is an OrderedHeytingFieldWithLog
-- (Data.Real.Abstract.Exp.Log).
------------------------------------------------------------------------

module Data.Real.Abstract.Exp.Log.Bundles where

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Archimedean using (IsArchimedean)
open import Data.Real.Abstract.Complete using (IsCauchyComplete)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Exp.Bundles using (OrderedHeytingFieldWithLog)
import Data.Real.Abstract.Exp.Log as Log

module _ {c ℓ₁ ℓ₂ ℓ₃} (H : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃) where
  open OrderedHeytingField H using (Carrier; _≈_; _<_; isOrderedHeytingField)

  logFromNaturalExp : ∀ {exp _⊔_ _⊓_} →
                      IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_ →
                      IsNaturalExp isOrderedHeytingField exp →
                      IsArchimedean isOrderedHeytingField →
                      IsCauchyComplete isOrderedHeytingField →
                      OrderedHeytingFieldWithLog c ℓ₁ ℓ₂ ℓ₃
  logFromNaturalExp {exp} L N arch C = record
    { orderedHeytingField = H
    ; exp                 = exp
    ; log                 = X.log
    ; isLog               = X.isLog
    }
    where
    module X = Log.Logs isOrderedHeytingField L N arch C
