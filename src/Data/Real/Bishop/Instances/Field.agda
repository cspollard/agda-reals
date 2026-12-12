{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's reals form an ordered Heyting field.
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Field where

open import Level using (0ℓ)
open import Data.Product.Base using (_,_)

open import Data.Real.Bishop.Base
  using (ℝ; _≃_; _<_; _#_; _+_; _*_; -_; 0ℝ; 1ℝ; inv)
open import Data.Real.Bishop.Properties.Ring using (+-*-isCommutativeRing)
open import Data.Real.Bishop.Properties.Order using (0<1; +-monoˡ-<; 0<-*)
open import Data.Real.Bishop.Properties.Field
  using (inv-inverseʳ; *≃1⇒#0)
open import Data.Real.Bishop.Instances.Order using (isApartnessPseudoOrder)
open import Data.Real.Abstract.Field.Structures _≃_
  using (IsOrderedHeytingField)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

isOrderedHeytingField : IsOrderedHeytingField _#_ _+_ _*_ -_ 0ℝ 1ℝ _<_
isOrderedHeytingField = record
  { isCommutativeRing      = +-*-isCommutativeRing
  ; isApartnessPseudoOrder = isApartnessPseudoOrder
  ; 0<1                    = 0<1
  ; +-mono-<               = λ {x} {y} z → +-monoˡ-< z {x} {y}
  ; *-pos                  = λ {x} {y} → 0<-* {x} {y}
  ; #⇒invertible           = λ {x} x#0 → inv x x#0 , inv-inverseʳ x x#0
  ; invertible⇒#           = λ {x} {y} → *≃1⇒#0 {x} {y}
  }

orderedHeytingField : OrderedHeytingField 0ℓ 0ℓ 0ℓ 0ℓ
orderedHeytingField = record { isOrderedHeytingField = isOrderedHeytingField }
