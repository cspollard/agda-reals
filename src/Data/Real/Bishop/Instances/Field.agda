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

-- Opaque: the inverse is a record (ℝ) built from regularity proofs, and
-- comparing two terms that mention it, even identical ones, expands it by
-- eta and normalises those proofs (minutes in Instances.Complete).
opaque
  inv′ : (x : ℝ) → x # 0ℝ → ℝ
  inv′ = inv

  inv′-inverseʳ : ∀ x (x#0 : x # 0ℝ) → x * inv′ x x#0 ≃ 1ℝ
  inv′-inverseʳ = inv-inverseʳ

isOrderedHeytingField : IsOrderedHeytingField _#_ _+_ _*_ -_ 0ℝ 1ℝ _<_
isOrderedHeytingField = record
  { isCommutativeRing      = +-*-isCommutativeRing
  ; isApartnessPseudoOrder = isApartnessPseudoOrder
  ; 0<1                    = 0<1
  ; +-mono-<               = λ {x} {y} z → +-monoˡ-< z {x} {y}
  ; *-pos                  = λ {x} {y} → 0<-* {x} {y}
  ; #⇒invertible           = λ {x} x#0 → inv′ x x#0 , inv′-inverseʳ x x#0
  ; invertible⇒#           = λ {x} {y} → *≃1⇒#0 {x} {y}
  }

orderedHeytingField : OrderedHeytingField 0ℓ 0ℓ 0ℓ 0ℓ
orderedHeytingField = record { isOrderedHeytingField = isOrderedHeytingField }
