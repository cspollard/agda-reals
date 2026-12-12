{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bundles for ordered Heyting fields with an exponential, and with an
-- exponential and logarithm.  Each extends the bundle below it by one
-- field and projects back to it (orderedHeytingField, and then
-- everything that bundle projects to).
------------------------------------------------------------------------

module Data.Real.Abstract.Exp.Bundles where

open import Level using (suc; _⊔_)
open import Algebra.Core using (Op₁)

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Abstract.Exp.Structures using (IsExp; IsLog)
import Data.Real.Abstract.Exp.Properties as Properties

record OrderedHeytingFieldWithExp c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  field
    orderedHeytingField : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃

  open OrderedHeytingField orderedHeytingField public

  field
    exp   : Op₁ Carrier
    isExp : IsExp isOrderedHeytingField exp

  open IsExp isExp public
  open Properties isExp public

record OrderedHeytingFieldWithLog c ℓ₁ ℓ₂ ℓ₃ : Set (suc (c ⊔ ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃)) where
  field
    orderedHeytingField : OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃

  open OrderedHeytingField orderedHeytingField public

  field
    exp   : Op₁ Carrier
    log   : (x : Carrier) → 0# < x → Carrier
    isLog : IsLog isOrderedHeytingField exp log

  open IsLog isLog public
  open Properties isExp public
  open Properties.Log isExp isLog public

  orderedHeytingFieldWithExp : OrderedHeytingFieldWithExp c ℓ₁ ℓ₂ ℓ₃
  orderedHeytingFieldWithExp = record
    { orderedHeytingField = orderedHeytingField ; exp = exp ; isExp = isExp }
