{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The error function instantiated from the abstract series models of
-- exp (Data.Real.Abstract.Exp.Series) and π
-- (Data.Real.Abstract.Trig.Series.Elementary), together with any square
-- root IsSqrt F L √_.
--
-- The normalisation constant is κ = 2 / √π = div (1# + 1#) (√ π) √π#0,
-- where 0 < √π follows from 2 < π and Root.Properties.0<√, so
-- κ * √π ≈ 1# + 1#.  All applications are performed abstractly here so
-- that a concrete instance (such as Bishop's reals) applies one module
-- and never compares numerical facts across a concrete instantiation.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Root.Structures using (IsSqrt)

module Data.Real.Abstract.Erf.Series
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F using (0<+0<; 0<⇒#0; div; div-*-cancel)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Root.Properties F L using (0<√)
open import Data.Real.Abstract.Exp.Series F L using (module Exps)
open import Data.Real.Abstract.Trig.Series.Elementary F L using (module Elementary)
open import Data.Real.Abstract.Erf F L using (module Erfs)

module Models (arch : IsArchimedean) (C : IsCauchyComplete)
              {√_ : A → A} (S : IsSqrt F L √_) where

  open Exps arch C public using (exp; exp-series; isNaturalExp)
  open Elementary arch C using (π; 2<π)

  private
    0<π : 0# < π
    0<π = <-trans (0<+0< 0<1 0<1) 2<π

    0<√π : 0# < (√ π)
    0<√π = 0<√ S 0<π

    √π#0 : (√ π) # 0#
    √π#0 = 0<⇒#0 0<√π

  κ : A
  κ = div (1# + 1#) (√ π) √π#0

  κ-spec : (κ * (√ π)) ≈ (1# + 1#)
  κ-spec = div-*-cancel √π#0

  open Erfs arch C isNaturalExp exp-series S π κ κ-spec public using
    ( erf₀; erf; erf₀-0; erf₀-odd
    ; erf-cong; erf-derivative; κ-pos; erf-increasing; erf-uc )
