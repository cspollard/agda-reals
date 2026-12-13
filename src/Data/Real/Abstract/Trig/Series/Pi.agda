{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- π for the series model (PLAN.md M17d): the abstract Trig.Pi applied to
-- Trigs.isTrig and the numerical fact cos 2 < 0 of Trig.Series.Bounds.
-- Stage g (Bishop's reals) instantiates Models for its Archimedean and
-- Cauchy-complete structure.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Trig.Series.Pi
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Trig.Series F L using (module Trigs)
open import Data.Real.Abstract.Trig.Series.Bounds F L using (module Bounds)

module Models (arch : IsArchimedean) (C : IsCauchyComplete) where

  open Trigs arch C public using (sin; cos; isTrig)
  open Bounds arch C using (cos-2<0)
  open import Data.Real.Abstract.Trig.Pi isTrig using (module Pis)
  open Pis arch C cos-2<0 public
