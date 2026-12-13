{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The elementary functions of the series model (PLAN.md M17g): sin, cos,
-- π (Series.Pi) together with tan, arctan, arcsin, arccos and their laws,
-- all instantiated at Trigs.isTrig and the fact cos 2 < 0 of
-- Series.Bounds.  The applications are done here, abstractly, so that a
-- concrete instance (Bishop's reals) applies one module and never has to
-- compare cos 2 < 0 at its own type.  ArcModels adds the derivatives of
-- arcsin and arccos, which need a square root.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Root.Structures using (IsSqrt)

module Data.Real.Abstract.Trig.Series.Elementary
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Trig.Series F L using (module Trigs)
open import Data.Real.Abstract.Trig.Series.Bounds F L using (module Bounds)

module Elementary (arch : IsArchimedean) (C : IsCauchyComplete) where

  open Trigs arch C public using (sin; cos; isTrig)
  open Bounds arch C using (cos-2<0)

  open import Data.Real.Abstract.Trig.Pi isTrig using (module Pis)
  open Pis arch C cos-2<0 public

  open import Data.Real.Abstract.Derivative.Trig isTrig public using (sin-derivative; cos-derivative)
  open import Data.Real.Abstract.Trig.Tan.Base isTrig public
    using (tan; tan-cong; tan-spec; tan-0; tan-neg; tan⁺; tan⁺-cong; tan⁺-spec; tan⁺-neg)

  open import Data.Real.Abstract.Trig.Tan.Derivative isTrig using (module Tans)
  open Tans arch C cos-2<0 public using
    ( tan-derivative; tan-strictly-increasing; tanW; tanW-spec; tanW-derivative; tanW-strictly-increasing )

  open import Data.Real.Abstract.Trig.Tan.Arctan isTrig using (module Arctans)
  open Arctans arch C cos-2<0 public using
    ( tan-mono-<; tan-reflects-<; tan-mono-≤; tan-injective
    ; arctan; ∣arctan∣<π/2; tan-arctan; arctan-tan; arctan-cong; arctan-0; arctan-neg
    ; arctan-mono-≤; arctan-mono-<; arctan-reflects-< )

  open import Data.Real.Abstract.Trig.Tan.Arctan.Derivative isTrig using (module ArctanDerivatives)
  open ArctanDerivatives arch C cos-2<0 public using (arctan-uc; arctan-derivative)

  open import Data.Real.Abstract.Trig.Arc isTrig using (module Arcs)
  open Arcs arch C cos-2<0 public using
    ( arcsin; arcsin-∈; sin-arcsin; arcsin-sin; arcsin-cong; arcsin-S; arcsin-mono-≤; arcsin-mono-<
    ; arcsin-reflects-<; arcsin-uc; arcsin-0; arcsin-neg; arcsin-1; arcsin--1
    ; arccos; arccos-∈; cos-arccos; arccos-cos; arccos-cong; arccos-anti-≤; arccos-uc
    ; arccos-1; arccos--1; arccos-0 )

  module ArcModels {√_ : A → A} (R : IsSqrt F L √_) where

    open import Data.Real.Abstract.Trig.Arc.Derivative isTrig using (module ArcDerivatives)
    open ArcDerivatives arch C cos-2<0 R public using (cos-arcsin; arcsin-derivative; arccos-derivative)
