{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Trigonometry for Bishop's reals (PLAN.md M17g): the abstract elementary
-- functions of the series model (Data.Real.Abstract.Trig.Series.Elementary)
-- applied once to Bishop's Archimedean Cauchy-complete ordered Heyting field
-- with its lattice (Instances.Field, Instances.Lattice, Instances.Complete),
-- and the square root of Instances.Root for the derivatives of arcsin and
-- arccos.  Nothing
-- is proved here; the laws are the abstract ones at ℝ.
--
--   sin cos isTrig         IsTrig … sin cos (addition, Pythagoras, bounds)
--   π/2 π and its laws     cos-π/2, sin-π/2, 2 < π < 4, shifts, periodicity,
--                          cos-pos, cos-ge
--   tan x p, tan⁺          for 0 < cos x, and the total windowed form
--   arctan and its laws    tan-arctan, arctan-tan, monotone, ∣ arctan x ∣ < π/2
--   arcsin, arccos         inverses of sin on [ - π/2 , π/2 ] and cos on [ 0 , π ]
--   sin-derivative …       sin′ = cos, cos′ = - sin, arctan′ = 1/(1 + x²),
--                          arcsin′ = 1/√(1 - x²), arccos′ = -1/√(1 - x²)
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Trig where

open import Data.Real.Bishop.Base using (ℝ)
open import Data.Real.Bishop.Instances.Field using (isOrderedHeytingField)
open import Data.Real.Bishop.Instances.Lattice using (isPseudoOrderedLattice)
open import Data.Real.Bishop.Instances.Complete using (isArchimedean; isCauchyComplete)
open import Data.Real.Bishop.Instances.Root using (isSqrt)

import Data.Real.Abstract.Trig.Series.Elementary isOrderedHeytingField isPseudoOrderedLattice as Series

private
  module E = Series.Elementary isArchimedean isCauchyComplete
  module EA = E.ArcModels isSqrt

open E public using
  ( sin; cos; isTrig
  ; π/2; π/2∈; cos-π/2; π/2-unique; sin-π/2; 1<π/2; π/2<2; π; 2<π; π<4
  ; sin-+π/2; cos-+π/2; sin-π/2-; cos-π/2-; sin-π; cos-π; sin-π-; cos-π-
  ; sin-+π; cos-+π; sin-periodic; cos-periodic; cos-pos; cos-ge
  ; sin-derivative; cos-derivative
  ; tan; tan-cong; tan-spec; tan-0; tan-neg; tan⁺; tan⁺-cong; tan⁺-spec; tan⁺-neg
  ; tan-derivative; tan-strictly-increasing; tanW; tanW-spec; tanW-derivative; tanW-strictly-increasing
  ; tan-mono-<; tan-reflects-<; tan-mono-≤; tan-injective
  ; arctan; ∣arctan∣<π/2; tan-arctan; arctan-tan; arctan-cong; arctan-0; arctan-neg
  ; arctan-mono-≤; arctan-mono-<; arctan-reflects-<; arctan-uc; arctan-derivative
  ; arcsin; arcsin-∈; sin-arcsin; arcsin-sin; arcsin-cong; arcsin-S; arcsin-mono-≤; arcsin-mono-<
  ; arcsin-reflects-<; arcsin-uc; arcsin-0; arcsin-neg; arcsin-1; arcsin--1
  ; arccos; arccos-∈; cos-arccos; arccos-cos; arccos-cong; arccos-anti-≤; arccos-uc
  ; arccos-1; arccos--1; arccos-0 )
open EA public using (cos-arcsin; arcsin-derivative; arccos-derivative)
