{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The error function (and the series exponential) for Bishop's reals:
-- Data.Real.Abstract.Erf.Series applied once to Bishop's Archimedean
-- Cauchy-complete ordered Heyting field with its lattice and square root
-- (Instances.Field, Instances.Lattice, Instances.Complete, Instances.Root).
-- Nothing is proved here; the laws are the abstract ones at ℝ.
--
--   exp, exp-series, isNaturalExp   the power-series exponential on ℝ
--   κ, κ-spec, κ-pos                κ = 2 / √π, κ * √π ≈ 2, 0 < κ
--   erf₀, erf                       erf₀ x = ∫₀ˣ exp (- t²) dt, erf = κ * erf₀
--   erf₀-0, erf₀-odd, erf-cong      erf₀ 0 ≈ 0, oddness, congruence
--   erf-derivative                  erf′ = κ * exp (- x²) on every [ l , u ]
--   erf-increasing, erf-uc          strict increase and uniform continuity
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Erf where

open import Data.Real.Bishop.Instances.Field using (isOrderedHeytingField)
open import Data.Real.Bishop.Instances.Lattice using (isPseudoOrderedLattice)
open import Data.Real.Bishop.Instances.Complete using (isArchimedean; isCauchyComplete)
open import Data.Real.Bishop.Instances.Root using (isSqrt)

import Data.Real.Abstract.Erf.Series isOrderedHeytingField isPseudoOrderedLattice as ErfSeries

private
  module E = ErfSeries.Models isArchimedean isCauchyComplete isSqrt

open E public using
  ( exp; exp-series; isNaturalExp
  ; κ; κ-spec; κ-pos
  ; erf₀; erf; erf₀-0; erf₀-odd
  ; erf-cong; erf-derivative; erf-increasing; erf-uc )
