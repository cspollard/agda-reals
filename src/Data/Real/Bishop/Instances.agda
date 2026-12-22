{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's reals as an instance of the abstract structures of
-- Data.Real.Abstract: a pseudo-order with apartness, a pseudo-ordered
-- lattice (max, min), an ordered Heyting field, Archimedean, Cauchy
-- complete and rationally approximable (CauchyReals), Dedekind complete,
-- square and n-th
-- roots (Root), trigonometry (Trig), and the power-series exponential and
-- error function (Erf).  Not re-exported from Data.Real.Bishop, which
-- stays import-light.
------------------------------------------------------------------------

module Data.Real.Bishop.Instances where

open import Data.Real.Bishop.Instances.Order public
open import Data.Real.Bishop.Instances.Lattice public
open import Data.Real.Bishop.Instances.Field public
open import Data.Real.Bishop.Instances.Complete public
open import Data.Real.Bishop.Instances.Dedekind public
open import Data.Real.Bishop.Instances.Root public
open import Data.Real.Bishop.Instances.Trig public
open import Data.Real.Bishop.Instances.Erf public
