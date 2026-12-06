{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's constructive real numbers (regular sequences of rationals).
------------------------------------------------------------------------

module Data.Real.Bishop where

open import Data.Real.Bishop.Base public
open import Data.Real.Bishop.Properties.Equality public
open import Data.Real.Bishop.Properties.Ring public
open import Data.Real.Bishop.Properties.Order public
open import Data.Real.Bishop.Properties.Monotone public
open import Data.Real.Bishop.Properties.Lattice public
open import Data.Real.Bishop.Properties.Field public
open import Data.Real.Bishop.Properties.Rational public
open import Data.Real.Bishop.Properties.Distance public
open import Data.Real.Bishop.Properties.Abs public
open import Data.Real.Bishop.Completeness public
