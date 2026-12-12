{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derivatives of the elementary functions (PLAN.md M16): log′ = 1 / x
-- (Log), the derivative of x ↦ x ^ (n + 1), √′ = 1 / (2 √ x) and the
-- derivative of the (n + 1)-th root (Root), and the partial derivatives
-- of x ^ʳ y in x and in y (Power).
------------------------------------------------------------------------

module Data.Real.Abstract.Derivative.Elementary where

import Data.Real.Abstract.Derivative.Elementary.Log
import Data.Real.Abstract.Derivative.Elementary.Root
import Data.Real.Abstract.Derivative.Elementary.Power
