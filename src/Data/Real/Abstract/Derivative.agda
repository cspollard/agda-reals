{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Uniform derivatives on compact intervals (PLAN.md M14b): the
-- definition and uniqueness (Base), the calculus of o(y - x) and locally
-- Lipschitz functions (Small), the rules of differentiation (Rules) and
-- exp′ = exp for a natural exponential (Exp).  The follow-ups of PLAN.md M16:
-- Bishop's theorems that f′ is uniformly continuous and bounded and that f is
-- uniformly continuous (Theorems), the product, quotient and chain rules
-- without bound hypotheses (BoundFree), the inverse function rule (Inverse)
-- and the derivatives of log, roots and real powers (Elementary), and sin′ = cos, cos′ = - sin for any IsTrig (Trig, PLAN.md M17c).
------------------------------------------------------------------------

module Data.Real.Abstract.Derivative where

import Data.Real.Abstract.Derivative.Base
import Data.Real.Abstract.Derivative.Small
import Data.Real.Abstract.Derivative.Rules
import Data.Real.Abstract.Derivative.Exp
import Data.Real.Abstract.Derivative.Theorems
import Data.Real.Abstract.Derivative.BoundFree
import Data.Real.Abstract.Derivative.Inverse
import Data.Real.Abstract.Derivative.Increasing
import Data.Real.Abstract.Derivative.Elementary
import Data.Real.Abstract.Derivative.Trig
