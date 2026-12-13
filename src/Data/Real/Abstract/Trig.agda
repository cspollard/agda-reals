{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sine and cosine over an ordered Heyting field (PLAN.md M17b): the
-- structure IsTrig (addition formulas, Pythagorean identity, small-angle
-- bounds) with its smart constructor (Structures), its consequences
-- (Properties: parity, double angle, bounds by 1; Lipschitz: 1-Lipschitz,
-- uniformly continuous, sin x ≤ x, 1 - x² / 2 ≤ cos x), and the power
-- series model over an Archimedean Cauchy-complete field (Series, with
-- Series/Terms and Series/Binomial).
------------------------------------------------------------------------

module Data.Real.Abstract.Trig where

import Data.Real.Abstract.Trig.Structures
import Data.Real.Abstract.Trig.Properties
import Data.Real.Abstract.Trig.Lipschitz
import Data.Real.Abstract.Trig.Series.Terms
import Data.Real.Abstract.Trig.Series.Binomial
import Data.Real.Abstract.Trig.Series
