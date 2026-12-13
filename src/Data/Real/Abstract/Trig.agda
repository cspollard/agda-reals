{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sine and cosine over an ordered Heyting field (PLAN.md M17b): the
-- structure IsTrig (addition formulas, Pythagorean identity, small-angle
-- bounds) with its smart constructor (Structures), its consequences
-- (Properties: parity, double angle, bounds by 1; Lipschitz: 1-Lipschitz,
-- uniformly continuous, sin x ≤ x, 1 - x² / 2 ≤ cos x), and the power
-- series model over an Archimedean Cauchy-complete field (Series, with
-- Series/Terms and Series/Binomial), and π (M17d: Pi/Interval, Pi, with the
-- numerical bound cos 2 < 0 of the model in Series/Bounds, instantiated in
-- Series/Pi), and tan and arctan (M17e: Tan/Base, Tan/Derivative with
-- tan′ = 1 + tan² and strict increase, Tan/Arctan, Tan/Arctan/Derivative
-- with arctan′ = 1 / (1 + x²) and uniform continuity), and arcsin and arccos
-- (M17f: Arc/Base strict increase of sin on [ - π/2 , π/2 ], Arc, Arc/Derivative).
------------------------------------------------------------------------

module Data.Real.Abstract.Trig where

import Data.Real.Abstract.Trig.Structures
import Data.Real.Abstract.Trig.Properties
import Data.Real.Abstract.Trig.Lipschitz
import Data.Real.Abstract.Trig.Series.Terms
import Data.Real.Abstract.Trig.Series.Binomial
import Data.Real.Abstract.Trig.Series
import Data.Real.Abstract.Trig.Series.Bounds
import Data.Real.Abstract.Trig.Pi.Interval
import Data.Real.Abstract.Trig.Pi
import Data.Real.Abstract.Trig.Series.Pi
import Data.Real.Abstract.Trig.Series.Elementary
import Data.Real.Abstract.Trig.Tan.Base
import Data.Real.Abstract.Trig.Tan.Derivative
import Data.Real.Abstract.Trig.Tan.Arctan
import Data.Real.Abstract.Trig.Tan.Arctan.Derivative
import Data.Real.Abstract.Trig.Arc.Base
import Data.Real.Abstract.Trig.Arc
import Data.Real.Abstract.Trig.Arc.Derivative
