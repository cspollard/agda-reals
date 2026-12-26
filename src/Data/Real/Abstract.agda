{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Abstract structures at the setoid level: pseudo-orders,
-- pseudo-ordered lattices, ordered Heyting fields, and exponential and
-- logarithm on them, and the Archimedean and Cauchy completeness predicates
-- (without ℚ), uniform derivatives with the rules of differentiation, uniform
-- continuity, exact inverses of strictly increasing functions, and square
-- and n-th roots, the logarithm as the inverse of a natural exponential, and
-- real powers, and series (partial sums, convergence tests, the Cauchy product),
-- and sine and cosine (IsTrig, its properties, the power series model, π),
-- entire power series (total sums Σ∞, termwise derivatives and
-- antiderivatives), the power-series exponential (Exp.Series), and the
-- error function (Erf, Erf.Series), uniform continuity on boxes and
-- Cauchy's functional equation there (Continuity.Box,
-- Continuity.Additive), and Bernstein's approximation theorem
-- (Approximation).
-- Imports only the standard library.
------------------------------------------------------------------------

module Data.Real.Abstract where

import Data.Real.Abstract.Order.Structures
import Data.Real.Abstract.Order.Bundles
import Data.Real.Abstract.Order.Properties
import Data.Real.Abstract.Lattice.Structures
import Data.Real.Abstract.Lattice.Bundles
import Data.Real.Abstract.Lattice.Properties
import Data.Real.Abstract.Lattice.Bottom
import Data.Real.Abstract.Field.Structures
import Data.Real.Abstract.Field.Bundles
import Data.Real.Abstract.Field.Properties
import Data.Real.Abstract.Field.Lattice
import Data.Real.Abstract.Field.Abs
import Data.Real.Abstract.Field.Modulus
import Data.Real.Abstract.Solver.Ring
import Data.Real.Abstract.Exp.Structures
import Data.Real.Abstract.Exp.Natural
import Data.Real.Abstract.Exp.Cosh
import Data.Real.Abstract.Exp.Bundles
import Data.Real.Abstract.Exp.Properties
import Data.Real.Abstract.Archimedean
import Data.Real.Abstract.Complete
import Data.Real.Abstract.Complete.Bundles
import Data.Real.Abstract.Derivative
import Data.Real.Abstract.Continuity
import Data.Real.Abstract.Continuity.Bounded
import Data.Real.Abstract.Continuity.Box
import Data.Real.Abstract.Continuity.Additive
import Data.Real.Abstract.Inverse.Approx
import Data.Real.Abstract.Inverse
import Data.Real.Abstract.Root
import Data.Real.Abstract.Exp.Log
import Data.Real.Abstract.Exp.Log.Bundles
import Data.Real.Abstract.Exp.Power
import Data.Real.Abstract.Exp.Power.Sqrt
import Data.Real.Abstract.Series
import Data.Real.Abstract.Approximation
import Data.Real.Abstract.PowerSeries.Sum
import Data.Real.Abstract.PowerSeries.Shift
import Data.Real.Abstract.PowerSeries.Powers
import Data.Real.Abstract.PowerSeries.Entire
import Data.Real.Abstract.PowerSeries.Derivative
import Data.Real.Abstract.Exp.Series
import Data.Real.Abstract.Erf
import Data.Real.Abstract.Erf.Series
import Data.Real.Abstract.Trig
