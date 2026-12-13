{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Every stdlib-side module (Data.Real.*), through the index modules:
-- the abstract layer, Bishop's reals, rationals and specifications.
-- One of the three aggregates that `make check` starts from; see
-- Everything.agda.
------------------------------------------------------------------------

module Everything.Abstract where

import Data.Real.Bishop
import Data.Real.Bishop.Instances
import Data.Real.Rational
import Data.Real.Rational.Represent
import Data.Real.Algebra.Solver.Ring
import Data.Real.Abstract
import Data.Real.Specification
import Data.Real.Specification.Cut
import Data.Real.Specification.Bundles
