{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Setoids model: its number objects, the Bishop reals as a
-- reals object, and the Cauchy-reals construction. An index, not a
-- re-export: the modules are parameterised by a universe level.
------------------------------------------------------------------------

module Reals.Instance.Setoids where

import Reals.Instance.Setoids.Cauchy
import Reals.Instance.Setoids.CauchyConstruction
import Reals.Instance.Setoids.Comparison
import Reals.Instance.Setoids.Headline
import Reals.Instance.Setoids.NaturalNumbers
import Reals.Instance.Setoids.OrderedField
import Reals.Instance.Setoids.Rationals
import Reals.Instance.Setoids.Ring
