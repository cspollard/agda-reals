{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Setoids model: its number objects, the Bishop reals as a
-- reals object, the Cauchy-reals construction, and Bishop's reals as
-- Dedekind reals. An index, not a
-- re-export: the modules are parameterised by a universe level.
------------------------------------------------------------------------

module Reals.Instance.Setoids where

import Reals.Instance.Setoids.BishopExp
import Reals.Instance.Setoids.Cauchy
import Reals.Instance.Setoids.CauchyConstruction
import Reals.Instance.Setoids.Comparison
import Reals.Instance.Setoids.Dedekind
import Reals.Instance.Setoids.DedekindCuts
import Reals.Instance.Setoids.Exp
import Reals.Instance.Setoids.External
import Reals.Instance.Setoids.External.CauchyReals
import Reals.Instance.Setoids.External.Complete
import Reals.Instance.Setoids.External.Lattice
import Reals.Instance.Setoids.External.Naturals
import Reals.Instance.Setoids.Headline
import Reals.Instance.Setoids.NaturalNumbers
import Reals.Instance.Setoids.OrderedField
import Reals.Instance.Setoids.Rationals
import Reals.Instance.Setoids.Ring
