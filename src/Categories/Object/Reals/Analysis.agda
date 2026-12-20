{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Constructive analysis over a Cauchy reals object: limits,
-- series, power series, continuity, the IVT, sup and extreme values, exp.
-- An index, not a re-export: the modules are parameterised by the ambient
-- structure and the reals object.
------------------------------------------------------------------------

module Categories.Object.Reals.Analysis where

import Categories.Object.Reals.Analysis.Alternating
import Categories.Object.Reals.Analysis.Binom
import Categories.Object.Reals.Analysis.Binomial
import Categories.Object.Reals.Analysis.Bridge
import Categories.Object.Reals.Analysis.Cauchy
import Categories.Object.Reals.Analysis.CauchyProduct
import Categories.Object.Reals.Analysis.CauchyProductCore
import Categories.Object.Reals.Analysis.Continuity
import Categories.Object.Reals.Analysis.Descent
import Categories.Object.Reals.Analysis.Elementary
import Categories.Object.Reals.Analysis.Estimates
import Categories.Object.Reals.Analysis.Exp
import Categories.Object.Reals.Analysis.ExpAdd
import Categories.Object.Reals.Analysis.ExpContinuity
import Categories.Object.Reals.Analysis.Extreme
import Categories.Object.Reals.Analysis.IVT
import Categories.Object.Reals.Analysis.ExpOrder
import Categories.Object.Reals.Analysis.ExpLower
import Categories.Object.Reals.Analysis.Inverses
import Categories.Object.Reals.Analysis.Kit
import Categories.Object.Reals.Analysis.KitMax
import Categories.Object.Reals.Analysis.Limits
import Categories.Object.Reals.Analysis.PowerBounds
import Categories.Object.Reals.Analysis.PowerSeries
import Categories.Object.Reals.Analysis.PowerSeriesAlgebra
import Categories.Object.Reals.Analysis.PowerSeriesContinuity
import Categories.Object.Reals.Analysis.Products
import Categories.Object.Reals.Analysis.Ratio
import Categories.Object.Reals.Analysis.Recentre
import Categories.Object.Reals.Analysis.RecentreCore
import Categories.Object.Reals.Analysis.RecentreSum
import Categories.Object.Reals.Analysis.RecentreTriangle
import Categories.Object.Reals.Analysis.Seq
import Categories.Object.Reals.Analysis.Series
import Categories.Object.Reals.Analysis.SeriesLimits
import Categories.Object.Reals.Analysis.Sums
import Categories.Object.Reals.Analysis.Sup
import Categories.Object.Reals.Analysis.Within
