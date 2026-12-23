{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Properties of reals objects: Dedekind cuts and their
-- arithmetic, Cauchy limits, transport, uniqueness and the category of
-- ℝ-fields. An index, not a re-export: the modules are parameterised by
-- the ambient structure.
------------------------------------------------------------------------

module Categories.Object.Reals.Properties where

import Categories.Object.Reals.Properties.Category
import Categories.Object.Reals.Properties.Cauchy
import Categories.Object.Reals.Properties.CountableChoice
import Categories.Object.Reals.Properties.CutFacts
import Categories.Object.Reals.Properties.CutIncl
import Categories.Object.Reals.Properties.CutValue
import Categories.Object.Reals.Properties.Cuts
import Categories.Object.Reals.Properties.Dedekind
import Categories.Object.Reals.Properties.Density
import Categories.Object.Reals.Properties.ImageLaws
import Categories.Object.Reals.Properties.Images
import Categories.Object.Reals.Properties.Inverse
import Categories.Object.Reals.Properties.Locate
import Categories.Object.Reals.Properties.MaxCauchy
import Categories.Object.Reals.Properties.MaxDedekind
import Categories.Object.Reals.Properties.Negation
import Categories.Object.Reals.Properties.Product
import Categories.Object.Reals.Properties.ProductAssoc
import Categories.Object.Reals.Properties.ProductCut
import Categories.Object.Reals.Properties.ProductDisjoint
import Categories.Object.Reals.Properties.ProductDistrib
import Categories.Object.Reals.Properties.ProductFacts
import Categories.Object.Reals.Properties.ProductLaws
import Categories.Object.Reals.Properties.ProductLocated
import Categories.Object.Reals.Properties.ProductMargins
import Categories.Object.Reals.Properties.ProductPoints
import Categories.Object.Reals.Properties.ProductRows
import Categories.Object.Reals.Properties.ProductShift
import Categories.Object.Reals.Properties.RealCuts
import Categories.Object.Reals.Properties.Sum
import Categories.Object.Reals.Properties.SumLaws
import Categories.Object.Reals.Properties.SupDedekind
import Categories.Object.Reals.Properties.Transport
import Categories.Object.Reals.Properties.Uniqueness
import Categories.Object.Reals.Properties.Witness
