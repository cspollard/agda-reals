{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Constructions of reals objects: Dedekind reals in a Heyting category
-- with power objects (M9), Cauchy reals from ℚ^N and effective
-- quotients (M8). An index, not a re-export: the modules are
-- parameterised by the ambient structure.
------------------------------------------------------------------------

module Categories.Object.Reals.Construction where

import Categories.Object.Reals.Construction.Cauchy
import Categories.Object.Reals.Construction.Cauchy.Embedding
import Categories.Object.Reals.Construction.Cauchy.Formulas
import Categories.Object.Reals.Construction.Cauchy.Order
import Categories.Object.Reals.Construction.Cauchy.Positive
import Categories.Object.Reals.Construction.Cauchy.Quotient
import Categories.Object.Reals.Construction.Cauchy.Sequences
import Categories.Object.Reals.Construction.Dedekind.Addition
import Categories.Object.Reals.Construction.Dedekind.Apart
import Categories.Object.Reals.Construction.Dedekind.CommRing
import Categories.Object.Reals.Construction.Dedekind.Cut
import Categories.Object.Reals.Construction.Dedekind.Field
import Categories.Object.Reals.Construction.Dedekind.Group
import Categories.Object.Reals.Construction.Dedekind.Inverse
import Categories.Object.Reals.Construction.Dedekind.Multiplication
import Categories.Object.Reals.Construction.Dedekind.Negation
import Categories.Object.Reals.Construction.Dedekind.Order
import Categories.Object.Reals.Construction.Dedekind.Positive
import Categories.Object.Reals.Construction.Dedekind.Rational
import Categories.Object.Reals.Construction.Dedekind.Reals
import Categories.Object.Reals.Construction.Dedekind.Ring
