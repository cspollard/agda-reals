{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Number objects: N, its arithmetic and order, 𝔹, ℤ and ℚ. An index,
-- not a re-export: the modules are parameterised by the ambient
-- structure.
------------------------------------------------------------------------

module Categories.Object.Numbers where

import Categories.Object.NaturalNumbers.Recursion
import Categories.Object.NaturalNumbers.Arithmetic
import Categories.Object.Boolean
import Categories.Object.NaturalNumbers.Order
import Categories.Object.NaturalNumbers.Division
import Categories.Object.NumberObjects
import Categories.Object.Integers
import Categories.Object.Integers.Universal
import Categories.Object.Rationals
import Categories.Object.Rationals.Ordered
import Categories.Object.Rationals.Properties
