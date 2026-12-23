{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Internal algebra: commutative rings and ordered fields, with the
-- ordered-field lemma libraries. An index, not a re-export: the modules
-- are parameterised by the ambient structure.
------------------------------------------------------------------------

module Categories.Object.Algebra where

import Categories.Object.CommutativeRing
import Categories.Object.OrderedField
import Categories.Object.OrderedField.Properties
import Categories.Object.OrderedField.Bounds
import Categories.Object.OrderedField.Lattice
import Categories.Object.OrderedField.Naturals
import Categories.Object.OrderedField.Do
import Categories.Object.OrderedField.Rules
import Categories.Object.OrderedField.MaxUpper
import Categories.Object.OrderedField.Ring
import Categories.Object.OrderedField.Named
