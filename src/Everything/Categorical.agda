{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Every categorical module (Categories.*), through the index modules.
-- One of the three aggregates that `make check` starts from; see
-- Everything.agda.
------------------------------------------------------------------------

module Everything.Categorical where

import Categories.Internal
import Categories.Object.Algebra
import Categories.Object.Algebra.Pilot
import Categories.Object.Numbers
import Categories.Object.Reals.Specification
import Categories.Object.Reals.Construction
import Categories.Object.Reals.Properties
import Categories.Object.Reals.Analysis
import Categories.Object.Reals.Universal
import Categories.Object.Reals.Universal.FromConstruction
import Categories.Object.Reals.Universal.Subfield.Base
import Categories.Object.Reals.Universal.Subfield
