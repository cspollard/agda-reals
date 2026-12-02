{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Internal logic of regular extensive (coherent) and Heyting
-- categories, over generalised elements (M2). Not re-exported as a
-- whole: the modules are parameterised by the ambient structure.
------------------------------------------------------------------------

module Categories.Internal where

import Categories.Internal.Image
import Categories.Internal.Subobject.Base
import Categories.Internal.Subobject.Lattice
import Categories.Internal.Subobject.Heyting
import Categories.Internal.Logic
import Categories.Internal.Instance.Setoids
