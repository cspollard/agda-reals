{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Internal logic of regular extensive (coherent) and Heyting
-- categories, over generalised elements, with sequences and
-- quotients. An index, not a re-export: the modules are
-- parameterised by the ambient structure.
------------------------------------------------------------------------

module Categories.Internal where

import Categories.Internal.Image
import Categories.Internal.Subobject.Base
import Categories.Internal.Subobject.Lattice
import Categories.Internal.Subobject.Heyting
import Categories.Internal.Cover
import Categories.Internal.Local
import Categories.Internal.Logic
import Categories.Internal.Term
import Categories.Internal.Formula
import Categories.Internal.Induction
import Categories.Internal.PowerObject
import Categories.Internal.Sequence
import Categories.Internal.Tutorial
import Categories.Internal.Instance.Setoids
