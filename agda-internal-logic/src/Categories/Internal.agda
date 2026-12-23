{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Internal logic of regular extensive (coherent) and Heyting
-- categories, over generalised elements, with sequences, quotients,
-- parametrised natural numbers and first-order theories. An index,
-- not a re-export: the modules are parameterised by the ambient
-- structure.
--
-- Everything under Categories.Internal is self-contained: it imports
-- only itself, agda-categories and stdlib (`make layout` checks this).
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
import Categories.Internal.NaturalNumbers.Recursion
import Categories.Internal.NaturalNumbers.Arithmetic
import Categories.Internal.Induction
import Categories.Internal.Do.Base
import Categories.Internal.Do.Regular
import Categories.Internal.Do.Coherent
import Categories.Internal.Do.Heyting
import Categories.Internal.Do.Induction
import Categories.Internal.Proof.Substitution
import Categories.Internal.Proof.Syntax
import Categories.Internal.Proof.Soundness
import Categories.Internal.Proof.Rules
import Categories.Internal.Proof.Named.Core
import Categories.Internal.Proof.Named
import Categories.Internal.PowerObject
import Categories.Internal.Sequence
import Categories.Internal.Tutorial
import Categories.Internal.Instance.Setoids
import Categories.Internal.Theory.Syntax
import Categories.Internal.Theory.Semantics.Core
import Categories.Internal.Theory.Semantics
import Categories.Internal.Theory.Embedding
import Categories.Internal.Theory.Negative
import Categories.Internal.Theory.Negative.Heyting
import Categories.Internal.Theory.HeytingFunctor
import Categories.Internal.Theory.Functorial.Terms
import Categories.Internal.Theory.Functorial.Forcing
import Categories.Internal.Theory.Functorial
