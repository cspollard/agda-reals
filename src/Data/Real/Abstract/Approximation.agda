{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Approximation of uniformly continuous functions on a box over an
-- Archimedean ordered Heyting field: consing onto ℕ-indexed families
-- (Family), sums over the vertices of a grid and Freudenthal
-- interpolation (Grid), Bernstein's theorem on the unit box and on
-- general boxes (Bernstein), and the Bernstein polynomials in the
-- monomial basis, with Weierstrass' theorem on [0, 1]
-- (Bernstein.Coefficients).  Box continuity itself is
-- Data.Real.Abstract.Continuity.Box.
------------------------------------------------------------------------

module Data.Real.Abstract.Approximation where

import Data.Real.Abstract.Approximation.Family
import Data.Real.Abstract.Approximation.Grid
import Data.Real.Abstract.Approximation.Bernstein
import Data.Real.Abstract.Approximation.Bernstein.Coefficients
