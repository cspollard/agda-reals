{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The complete commutative-ring solver now lives in
-- Data.Real.Abstract.Solver.Ring (stdlib-only, so that the abstract
-- analysis modules can use it); this module re-exports it under its old
-- name for the rest of the library.
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeRing)

module Data.Real.Algebra.Solver.Ring {c ℓ} (CR : CommutativeRing c ℓ) where

open import Data.Real.Abstract.Solver.Ring CR public
