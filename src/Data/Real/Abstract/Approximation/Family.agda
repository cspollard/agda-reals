{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Consing onto an ℕ-indexed family, as used to sum over the vertices of
-- a grid one coordinate at a time (Approximation.Grid):
--
--   x ∷ᶠ p       x in front of p: (x ∷ᶠ p) 0 = x, (x ∷ᶠ p) (1 + j) = p j
--
-- Moved from agda-nn (https://github.com/cspollard/agda-nn, UAT.Family).
------------------------------------------------------------------------

module Data.Real.Abstract.Approximation.Family where

open import Data.Nat.Base using (ℕ; zero; suc)

module _ {a} {A : Set a} where

  infixr 5 _∷ᶠ_

  _∷ᶠ_ : A → (ℕ → A) → ℕ → A
  (x ∷ᶠ p) zero    = x
  (x ∷ᶠ p) (suc j) = p j
