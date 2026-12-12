{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cuts of ℚ, a pair of predicates L and U (the lower and upper sets):
-- inhabited, rounded, disjoint and located (HoTT book, Def. 11.2.1;
-- Troelstra–van Dalen, Constructivism in Mathematics I, §5.5).  The
-- external form of IsCut of Categories.Object.Reals.Specification, with
-- the same fields.  It involves no field.
------------------------------------------------------------------------

module Data.Real.Specification.Cut where

open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Data.Sum.Base using (_⊎_)
open import Data.Rational.Base as ℚ using (ℚ)
open import Function.Bundles using (_⇔_)
open import Relation.Unary using (Pred)

record IsCut {c} (L U : Pred ℚ c) : Set c where
  field
    inhabitedL : Σ[ q ∈ ℚ ] L q
    inhabitedU : Σ[ q ∈ ℚ ] U q
    -- q ∈ L ⇔ ∃ r > q. r ∈ L, and dually for U.
    roundedL   : ∀ q → L q ⇔ (Σ[ r ∈ ℚ ] (q ℚ.< r × L r))
    roundedU   : ∀ q → U q ⇔ (Σ[ r ∈ ℚ ] (r ℚ.< q × U r))
    disjoint   : ∀ q → L q → U q → ⊥
    -- q < r → q ∈ L ∨ r ∈ U
    located    : ∀ {q r} → q ℚ.< r → L q ⊎ U r
