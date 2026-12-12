{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The real numbers by their properties, over an ordered Heyting field F
-- and stdlib's ℚ: the external form of
-- Categories.Object.Reals.Specification, with the same names and fields.
--
--   IsArchimedean               (Data.Real.Abstract.Archimedean)
--   IsCauchyComplete            (Data.Real.Abstract.Complete)
--   IsRationallyApproximable    every x is the limit of a regular
--                               sequence of rationals
--   IsDedekindComplete          every cut of ℚ (Specification.Cut) has a
--                               value
--
-- The bundles DedekindReals and CauchyReals are in
-- Data.Real.Specification.Bundles.  As in Data.Real.Abstract.
-- Archimedean the field is a module parameter, so that each predicate
-- takes it as its first argument.
--
-- The map ℚ → F is  ⌜ p / (d+1) ⌝ = fromℤ p * 1/[1+ d ].  Equality on ℚ
-- is propositional, so ⌜_⌝ needs no congruence proof, and only what the
-- statements use is proved about it (⌜0⌝, ⌜1⌝; additivity and
-- multiplicativity are not needed).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Specification
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Level using (suc; _⊔_)
open import Relation.Unary using (Pred)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_)
open import Data.Rational.Base as ℚ using (ℚ)
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_)

open import Data.Real.Specification.Cut public using (IsCut)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; 1/[1+]-inverse; IsRegular; IsLimit)

------------------------------------------------------------------------
-- The map ℚ → F

fromℤ : ℤ → A
fromℤ (+ n)    = fromℕ n
fromℤ -[1+ n ] = - fromℕ (ℕ.suc n)

⌜_⌝ : ℚ → A
⌜ q ⌝ = fromℤ (ℚ.↥ q) * 1/[1+ ℚ.denominator-1 q ]

⌜0⌝ : ⌜ ℚ.0ℚ ⌝ ≈ 0#
⌜0⌝ = zeroˡ _

⌜1⌝ : ⌜ ℚ.1ℚ ⌝ ≈ 1#
⌜1⌝ = 1/[1+]-inverse 0

------------------------------------------------------------------------
-- Rational approximation

record IsRationallyApproximable : Set (a ⊔ ℓ₃) where
  field
    approximate : ∀ x → Σ[ q ∈ (ℕ → ℚ) ] (IsRegular (⌜_⌝ ∘ q) × IsLimit (⌜_⌝ ∘ q) x)

------------------------------------------------------------------------
-- Dedekind completeness

-- x is the value of the cut: L = {q | q < x}, U = {q | x < q}.
record IsCutValue (L U : Pred ℚ ℓ₃) (x : A) : Set ℓ₃ where
  field
    lower : ∀ q → L q ⇔ (⌜ q ⌝ < x)
    upper : ∀ q → U q ⇔ (x < ⌜ q ⌝)

record IsDedekindComplete : Set (a ⊔ suc ℓ₃) where
  field
    value : ∀ (L U : Pred ℚ ℓ₃) → IsCut L U → Σ[ x ∈ A ] IsCutValue L U x
