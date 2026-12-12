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
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_)

open import Data.Real.Specification.Cut public using (IsCut)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F
  using (fromℕ; fromℕ-suc; fromℕ-mono-≤; 0≤fromℕ; 0<fromℕ-suc; IsArchimedean)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; Within; IsRegular; IsLimit)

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

-- ⌜ q ⌝ is bounded by a natural.  (Used to derive IsArchimedean.)
fromℤ-≤ : ∀ z → fromℤ z ≤ fromℕ ℤ.∣ z ∣
fromℤ-≤ (+ n)    = ≤-refl
fromℤ-≤ -[1+ n ] = ≤-trans (≤-respʳ-≈ neg0 (-‿anti-≤ (0≤fromℕ (ℕ.suc n)))) (0≤fromℕ (ℕ.suc n))
  where
  neg0 : (- 0#) ≈ 0#
  neg0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

1/[1+]≤1 : ∀ n → 1/[1+ n ] ≤ 1#
1/[1+]≤1 n =
  ≤-respʳ-≈ (1/[1+]-inverse n)
    (≤-respˡ-≈ (*-identityˡ 1/[1+ n ])
      (*-mono-≤-nonneg (<⇒≤ (0<1/[1+] n)) 1≤M))
  where
  1≤M : 1# ≤ fromℕ (ℕ.suc n)
  1≤M = ≤-respˡ-≈ (+-identityʳ 1#) (fromℕ-mono-≤ {1} {ℕ.suc n} (ℕ.s≤s ℕ.z≤n))

⌜⌝≤fromℕ : ∀ q → ⌜ q ⌝ ≤ fromℕ ℤ.∣ ℚ.↥ q ∣
⌜⌝≤fromℕ q =
  ≤-trans
    (*-mono-≤-nonneg (<⇒≤ (0<1/[1+] d)) (fromℤ-≤ (ℚ.↥ q)))
    (≤-respʳ-≈ (*-identityʳ f)
      (≤-respˡ-≈ (*-comm 1/[1+ d ] f)
        (≤-respʳ-≈ (*-comm 1# f)
          (*-mono-≤-nonneg (0≤fromℕ ℤ.∣ ℚ.↥ q ∣) (1/[1+]≤1 d)))))
  where
  d : ℕ
  d = ℚ.denominator-1 q
  f : A
  f = fromℕ ℤ.∣ ℚ.↥ q ∣

fromℕ<suc : ∀ n → fromℕ n < fromℕ (ℕ.suc n)
fromℕ<suc n = <-respˡ-≈ (+-identityˡ (fromℕ n)) (+-mono-< (fromℕ n) 0<1)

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

-- Every x is within 1 of a rational, hence below a natural: Archimedean
-- follows from rational approximation.
approximable⇒archimedean : IsRationallyApproximable → IsArchimedean
approximable⇒archimedean approx = record
  { archimedean = λ x →
      let p   = IsRationallyApproximable.approximate approx x
          q   : ℕ → ℚ
          q   = proj₁ p
          lim : IsLimit (⌜_⌝ ∘ q) x
          lim = proj₂ (proj₂ p)
          m = ℤ.∣ ℚ.↥ (q 0) ∣
          x≤ : x ≤ fromℕ (ℕ.suc m)
          x≤ = ≤-respˡ-≈ (x-y+y≈x x (⌜_⌝ (q 0)))
                 (≤-trans (+-mono-≤-≤ (Within.lower (lim 0)) (⌜⌝≤fromℕ (q 0)))
                          (+-mono-≤ (fromℕ m) (1/[1+]≤1 0)))
      in ℕ.suc (ℕ.suc m) , ≤-<-trans x≤ (fromℕ<suc (ℕ.suc m))
  }
