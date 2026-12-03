{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Every rational as (a − b) · 1/(d+1) with a, b, d natural numbers.
--
-- Used to name a stdlib rational inside a rationals object built from
-- the naturals alone (M6, Setoids).
------------------------------------------------------------------------

module Reals.Rational.Represent where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤ
open import Data.Rational.Base
open import Data.Rational.Properties using (toℚᵘ-injective; toℚᵘ-homo-+; toℚᵘ-homo-*; toℚᵘ-homo‿-)
open import Data.Rational.Unnormalised.Base as ℚᵘ using (ℚᵘ; mkℚᵘ; *≡*) renaming (_≃_ to _≃ᵘ_)
import Data.Rational.Unnormalised.Properties as ℚᵘ
open import Relation.Binary.PropositionalEquality

open import Reals.Rational using (1/[1+_]; ℕ→ℚ; toℚᵘ-/; /1-homo-+)

-- The positive and negative parts of an integer.
posPart negPart : ℤ → ℕ
posPart (+ n)    = n
posPart -[1+ n ] = 0
negPart (+ n)    = 0
negPart -[1+ n ] = suc n

posPart-negPart : ∀ i → + posPart i ℤ.- + negPart i ≡ i
posPart-negPart (+ n)    = ℤ.+-identityʳ (+ n)
posPart-negPart -[1+ n ] = refl

-- The three naturals naming p.
numPos numNeg den : ℚ → ℕ
numPos p = posPart (↥ p)
numNeg p = negPart (↥ p)
den    p = ℚ.denominator-1 p

private
  sub-ᵘ : ∀ a b → toℚᵘ (ℕ→ℚ a - ℕ→ℚ b) ≃ᵘ mkℚᵘ (+ a ℤ.- + b) 0
  sub-ᵘ a b = ℚᵘ.≃-trans (toℚᵘ-homo-+ (ℕ→ℚ a) (- ℕ→ℚ b))
    (ℚᵘ.≃-trans (ℚᵘ.+-cong (toℚᵘ-/′ a) (ℚᵘ.≃-trans (toℚᵘ-homo‿- (ℕ→ℚ b)) (ℚᵘ.-‿cong (toℚᵘ-/′ b))))
    (*≡* (cong (ℤ._* + 1) (cong₂ ℤ._+_ (ℤ.*-identityʳ (+ a)) (ℤ.*-identityʳ (ℤ.- + b))))))
    where
    opaque
      unfolding ℕ→ℚ
      toℚᵘ-/′ : ∀ n → toℚᵘ (ℕ→ℚ n) ≃ᵘ mkℚᵘ (+ n) 0
      toℚᵘ-/′ n = toℚᵘ-/ (+ n) 0

  opaque
    unfolding 1/[1+_]
    recip-ᵘ : ∀ d → toℚᵘ 1/[1+ d ] ≃ᵘ mkℚᵘ (+ 1) d
    recip-ᵘ d = toℚᵘ-/ (+ 1) d

  scale-ᵘ : ∀ i d → mkℚᵘ i 0 ℚᵘ.* mkℚᵘ (+ 1) d ≃ᵘ mkℚᵘ i d
  scale-ᵘ i d = *≡* (cong₂ ℤ._*_ (ℤ.*-identityʳ i) (cong (λ k → + suc k) (sym (ℕ.+-identityʳ d))))

represent : ∀ p → (ℕ→ℚ (numPos p) - ℕ→ℚ (numNeg p)) * 1/[1+ den p ] ≡ p
represent p@(mkℚ n d _) = toℚᵘ-injective
  (ℚᵘ.≃-trans (toℚᵘ-homo-* (ℕ→ℚ (posPart n) - ℕ→ℚ (negPart n)) 1/[1+ d ])
  (ℚᵘ.≃-trans (ℚᵘ.*-cong (sub-ᵘ (posPart n) (negPart n)) (recip-ᵘ d))
  (ℚᵘ.≃-trans (scale-ᵘ (+ posPart n ℤ.- + negPart n) d)
  (*≡* (cong (ℤ._* + suc d) (posPart-negPart n))))))

-- ℕ→ℚ on zero and successor.
opaque
  unfolding ℕ→ℚ

  ℕ→ℚ-zero : ℕ→ℚ 0 ≡ 0ℚ
  ℕ→ℚ-zero = refl

  ℕ→ℚ-one : ℕ→ℚ 1 ≡ 1ℚ
  ℕ→ℚ-one = refl

ℕ→ℚ-suc : ∀ n → ℕ→ℚ (suc n) ≡ 1ℚ + ℕ→ℚ n
ℕ→ℚ-suc n = trans (sym (/1-homo-+ 1 n)) (cong (_+ ℕ→ℚ n) ℕ→ℚ-one)
