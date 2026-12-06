{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The embedding ℚ → ℝ: a ring homomorphism and order embedding; every
-- real is approximated by its own terms; the Archimedean property and
-- density of ℚ (Bishop–Bridges, Ch. 2). The homomorphism laws of
-- fromℚ and the basic laws of fromℕ are also exported standalone.
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Rational where

open import Algebra.Morphism.Structures using (module RingMorphisms)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
open import Data.Real.Bishop.Properties.Ring using (+-*-rawRing)
open import Data.Real.Bishop.Properties.Order using (Above; <-eventually; eventually-<)
import Data.Real.Rational as Q

open RingMorphisms ℚ.+-*-rawRing +-*-rawRing using (IsRingHomomorphism)

------------------------------------------------------------------------
-- fromℚ

-- Sums, negations and products of constant sequences are constant.
fromℚ-+-homo : ∀ p q → fromℚ (p ℚ.+ q) ≃ fromℚ p + fromℚ q
fromℚ-+-homo p q = pointwise-≃ {fromℚ (p ℚ.+ q)} {fromℚ p + fromℚ q} λ _ → refl

fromℚ--‿homo : ∀ p → fromℚ (ℚ.- p) ≃ - fromℚ p
fromℚ--‿homo p = pointwise-≃ {fromℚ (ℚ.- p)} { - fromℚ p} λ _ → refl

fromℚ-0 : fromℚ ℚ.0ℚ ≃ 0ℝ
fromℚ-0 = ≃-refl {0ℝ}

fromℚ-1 : fromℚ ℚ.1ℚ ≃ 1ℝ
fromℚ-1 = ≃-refl {1ℝ}

fromℚ-≡ : ∀ {p q} → p ≡ q → fromℚ p ≃ fromℚ q
fromℚ-≡ {p} refl = ≃-refl {fromℚ p}

opaque
  unfolding *-seq

  fromℚ-*-homo : ∀ p q → fromℚ (p ℚ.* q) ≃ fromℚ p * fromℚ q
  fromℚ-*-homo p q = pointwise-≃ λ _ → refl

fromℚ-isRingHomomorphism : IsRingHomomorphism fromℚ
fromℚ-isRingHomomorphism = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = fromℚ-≡ }
          ; homo              = fromℚ-+-homo
          }
        ; ε-homo = fromℚ-0
        }
      ; *-homo = fromℚ-*-homo
      }
    ; 1#-homo = fromℚ-1
    }
  ; -‿homo = fromℚ--‿homo
  }

fromℚ-mono-< : ∀ {p q} → p ℚ.< q → fromℚ p < fromℚ q
fromℚ-mono-< {p} {q} p<q =
  let (N , lt) = Q.∃1/[1+]< (q ℚ.- p) (Q.p<q⇒0<q-p p<q) in mk< N lt

fromℚ-cancel-< : ∀ {p q} → fromℚ p < fromℚ q → p ℚ.< q
fromℚ-cancel-< {p} {q} (mk< n lt) = Q.0<q-p⇒p<q {q} {p} (ℚ.<-trans (Q.1/[1+]-pos n) lt)

fromℚ-mono-≤ : ∀ {p q} → p ℚ.≤ q → fromℚ p ≤ fromℚ q
fromℚ-mono-≤ p≤q = mk≤ (Q.≤⇒neg-1/[1+]≤ p≤q)

fromℚ-cancel-≤ : ∀ {p q} → fromℚ p ≤ fromℚ q → p ℚ.≤ q
fromℚ-cancel-≤ {p} {q} (mk≤ h) = Q.neg-1/[1+]≤⇒≤ {q} {p} h

------------------------------------------------------------------------
-- Approximation by terms: ∣ x - xₙ ∣ ≤ 1/n

approx : ∀ x n → ∣ x - fromℚ (x [ n ]) ∣ ≤ fromℚ 1/[1+ n ]
approx x n = mk≤ λ m →
  let k = 1 ·⁺ (1 ·⁺ m) in
  Q.approx-arith {x [ k ]} {x [ n ]} k n m
    (ℕ.≤-trans (i≤j·⁺i 1 m) (i≤j·⁺i 1 (1 ·⁺ m))) (regular x k n)

------------------------------------------------------------------------
-- Archimedean property

fromℕ : ℕ → ℝ
fromℕ n = fromℚ (ℕ→ℚ n)

fromℕ-0 : fromℕ 0 ≃ 0ℝ
fromℕ-0 = fromℚ-≡ {ℕ→ℚ 0} {ℚ.0ℚ} Q.ℕ→ℚ-zero

fromℕ-1 : fromℕ 1 ≃ 1ℝ
fromℕ-1 = fromℚ-≡ {ℕ→ℚ 1} {ℚ.1ℚ} Q.ℕ→ℚ-one

-- Stated termwise: going through fromℚ-+-homo makes Agda compare sums
-- of reals by unfolding them to mkℝ, which is slow.
fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≃ fromℕ m + fromℕ n
fromℕ-+ m n = pointwise-≃ {fromℕ (m ℕ.+ n)} {fromℕ m + fromℕ n} λ _ → sym (Q.ℕ→ℚ-homo-+ m n)

fromℕ-suc : ∀ n → fromℕ (ℕ.suc n) ≃ 1ℝ + fromℕ n
fromℕ-suc n = pointwise-≃ {fromℕ (ℕ.suc n)} {1ℝ + fromℕ n} λ _ → Q.ℕ→ℚ-suc n

fromℕ-mono-≤ : ∀ {m n} → m ℕ.≤ n → fromℕ m ≤ fromℕ n
fromℕ-mono-≤ {m} {n} m≤n = fromℚ-mono-≤ {ℕ→ℚ m} {ℕ→ℚ n} (Q.ℕ→ℚ-mono-≤ m≤n)

0≤fromℕ : ∀ n → 0ℝ ≤ fromℕ n
0≤fromℕ n = fromℚ-mono-≤ {ℚ.0ℚ} {ℕ→ℚ n} (Q.0≤ℕ→ℚ n)

-- x₁ ≤ ∣x₁∣ ≤ K_x, so x < K_x + 2.
archimedean : ∀ x → ∃[ n ] x < fromℕ n
archimedean x = 2 ℕ.+ canonicalBound x
  , mk< 0 (Q.arch-arith (x [ 1 ·⁺ 0 ]) (canonicalBound x) (canonicalBound-bound x (1 ·⁺ 0)))

------------------------------------------------------------------------
-- Density of ℚ

-- With h = 1/N ≤ yₘ - xₘ eventually (Bishop–Bridges 2.11), take
-- q = x_k + h/2 for k large: both gaps are eventually at least h/4.
ℚ-dense : ∀ {x y} → x < y → ∃[ q ] x < fromℚ q × fromℚ q < y
ℚ-dense {x} {y} x<y = q , eventually-< {x} {fromℚ q} N₄ M left , eventually-< {fromℚ q} {y} N₄ M right
  where
  e : Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
  e = <-eventually {x} {y} x<y
  N N₄ M k : ℕ
  N = proj₁ e
  N₄ = 1 ·⁺ (1 ·⁺ N)
  M = 1 ·⁺ N₄
  k = 1 ·⁺ M
  q : ℚ
  q = x [ k ] ℚ.+ 1/[1+ 1 ·⁺ N ]
  N≤M : N ℕ.≤ M
  N≤M = ℕ.≤-trans (i≤j·⁺i 1 N) (ℕ.≤-trans (i≤j·⁺i 1 (1 ·⁺ N)) (i≤j·⁺i 1 N₄))
  small : ∀ {i} → M ℕ.≤ i → 1/[1+ i ] ℚ.≤ 1/[1+ M ]
  small = Q.1/[1+]-antimono
  M≤k : M ℕ.≤ k
  M≤k = i≤j·⁺i 1 M
  M≤1·⁺ : ∀ {m} → M ℕ.≤ m → M ℕ.≤ 1 ·⁺ m
  M≤1·⁺ {m} M≤m = ℕ.≤-trans M≤m (i≤j·⁺i 1 m)
  left : Above (λ m → q ℚ.- x [ 1 ·⁺ m ]) N₄ M
  left m M≤m = Q.dense-left N {x [ k ]} {x [ 1 ·⁺ m ]}
    (small M≤k) (small (M≤1·⁺ M≤m)) (regular x k (1 ·⁺ m))
  right : Above (λ m → y [ 1 ·⁺ m ] ℚ.- q) N₄ M
  right m M≤m = Q.dense-right N {x [ k ]} {y [ k ]} {y [ 1 ·⁺ m ]}
    (small M≤k) (small (M≤1·⁺ M≤m)) (regular y k (1 ·⁺ m)) (proj₂ e M N≤M)
