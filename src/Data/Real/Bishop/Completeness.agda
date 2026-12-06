{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cauchy completeness of the Bishop reals (Bishop–Bridges, Ch. 2):
-- every regular sequence of reals has a limit, and every Cauchy
-- sequence with a modulus converges. Limits are unique, respect _≃_,
-- and commute with constants, negation and sums.
------------------------------------------------------------------------

module Data.Real.Bishop.Completeness where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃-syntax; Σ-syntax; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality using (≃-refl)
open import Data.Real.Bishop.Properties.Distance
import Data.Real.Rational as Q

------------------------------------------------------------------------
-- Sequences of reals, indexed as in Data.Real.Bishop.Base (shifted by one)

Seq : Set
Seq = ℕ → ℝ

IsRegularSeq : Seq → Set
IsRegularSeq xs = ∀ m n → ∣ xs m - xs n ∣ ≤ fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])

-- The modulus N is data (∃ is Σ).
IsCauchy : Seq → Set
IsCauchy xs = ∀ k → ∃[ N ] ∀ m n →
  N ℕ.≤ m → N ℕ.≤ n → ∣ xs m - xs n ∣ ≤ fromℚ 1/[1+ k ]

ConvergesTo : Seq → ℝ → Set
ConvergesTo xs x = ∀ k → ∃[ N ] ∀ n →
  N ℕ.≤ n → ∣ xs n - x ∣ ≤ fromℚ 1/[1+ k ]

------------------------------------------------------------------------
-- Limits of regular sequences (Bishop–Bridges 2.6)

-- The diagonal: the n-th term of the limit is the 2n-th term of the
-- 2n-th real.
limit-seq : Seq → ℕ → ℚ
limit-seq xs n = xs (1 ·⁺ n) [ 1 ·⁺ n ]

-- ∣ xs a [a] - xs b [b] ∣ ≤ (1/a + 1/b) + 1/a + 1/b = 1/m + 1/n.
limit-regular : ∀ xs → IsRegularSeq xs → IsRegular (limit-seq xs)
limit-regular xs r m n =
  ℚ.≤-trans (dist-terms {xs a} {xs b} {1/[1+ a ] ℚ.+ 1/[1+ b ]} (r a b) a b)
            (ℚ.≤-reflexive (Q.limit-arith m n))
  where
  a b : ℕ
  a = 1 ·⁺ m
  b = 1 ·⁺ n

limit : (xs : Seq) → IsRegularSeq xs → ℝ
limit xs r = mkℝ (limit-seq xs) (limit-regular xs r)

limit-bound : ∀ xs (r : IsRegularSeq xs) n → ∣ xs n - limit xs r ∣ ≤ fromℚ 1/[1+ n ]
limit-bound xs r n = dist-from-terms {xs n} {limit xs r} {1/[1+ n ]} step
  where
  step : ∀ m → ℚ.∣ xs n [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- limit-seq xs (1 ·⁺ (1 ·⁺ m)) ∣
               ℚ.≤ 1/[1+ n ] ℚ.+ 1/[1+ m ]
  step m = ℚ.≤-trans (dist-terms {xs n} {xs a} {1/[1+ n ] ℚ.+ 1/[1+ a ]} (r n a) k a)
                     (Q.bound-arith 1/[1+ n ] m)
    where
    k a : ℕ
    k = 1 ·⁺ (1 ·⁺ m)
    a = 1 ·⁺ k

------------------------------------------------------------------------
-- Cauchy completeness

-- For m, n ≥ 2k: ∣ xₘ - xₙ ∣ ≤ 1/m + 1/n ≤ 1/k.
regular⇒cauchy : ∀ {xs} → IsRegularSeq xs → IsCauchy xs
regular⇒cauchy {xs} r k = 1 ·⁺ k , λ m n km kn →
  dist-weaken {xs m} {xs n} (Q.cauchy-arith k m n km kn) (r m n)

-- Pass to the subsequence at the running maximum M j of the moduli: it
-- is regular, and xs converges to its limit (Bishop–Bridges 2.7).
cauchy⇒convergent : ∀ xs → IsCauchy xs → Σ[ x ∈ ℝ ] ConvergesTo xs x
cauchy⇒convergent xs C = limit (λ j → xs (M j)) r , conv
  where
  N M : ℕ → ℕ
  N k = proj₁ (C k)
  M ℕ.zero    = N 0
  M (ℕ.suc j) = M j ℕ.⊔ N (ℕ.suc j)

  M-mono′ : ∀ {i j} → i ℕ.≤′ j → M i ℕ.≤ M j
  M-mono′ ℕ.≤′-refl         = ℕ.≤-refl
  M-mono′ (ℕ.≤′-step {j} p) = ℕ.≤-trans (M-mono′ p) (ℕ.m≤m⊔n (M j) (N (ℕ.suc j)))

  M-mono : ∀ {i j} → i ℕ.≤ j → M i ℕ.≤ M j
  M-mono i≤j = M-mono′ (ℕ.≤⇒≤′ i≤j)

  N≤M : ∀ j → N j ℕ.≤ M j
  N≤M ℕ.zero    = ℕ.≤-refl
  N≤M (ℕ.suc j) = ℕ.m≤n⊔m (M j) (N (ℕ.suc j))

  close : ∀ j {m n} → M j ℕ.≤ m → M j ℕ.≤ n → ∣ xs m - xs n ∣ ≤ fromℚ 1/[1+ j ]
  close j {m} {n} jm jn = proj₂ (C j) m n (ℕ.≤-trans (N≤M j) jm) (ℕ.≤-trans (N≤M j) jn)

  -- The subsequence is written out as a λ, not a `where` alias: an alias
  -- is not syntactically xs (M j), so comparing the two unfolds ℚ
  -- arithmetic (Performance.md).
  r : IsRegularSeq (λ j → xs (M j))
  r m n = dist-weaken {xs (M m)} {xs (M n)} (Q.1/[1+]-⊓ m n)
    (close (m ℕ.⊓ n) (M-mono (ℕ.m⊓n≤m m n)) (M-mono (ℕ.m⊓n≤n m n)))

  -- ∣ xₙ - x ∣ ≤ ∣ xₙ - x_{M j} ∣ + ∣ x_{M j} - x ∣ ≤ 1/j + 1/j, with j = 2k.
  conv : ConvergesTo xs (limit (λ j → xs (M j)) r)
  conv k = M j , λ n Mj≤n →
    dist-weaken {xs n} {limit (λ j → xs (M j)) r} (ℚ.≤-reflexive (Q.1/[1+1·⁺]-half k))
      (dist-trans {xs n} {xs (M j)} {limit (λ j → xs (M j)) r}
        (close j Mj≤n ℕ.≤-refl) (limit-bound (λ j → xs (M j)) r j))
    where
    j : ℕ
    j = 1 ·⁺ k

-- ∣ x - y ∣ ≤ ∣ x - xₙ ∣ + ∣ xₙ - y ∣ ≤ 1/j + 1/j for n large, with j = 2k.
limit-unique : ∀ {xs x y} → ConvergesTo xs x → ConvergesTo xs y → x ≃ y
limit-unique {xs} {x} {y} cx cy = dist-zero {x} {y} step
  where
  step : ∀ k → ∣ x - y ∣ ≤ fromℚ 1/[1+ k ]
  step k = dist-weaken {x} {y} (ℚ.≤-reflexive (Q.1/[1+1·⁺]-half k))
    (dist-trans {x} {xs n} {y}
      (dist-sym {xs n} {x} (proj₂ (cx j) n (ℕ.m≤m⊔n (proj₁ (cx j)) (proj₁ (cy j)))))
      (proj₂ (cy j) n (ℕ.m≤n⊔m (proj₁ (cx j)) (proj₁ (cy j)))))
    where
    j n : ℕ
    j = 1 ·⁺ k
    n = proj₁ (cx j) ℕ.⊔ proj₁ (cy j)

------------------------------------------------------------------------
-- Limits respect equality, and limit arithmetic

ConvergesTo-resp-≃ : ∀ {xs x y} → x ≃ y → ConvergesTo xs x → ConvergesTo xs y
ConvergesTo-resp-≃ {xs} {x} {y} x≃y cx k = proj₁ (cx k) , λ n N≤n →
  dist-weaken {xs n} {y} (ℚ.≤-reflexive (ℚ.+-identityʳ 1/[1+ k ]))
    (dist-trans {xs n} {x} {y} (proj₂ (cx k) n N≤n) (≃⇒dist {x} {y} x≃y))

limit-const : ∀ x → ConvergesTo (λ _ → x) x
limit-const x k = 0 , λ _ _ →
  dist-weaken {x} {x} (ℚ.<⇒≤ (Q.1/[1+]-pos k)) (≃⇒dist {x} {x} (≃-refl {x}))

limit-neg : ∀ {xs x} → ConvergesTo xs x → ConvergesTo (λ n → - xs n) (- x)
limit-neg {xs} {x} cx k = proj₁ (cx k) , λ n N≤n → dist-neg {xs n} {x} (proj₂ (cx k) n N≤n)

-- Run both sequences to within 1/j, j = 2k, and add the bounds.
limit-+ : ∀ {xs ys x y} → ConvergesTo xs x → ConvergesTo ys y →
          ConvergesTo (λ n → xs n + ys n) (x + y)
limit-+ {xs} {ys} {x} {y} cx cy k = N , λ n N≤n →
  dist-weaken {xs n + ys n} {x + y} (ℚ.≤-reflexive (Q.1/[1+1·⁺]-half k))
    (dist-+ {xs n} {x} {ys n} {y}
      (proj₂ (cx j) n (ℕ.≤-trans (ℕ.m≤m⊔n (proj₁ (cx j)) (proj₁ (cy j))) N≤n))
      (proj₂ (cy j) n (ℕ.≤-trans (ℕ.m≤n⊔m (proj₁ (cx j)) (proj₁ (cy j))) N≤n)))
  where
  j N : ℕ
  j = 1 ·⁺ k
  N = proj₁ (cx j) ℕ.⊔ proj₁ (cy j)
