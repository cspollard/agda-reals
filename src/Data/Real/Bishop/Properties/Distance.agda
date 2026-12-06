{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Distance bounds ∣ x - y ∣ ≤ c for rational c: their relation to the
-- terms of x and y, symmetry, the triangle inequality, and x ≃ y when
-- the distance is arbitrarily small (Bishop–Bridges, Ch. 2). Equal
-- reals are at distance zero, and bounds add under sums (dist-+) and
-- survive negation (dist-neg).
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Distance where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Relation.Binary.PropositionalEquality.Core using (cong; sym)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Order using (≤-trans)
open import Data.Real.Bishop.Properties.Rational using (fromℚ-mono-≤)
import Data.Real.Rational as Q

-- From a distance bound to the terms: ∣ xᵢ - yⱼ ∣ ≤ c + 1/i + 1/j.
-- Estimate through an arbitrary k, ∣ xᵢ - xₖ ∣ + ∣ xₖ - yₖ ∣ + ∣ yₖ - yⱼ ∣,
-- and let k grow.
dist-terms : ∀ {x y c} → ∣ x - y ∣ ≤ fromℚ c → ∀ i j →
             ℚ.∣ x [ i ] ℚ.- y [ j ] ∣ ℚ.≤ (c ℚ.+ 1/[1+ i ]) ℚ.+ 1/[1+ j ]
dist-terms {x} {y} {c} (mk≤ h) i j = Q.≤-from-1/[1+] step
  where
  step : ∀ m → ℚ.∣ x [ i ] ℚ.- y [ j ] ∣ ℚ.≤ ((c ℚ.+ 1/[1+ i ]) ℚ.+ 1/[1+ j ]) ℚ.+ 1/[1+ m ]
  step m = Q.dist-arith {x [ i ]} {x [ k ]} {y [ k ]} {y [ j ]} {c} {1/[1+ i ]} {1/[1+ j ]}
             {1/[1+ k ]} {1/[1+ n ]} {1/[1+ k ]} m
             k≤ ℚ.≤-refl k≤ (regular x i k) (h n) (regular y k j)
    where
    n k : ℕ
    n = 1 ·⁺ (1 ·⁺ m)
    k = 1 ·⁺ (1 ·⁺ n)
    k≤ : 1/[1+ k ] ℚ.≤ 1/[1+ n ]
    k≤ = Q.1/[1+]-antimono (ℕ.≤-trans (i≤j·⁺i 1 n) (i≤j·⁺i 1 (1 ·⁺ n)))

-- Conversely: bounds on the terms give a distance bound.
dist-from-terms : ∀ {x y c} →
  (∀ m → ℚ.∣ x [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- y [ 1 ·⁺ (1 ·⁺ m) ] ∣ ℚ.≤ c ℚ.+ 1/[1+ m ]) →
  ∣ x - y ∣ ≤ fromℚ c
dist-from-terms {x} {y} {c} h = mk≤ λ m →
  Q.≤+⇒neg≤- {ℚ.∣ x [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- y [ 1 ·⁺ (1 ·⁺ m) ] ∣} {c} {1/[1+ m ]} (h m)

dist-weaken : ∀ {x y c d} → c ℚ.≤ d → ∣ x - y ∣ ≤ fromℚ c → ∣ x - y ∣ ≤ fromℚ d
dist-weaken {x} {y} {c} {d} c≤d h = ≤-trans {∣ x - y ∣} {fromℚ c} {fromℚ d} h (fromℚ-mono-≤ c≤d)

dist-sym : ∀ {x y c} → ∣ x - y ∣ ≤ fromℚ c → ∣ y - x ∣ ≤ fromℚ c
dist-sym {x} {y} {c} h = dist-from-terms {y} {x} {c} step
  where
  step : ∀ m → ℚ.∣ y [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- x [ 1 ·⁺ (1 ·⁺ m) ] ∣ ℚ.≤ c ℚ.+ 1/[1+ m ]
  step m = ℚ.≤-trans (Q.∣p-q∣≤e-sym {x [ k ]} {y [ k ]} (dist-terms {x} {y} {c} h k k))
                     (Q.sym-arith c m)
    where
    k : ℕ
    k = 1 ·⁺ (1 ·⁺ m)

-- The triangle inequality
dist-trans : ∀ {x y z c d} → ∣ x - y ∣ ≤ fromℚ c → ∣ y - z ∣ ≤ fromℚ d →
             ∣ x - z ∣ ≤ fromℚ (c ℚ.+ d)
dist-trans {x} {y} {z} {c} {d} xy yz = dist-from-terms {x} {z} {c ℚ.+ d} step
  where
  step : ∀ m → ℚ.∣ x [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- z [ 1 ·⁺ (1 ·⁺ m) ] ∣ ℚ.≤ (c ℚ.+ d) ℚ.+ 1/[1+ m ]
  step m = Q.≤-from-1/[1+] λ l →
    Q.trans-arith {x [ k ]} {y [ 1 ·⁺ l ]} {z [ k ]} {c} {d} m l
      (dist-terms {x} {y} {c} xy k (1 ·⁺ l)) (dist-terms {y} {z} {d} yz (1 ·⁺ l) k)
    where
    k : ℕ
    k = 1 ·⁺ (1 ·⁺ m)

-- Arbitrarily close reals are equal.
dist-zero : ∀ {x y} → (∀ k → ∣ x - y ∣ ≤ fromℚ 1/[1+ k ]) → x ≃ y
dist-zero {x} {y} h = mk≃ λ n → Q.≤-from-1/[1+] (step n)
  where
  step : ∀ n k → ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.≤ 2/[1+ n ] ℚ.+ 1/[1+ k ]
  step n k = ℚ.≤-trans (dist-terms {x} {y} {1/[1+ k ]} (h k) n n)
                       (ℚ.≤-reflexive (Q.dist-zero-arith 1/[1+ k ] n))

-- Equal reals are at distance zero: ∣ xₖ - yₖ ∣ ≤ 2/k at k = 4m.
≃⇒dist : ∀ {x y} → x ≃ y → ∣ x - y ∣ ≤ fromℚ ℚ.0ℚ
≃⇒dist {x} {y} (mk≃ h) = dist-from-terms {x} {y} {ℚ.0ℚ} step
  where
  step : ∀ m → ℚ.∣ x [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- y [ 1 ·⁺ (1 ·⁺ m) ] ∣ ℚ.≤ ℚ.0ℚ ℚ.+ 1/[1+ m ]
  step m = ℚ.≤-trans (h (1 ·⁺ (1 ·⁺ m)))
             (ℚ.≤-trans (ℚ.≤-reflexive (cong (ℚ._+ K) (sym (ℚ.+-identityˡ K)))) (Q.sym-arith ℚ.0ℚ m))
    where
    K : ℚ
    K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]

-- Distance bounds add under sums and are preserved by negation.
dist-+ : ∀ {x y u v c d} → ∣ x - y ∣ ≤ fromℚ c → ∣ u - v ∣ ≤ fromℚ d →
         ∣ (x + u) - (y + v) ∣ ≤ fromℚ (c ℚ.+ d)
dist-+ {x} {y} {u} {v} {c} {d} xy uv = dist-from-terms {x + u} {y + v} {c ℚ.+ d} step
  where
  step : ∀ m → ℚ.∣ (x + u) [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- (y + v) [ 1 ·⁺ (1 ·⁺ m) ] ∣ ℚ.≤ (c ℚ.+ d) ℚ.+ 1/[1+ m ]
  step m = ℚ.≤-trans (Q.∣[p+q]-[r+s]∣≤ (x [ k ]) (u [ k ]) (y [ k ]) (v [ k ]))
             (ℚ.≤-trans (ℚ.+-mono-≤ (dist-terms {x} {y} {c} xy k k) (dist-terms {u} {v} {d} uv k k))
                        (Q.plus-arith c d m))
    where
    k : ℕ
    k = 1 ·⁺ (1 ·⁺ (1 ·⁺ m))

dist-neg : ∀ {x y c} → ∣ x - y ∣ ≤ fromℚ c → ∣ (- x) - (- y) ∣ ≤ fromℚ c
dist-neg {x} {y} {c} h = dist-from-terms { - x} { - y} {c} step
  where
  step : ∀ m → ℚ.∣ ℚ.- x [ 1 ·⁺ (1 ·⁺ m) ] ℚ.- ℚ.- y [ 1 ·⁺ (1 ·⁺ m) ] ∣ ℚ.≤ c ℚ.+ 1/[1+ m ]
  step m = ℚ.≤-trans (ℚ.≤-reflexive (Q.∣-p--q∣≡∣p-q∣ (x [ k ]) (y [ k ])))
             (ℚ.≤-trans (dist-terms {x} {y} {c} h k k) (Q.sym-arith c m))
    where
    k : ℕ
    k = 1 ·⁺ (1 ·⁺ m)
