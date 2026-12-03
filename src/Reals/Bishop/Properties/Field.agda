{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop reals form a Heyting field (Bishop–Bridges, Ch. 2;
-- Troelstra–van Dalen, Ch. 5; stdlib's Algebra.Apartness).
------------------------------------------------------------------------

module Reals.Bishop.Properties.Field where

open import Algebra.Apartness.Bundles using (HeytingField)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Reals.Bishop.Base
open import Reals.Bishop.Properties.Equality
open import Reals.Bishop.Properties.Ring
open import Reals.Bishop.Properties.Order
import Reals.Rational as Q
open import Algebra.Apartness.Structures _≃_ _#_ _+_ _*_ (-_) 0ℝ 1ℝ
  using (IsHeytingCommutativeRing; IsHeytingField)
open import Algebra.Definitions _≃_ using (Invertible)

open +-*-Solver using (solve; _:=_; _:+_; _:*_)

------------------------------------------------------------------------
-- Inverses

opaque
  unfolding *-seq

  -- x_i · (1/x_j) - 1 = (x_i - x_j) · (1/x_j), and ∣1/x_j∣ ≤ N+1.
  inv-inverseʳ : ∀ x (x#0 : x # 0ℝ) → x * inv x x#0 ≃ 1ℝ
  inv-inverseʳ x x#0 = ≃-by-bound {x * inv x x#0} {1ℝ} (K ℚ.+ K) bound
    where
    a : AwayFromZero x
    a = #0⇒awayFromZero x#0
    N : ℕ
    N = AwayFromZero.N a
    K : ℚ
    K = ℕ→ℚ (ℕ.suc N)
    bound : ∀ n → ℚ.∣ x [ *-index x (inv x x#0) n ] ℚ.* inv x x#0 [ *-index x (inv x x#0) n ] ℚ.- ℚ.1ℚ ∣
                  ℚ.≤ (K ℚ.+ K) ℚ.* 1/[1+ n ]
    bound n = begin
      ℚ.∣ p ℚ.* iq ℚ.- ℚ.1ℚ ∣            ≡⟨ cong ℚ.∣_∣ (Q.recip-close p q iq inverse) ⟩
      ℚ.∣ (p ℚ.- q) ℚ.* iq ∣             ≤⟨ Q.∣pq∣≤ {p ℚ.- q} {iq} (regular x i j) recip ⟩
      (1/[1+ i ] ℚ.+ 1/[1+ j ]) ℚ.* K    ≤⟨ ℚ.*-monoʳ-≤-nonNeg K {{ℚ.nonNegative (Q.0≤ℕ→ℚ (ℕ.suc N))}}
                                              (ℚ.+-mono-≤ (Q.1/[1+]-antimono n≤i) (Q.1/[1+]-antimono n≤j)) ⟩
      (1/[1+ n ] ℚ.+ 1/[1+ n ]) ℚ.* K    ≡⟨ solve 2 (λ u K → (u :+ u) :* K := (K :+ K) :* u) refl 1/[1+ n ] K ⟩
      (K ℚ.+ K) ℚ.* 1/[1+ n ]            ∎
      where
      open ℚ.≤-Reasoning
      i j : ℕ
      i = *-index x (inv x x#0) n
      j = inv-index N i
      p q iq : ℚ
      p = x [ i ]
      q = x [ j ]
      iq = inv x x#0 [ i ]
      inverse : q ℚ.* iq ≡ ℚ.1ℚ
      inverse = ℚ.*-inverseʳ q {{awayFromZero⇒nonZero a j (N≤inv-index N i)}}
      recip : ℚ.∣ iq ∣ ℚ.≤ K
      recip = Q.recip-bound N q iq (AwayFromZero.bound a j (N≤inv-index N i)) inverse
      n≤i : n ℕ.≤ i
      n≤i = n≤*-index x (inv x x#0) n
      n≤j : n ℕ.≤ j
      n≤j = ℕ.≤-trans n≤i (ℕ.≤-trans (ℕ.m≤m⊔n i N) (i≤j·⁺i (N ·⁺ N) (i ℕ.⊔ N)))

-- Inverses are unique, so equal reals have equal inverses.
inv-cong : ∀ {x y} (x#0 : x # 0ℝ) (y#0 : y # 0ℝ) → x ≃ y → inv x x#0 ≃ inv y y#0
inv-cong {x} {y} x#0 y#0 x≃y =
  let ix = inv x x#0
      iy = inv y y#0
  in begin
  ix                ≈⟨ ≃-sym (*-identityʳ ix) ⟩
  ix * 1ℝ           ≈⟨ *-cong {ix} {ix} {1ℝ} {y * iy} (≃-refl {ix}) (≃-sym (inv-inverseʳ y y#0)) ⟩
  ix * (y * iy)     ≈⟨ *-cong {ix} {ix} {y * iy} {x * iy} (≃-refl {ix})
                         (*-cong {y} {x} {iy} {iy} (≃-sym x≃y) (≃-refl {iy})) ⟩
  ix * (x * iy)     ≈⟨ ≃-sym (*-assoc ix x iy) ⟩
  (ix * x) * iy     ≈⟨ *-cong {ix * x} {1ℝ} {iy} {iy}
                         (≃-trans {ix * x} {x * ix} {1ℝ} (*-comm ix x) (inv-inverseʳ x x#0))
                         (≃-refl {iy}) ⟩
  1ℝ * iy           ≈⟨ *-identityˡ iy ⟩
  iy                ∎
  where open SetoidReasoning ≃-setoid

------------------------------------------------------------------------
-- Apartness and invertibility

#⇒-#0 : ∀ {x y} → x # y → (x - y) # 0ℝ
#⇒-#0 {x} {y} (inj₁ x<y) =
  inj₁ (<-respʳ-≃ {x - y} {y - y} {0ℝ} (-‿inverseʳ y) (+-monoˡ-< (- y) {x} {y} x<y))
#⇒-#0 {x} {y} (inj₂ y<x) =
  inj₂ (<-respˡ-≃ {y - y} {0ℝ} {x - y} (-‿inverseʳ y) (+-monoˡ-< (- y) {y} {x} y<x))

sub-add : ∀ x y → (x - y) + y ≃ x
sub-add x y = ≃-trans {(x - y) + y} {x + (- y + y)} {x} (+-assoc x (- y) y)
  (≃-trans {x + (- y + y)} {x + 0ℝ} {x}
    (+-cong {x} {x} { - y + y } {0ℝ} (≃-refl {x}) (-‿inverseˡ y)) (+-identityʳ x))

-#0⇒# : ∀ {x y} → (x - y) # 0ℝ → x # y
-#0⇒# {x} {y} (inj₁ lt) = inj₁
  (<-respˡ-≃ {(x - y) + y} {x} {y} (sub-add x y)
    (<-respʳ-≃ {(x - y) + y} {0ℝ + y} {y} (+-identityˡ y) (+-monoˡ-< y {x - y} {0ℝ} lt)))
-#0⇒# {x} {y} (inj₂ lt) = inj₂
  (<-respʳ-≃ {y} {(x - y) + y} {x} (sub-add x y)
    (<-respˡ-≃ {0ℝ + y} {y} {(x - y) + y} (+-identityˡ y) (+-monoˡ-< y {0ℝ} {x - y} lt)))

opaque
  unfolding *-seq

  -- If w z > 0 then w is bounded away from 0, since ∣z∣ is bounded.
  positive-*⇒awayFromZeroˡ : ∀ w z → Positive (w * z) → AwayFromZero w
  positive-*⇒awayFromZeroˡ w z p = awayFromZero-intro w i lt
    where
    e : Σ ℕ λ N → Above (seq (w * z)) N N
    e = pos-eventually (w * z) p
    N C m i : ℕ
    N = proj₁ e
    C = canonicalBound⁻ z
    m = N ℕ.⊔ (C ·⁺ (1 ·⁺ N))
    i = *-index w z m
    K : ℚ
    K = ℕ→ℚ (ℕ.suc C)
    lt : 1/[1+ i ] ℚ.< ℚ.∣ w [ i ] ∣
    lt = ℚ.*-cancelˡ-<-nonNeg K {{ℚ.nonNegative (Q.0≤ℕ→ℚ (ℕ.suc C))}} (begin-strict
      K ℚ.* 1/[1+ i ]                   ≤⟨ Q.scale-bound K C (1 ·⁺ N) i (ℚ.≤-refl {K})
                                               (ℕ.≤-trans (ℕ.m≤n⊔m N (C ·⁺ (1 ·⁺ N))) (n≤*-index w z m)) ⟩
      1/[1+ 1 ·⁺ N ]                    <⟨ Q.1/[1+1·⁺]<1/[1+] N ⟩
      1/[1+ N ]                         ≤⟨ proj₂ e m (ℕ.m≤m⊔n N (C ·⁺ (1 ·⁺ N))) ⟩
      w [ i ] ℚ.* z [ i ]               ≤⟨ Q.p≤∣p∣ (w [ i ] ℚ.* z [ i ]) ⟩
      ℚ.∣ w [ i ] ℚ.* z [ i ] ∣         ≡⟨ ℚ.∣p*q∣≡∣p∣*∣q∣ (w [ i ]) (z [ i ]) ⟩
      ℚ.∣ w [ i ] ∣ ℚ.* ℚ.∣ z [ i ] ∣   ≤⟨ ℚ.*-monoˡ-≤-nonNeg ℚ.∣ w [ i ] ∣
                                              {{ℚ.nonNegative (ℚ.0≤∣p∣ (w [ i ]))}}
                                              (canonicalBound-bound z i) ⟩
      ℚ.∣ w [ i ] ∣ ℚ.* K               ≡⟨ ℚ.*-comm ℚ.∣ w [ i ] ∣ K ⟩
      K ℚ.* ℚ.∣ w [ i ] ∣               ∎)
      where open ℚ.≤-Reasoning

#⇒invertible : ∀ {x y} → x # y → Invertible 1ℝ _*_ (x - y)
#⇒invertible {x} {y} x#y =
  let w#0 = #⇒-#0 {x} {y} x#y
      z   = inv (x - y) w#0
  in z , ≃-trans {z * (x - y)} {(x - y) * z} {1ℝ} (*-comm z (x - y)) (inv-inverseʳ (x - y) w#0)
       , inv-inverseʳ (x - y) w#0

invertible⇒# : ∀ {x y} → Invertible 1ℝ _*_ (x - y) → x # y
invertible⇒# {x} {y} (z , _ , wz≃1) = -#0⇒# {x} {y} (awayFromZero⇒#0 {x - y}
  (positive-*⇒awayFromZeroˡ (x - y) z (0<⇒positive {(x - y) * z}
    (<-respʳ-≃ {0ℝ} {1ℝ} {(x - y) * z} (≃-sym wz≃1) 0<1))))

------------------------------------------------------------------------
-- Bundles

-- The fields' types use stdlib's own x - y, reached through module
-- copies, so it is not syntactically ours. Passing #⇒invertible whole
-- makes Agda compare the two Invertible types by unfolding; rebuilding
-- the triple compares component types, which is fast (Performance.md).
isHeytingCommutativeRing : IsHeytingCommutativeRing
isHeytingCommutativeRing = record
  { isCommutativeRing   = +-*-isCommutativeRing
  ; isApartnessRelation = #-isApartnessRelation
  ; #⇒invertible        = λ {x} {y} x#y →
      let (z , l , r) = #⇒invertible {x} {y} x#y in z , l , r
  ; invertible⇒#        = λ {x} {y} (z , l , r) → invertible⇒# {x} {y} (z , l , r)
  }

isHeytingField : IsHeytingField
isHeytingField = record
  { isHeytingCommutativeRing = isHeytingCommutativeRing
  ; tight                    = #-tight
  }

heytingField : HeytingField 0ℓ 0ℓ 0ℓ
heytingField = record { isHeytingField = isHeytingField }
