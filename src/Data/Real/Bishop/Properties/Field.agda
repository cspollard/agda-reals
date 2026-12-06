{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop reals form a Heyting field (Bishop–Bridges, Ch. 2;
-- Troelstra–van Dalen, Ch. 5; stdlib's Algebra.Apartness).
--
-- Also: division _/_, uniqueness of inverses (inv-unique) and the
-- inverse laws inv-1, inv-involutive, inv-*, inv-neg, 0<-inv, inv<0;
-- #-*-cancel says both factors of a product apart from 0 are too.
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Field where

open import Algebra.Apartness.Bundles using (HeytingField)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using (0ℓ)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
open import Data.Real.Bishop.Properties.Ring
open import Data.Real.Bishop.Properties.Order
open import Data.Real.Bishop.Properties.Monotone
  using (positive-*⇒awayFromZeroʳ; *-monoˡ-<-pos; *-monoʳ-<-pos)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Ring (CommutativeRing.ring +-*-commutativeRing)
  using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive)
open import Algebra.Properties.CommutativeSemigroup
  (CommutativeRing.*-commutativeSemigroup +-*-commutativeRing)
  using () renaming (interchange to *-interchange)
import Data.Real.Rational as Q
open import Algebra.Apartness.Structures _≃_ _#_ _+_ _*_ (-_) 0ℝ 1ℝ
  using (IsHeytingCommutativeRing; IsHeytingField)
open import Algebra.Definitions _≃_ using (Invertible)

open +-*-Solver using (solve; _:=_; _:+_; _:*_)
open CommutativeRing +-*-commutativeRing using ()
  renaming (zeroˡ to *-zeroˡ; zeroʳ to *-zeroʳ)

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

-#0⇒# : ∀ {x y} → (x - y) # 0ℝ → x # y
-#0⇒# {x} {y} (inj₁ lt) = inj₁
  (<-respˡ-≃ {(x - y) + y} {x} {y} (sub-add x y)
    (<-respʳ-≃ {(x - y) + y} {0ℝ + y} {y} (+-identityˡ y) (+-monoˡ-< y {x - y} {0ℝ} lt)))
-#0⇒# {x} {y} (inj₂ lt) = inj₂
  (<-respʳ-≃ {y} {(x - y) + y} {x} (sub-add x y)
    (<-respˡ-≃ {0ℝ + y} {y} {(x - y) + y} (+-identityˡ y) (+-monoˡ-< y {0ℝ} {x - y} lt)))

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
-- Division and further laws of inverses

_/_ : (x y : ℝ) → y # 0ℝ → ℝ
(x / y) y#0 = x * inv y y#0

inv-inverseˡ : ∀ x (x#0 : x # 0ℝ) → inv x x#0 * x ≃ 1ℝ
inv-inverseˡ x x#0 = ≃-trans {inv x x#0 * x} {x * inv x x#0} {1ℝ} (*-comm (inv x x#0) x) (inv-inverseʳ x x#0)

-- A right inverse is the inverse.
inv-unique : ∀ {x y} (x#0 : x # 0ℝ) → x * y ≃ 1ℝ → y ≃ inv x x#0
inv-unique {x} {y} x#0 xy≃1 =
  let ix = inv x x#0
  in begin
  y                 ≈⟨ ≃-sym (*-identityˡ y) ⟩
  1ℝ * y            ≈⟨ *-cong {1ℝ} {ix * x} {y} {y} (≃-sym (inv-inverseˡ x x#0)) (≃-refl {y}) ⟩
  (ix * x) * y      ≈⟨ *-assoc ix x y ⟩
  ix * (x * y)      ≈⟨ *-cong {ix} {ix} {x * y} {1ℝ} (≃-refl {ix}) xy≃1 ⟩
  ix * 1ℝ           ≈⟨ *-identityʳ ix ⟩
  ix                ∎
  where open SetoidReasoning ≃-setoid

-- A factor of a product equal to one is apart from zero.
*≃1⇒#0 : ∀ {x y} → x * y ≃ 1ℝ → x # 0ℝ
*≃1⇒#0 {x} {y} xy≃1 = awayFromZero⇒#0 {x} (positive-*⇒awayFromZeroˡ x y
  (0<⇒positive {x * y} (<-respʳ-≃ {0ℝ} {1ℝ} {x * y} (≃-sym xy≃1) 0<1)))

inv-#0 : ∀ x (x#0 : x # 0ℝ) → inv x x#0 # 0ℝ
inv-#0 x x#0 = *≃1⇒#0 {inv x x#0} {x} (inv-inverseˡ x x#0)

private
  1≮0 : ¬ (1ℝ < 0ℝ)
  1≮0 = <-asym {0ℝ} {1ℝ} 0<1

0<-inv : ∀ {x} (x#0 : x # 0ℝ) → 0ℝ < x → 0ℝ < inv x x#0
0<-inv {x} x#0 0<x = go (inv-#0 x x#0)
  where
  ix = inv x x#0
  go : ix # 0ℝ → 0ℝ < ix
  go (inj₁ ix<0) = ⊥-elim (1≮0
    (<-respˡ-≃ {x * ix} {1ℝ} {0ℝ} (inv-inverseʳ x x#0)
      (<-respʳ-≃ {x * ix} {x * 0ℝ} {0ℝ} (*-zeroʳ x) (*-monoˡ-<-pos x {ix} {0ℝ} 0<x ix<0))))
  go (inj₂ 0<ix) = 0<ix

inv<0 : ∀ {x} (x#0 : x # 0ℝ) → x < 0ℝ → inv x x#0 < 0ℝ
inv<0 {x} x#0 x<0 = go (inv-#0 x x#0)
  where
  ix = inv x x#0
  go : ix # 0ℝ → ix < 0ℝ
  go (inj₁ ix<0) = ix<0
  go (inj₂ 0<ix) = ⊥-elim (1≮0
    (<-respˡ-≃ {x * ix} {1ℝ} {0ℝ} (inv-inverseʳ x x#0)
      (<-respʳ-≃ {x * ix} {0ℝ * ix} {0ℝ} (*-zeroˡ ix) (*-monoʳ-<-pos ix {x} {0ℝ} 0<ix x<0))))

inv-1 : (1#0 : 1ℝ # 0ℝ) → inv 1ℝ 1#0 ≃ 1ℝ
inv-1 1#0 = ≃-sym {1ℝ} {inv 1ℝ 1#0} (inv-unique {1ℝ} {1ℝ} 1#0 (*-identityʳ 1ℝ))

inv-involutive : ∀ {x} (x#0 : x # 0ℝ) (ix#0 : inv x x#0 # 0ℝ) → inv (inv x x#0) ix#0 ≃ x
inv-involutive {x} x#0 ix#0 =
  ≃-sym {x} {inv (inv x x#0) ix#0} (inv-unique {inv x x#0} {x} ix#0 (inv-inverseˡ x x#0))

inv-* : ∀ {x y} (x#0 : x # 0ℝ) (y#0 : y # 0ℝ) (xy#0 : (x * y) # 0ℝ) →
        inv (x * y) xy#0 ≃ inv x x#0 * inv y y#0
inv-* {x} {y} x#0 y#0 xy#0 =
  let ix = inv x x#0
      iy = inv y y#0
  in ≃-sym {ix * iy} {inv (x * y) xy#0} (inv-unique {x * y} {ix * iy} xy#0 (begin
    (x * y) * (ix * iy)   ≈⟨ *-interchange x y ix iy ⟩
    (x * ix) * (y * iy)   ≈⟨ *-cong {x * ix} {1ℝ} {y * iy} {1ℝ} (inv-inverseʳ x x#0) (inv-inverseʳ y y#0) ⟩
    1ℝ * 1ℝ               ≈⟨ *-identityʳ 1ℝ ⟩
    1ℝ                    ∎))
  where open SetoidReasoning ≃-setoid

inv-neg : ∀ {x} (x#0 : x # 0ℝ) (nx#0 : (- x) # 0ℝ) → inv (- x) nx#0 ≃ - inv x x#0
inv-neg {x} x#0 nx#0 =
  let ix = inv x x#0
  in ≃-sym { - ix} {inv (- x) nx#0} (inv-unique { - x} { - ix} nx#0 (begin
    (- x) * (- ix)        ≈⟨ ≃-sym (-‿distribʳ-* (- x) ix) ⟩
    - ((- x) * ix)        ≈⟨ -‿cong {(- x) * ix} { - (x * ix)} (≃-sym (-‿distribˡ-* x ix)) ⟩
    - (- (x * ix))        ≈⟨ -‿involutive (x * ix) ⟩
    x * ix                ≈⟨ inv-inverseʳ x x#0 ⟩
    1ℝ                    ∎))
  where open SetoidReasoning ≃-setoid

-- Both factors of a product apart from zero are apart from zero.
#-*-cancel : ∀ {x y} → (x * y) # 0ℝ → x # 0ℝ × y # 0ℝ
#-*-cancel {x} {y} (inj₂ 0<xy) =
  let p = 0<⇒positive {x * y} 0<xy
  in awayFromZero⇒#0 {x} (positive-*⇒awayFromZeroˡ x y p) , awayFromZero⇒#0 {y} (positive-*⇒awayFromZeroʳ x y p)
#-*-cancel {x} {y} (inj₁ xy<0) =
  let p = 0<⇒positive {(- x) * y}
            (<-respʳ-≃ {0ℝ} { - (x * y)} {(- x) * y} (-‿distribˡ-* x y) (neg-<0 {x * y} xy<0))
  in awayFromZero⇒#0 {x} (awayFromZero-neg {x} (positive-*⇒awayFromZeroˡ (- x) y p))
   , awayFromZero⇒#0 {y} (positive-*⇒awayFromZeroʳ (- x) y p)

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
