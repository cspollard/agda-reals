{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ∣ x ∣ ≤ e as the two inequalities x ≤ e and - x ≤ e, and a distance
-- bound ∣ x - y ∣ ≤ e as x - y ≤ e and y - x ≤ e. This is the form of
-- the bounds in the internal specification (Within, Categories.Object.Reals.Specification).
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Abs where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
open import Data.Real.Bishop.Properties.Ring using (neg-sub)
open import Data.Real.Bishop.Properties.Order
  using (≤-trans; ≤-respˡ-≃; 0<⇒positive; positive⇒0<; eventually-pos; awayFromZero⇒#0)
import Data.Real.Rational as Q

open +-*-Solver using (solve; _:=_; _:+_; :-_)

≤-∣∣ : ∀ x → x ≤ ∣ x ∣
≤-∣∣ x = mk≤ λ n → Q.≤⇒neg-1/[1+]≤ {x [ 1 ·⁺ n ]} {ℚ.∣ x [ 1 ·⁺ n ] ∣} (Q.p≤∣p∣ (x [ 1 ·⁺ n ])) n

neg≤-∣∣ : ∀ x → - x ≤ ∣ x ∣
neg≤-∣∣ x = mk≤ λ n →
  Q.≤⇒neg-1/[1+]≤ {ℚ.- x [ 1 ·⁺ n ]} {ℚ.∣ x [ 1 ·⁺ n ] ∣} (subst (ℚ.- x [ 1 ·⁺ n ] ℚ.≤_) (ℚ.∣-p∣≡∣p∣ (x [ 1 ·⁺ n ])) (Q.p≤∣p∣ (ℚ.- x [ 1 ·⁺ n ]))) n

∣∣≤ : ∀ {x e} → x ≤ e → - x ≤ e → ∣ x ∣ ≤ e
∣∣≤ {x} {e} (mk≤ h) (mk≤ h′) = mk≤ λ n → go n (ℚ.∣p∣≡p∨∣p∣≡-p (x [ 1 ·⁺ n ]))
  where
  P : ℕ → ℚ → Set
  P n a = ℚ.- 1/[1+ n ] ℚ.≤ e [ 1 ·⁺ n ] ℚ.- a
  go : ∀ n → _ → P n ℚ.∣ x [ 1 ·⁺ n ] ∣
  go n (inj₁ eq) = subst (P n) (sym eq) (h n)
  go n (inj₂ eq) = subst (P n) (sym eq) (h′ n)

within⇒dist : ∀ {x y e} → x - y ≤ e → y - x ≤ e → ∣ x - y ∣ ≤ e
within⇒dist {x} {y} {e} p q =
  ∣∣≤ {x - y} {e} p (≤-respˡ-≃ {y - x} { - (x - y)} {e} (≃-sym { - (x - y)} {y - x} (neg-sub x y)) q)

dist⇒within : ∀ {x y e} → ∣ x - y ∣ ≤ e → (x - y ≤ e) × (y - x ≤ e)
dist⇒within {x} {y} {e} h =
  ≤-trans {x - y} {∣ x - y ∣} {e} (≤-∣∣ (x - y)) h ,
  ≤-respˡ-≃ { - (x - y)} {y - x} {e} (neg-sub x y) (≤-trans { - (x - y)} {∣ x - y ∣} {e} (neg≤-∣∣ (x - y)) h)

------------------------------------------------------------------------
-- Laws of the absolute value

0≤∣∣ : ∀ x → 0ℝ ≤ ∣ x ∣
0≤∣∣ x = mk≤ λ n → Q.≤⇒neg-1/[1+]≤ {ℚ.0ℚ} {ℚ.∣ x [ 1 ·⁺ n ] ∣} (ℚ.0≤∣p∣ (x [ 1 ·⁺ n ])) n

∣-x∣≃∣x∣ : ∀ x → ∣ - x ∣ ≃ ∣ x ∣
∣-x∣≃∣x∣ x = pointwise-≃ {∣ - x ∣} {∣ x ∣} λ n → ℚ.∣-p∣≡∣p∣ (x [ n ])

-- Both sides are taken at the same index 2n.
∣x+y∣≤∣x∣+∣y∣ : ∀ x y → ∣ x + y ∣ ≤ ∣ x ∣ + ∣ y ∣
∣x+y∣≤∣x∣+∣y∣ x y = mk≤ λ n →
  let k = 1 ·⁺ (1 ·⁺ n) in
  Q.≤⇒neg-1/[1+]≤ {ℚ.∣ x [ k ] ℚ.+ y [ k ] ∣} {ℚ.∣ x [ k ] ∣ ℚ.+ ℚ.∣ y [ k ] ∣}
    (ℚ.∣p+q∣≤∣p∣+∣q∣ (x [ k ]) (y [ k ])) n

∣x∣≃x⊔-x : ∀ x → ∣ x ∣ ≃ x ⊔ - x
∣x∣≃x⊔-x x = pointwise-≃ {∣ x ∣} {x ⊔ - x} λ n → Q.∣p∣≡p⊔-p (x [ n ])

-- ∣ x ∣ has the same canonical bound as x, so the products ∣ x y ∣ and
-- ∣ x ∣ ∣ y ∣ are taken at the same indices.
private
  canonicalBound⁻-∣∣ : ∀ x → canonicalBound⁻ ∣ x ∣ ≡ canonicalBound⁻ x
  canonicalBound⁻-∣∣ x = cong ℕ.suc (Q.∣↥∣p∣∣≡∣↥p∣ (x [ 0 ]))

  *-index-∣∣ : ∀ x y n → *-index ∣ x ∣ ∣ y ∣ n ≡ *-index x y n
  *-index-∣∣ x y n = cong (λ k → k ·⁺ (1 ·⁺ n))
    (cong₂ ℕ._⊔_ (canonicalBound⁻-∣∣ x) (canonicalBound⁻-∣∣ y))

opaque
  unfolding *-seq

  ∣x*y∣≃∣x∣*∣y∣ : ∀ x y → ∣ x * y ∣ ≃ ∣ x ∣ * ∣ y ∣
  ∣x*y∣≃∣x∣*∣y∣ x y = pointwise-≃ {∣ x * y ∣} {∣ x ∣ * ∣ y ∣} λ n → trans
    (ℚ.∣p*q∣≡∣p∣*∣q∣ (x [ *-index x y n ]) (y [ *-index x y n ]))
    (cong (λ i → ℚ.∣ x [ i ] ∣ ℚ.* ℚ.∣ y [ i ] ∣) (sym (*-index-∣∣ x y n)))

0<∣∣⇒#0 : ∀ {x} → 0ℝ < ∣ x ∣ → x # 0ℝ
0<∣∣⇒#0 {x} h = go (0<⇒positive {∣ x ∣} h)
  where
  go : Positive ∣ x ∣ → x # 0ℝ
  go (positive n b) = awayFromZero⇒#0 {x} (awayFromZero-intro x n b)

#0⇒0<∣∣ : ∀ {x} → x # 0ℝ → 0ℝ < ∣ x ∣
#0⇒0<∣∣ {x} x#0 = positive⇒0< {∣ x ∣} (go (#0⇒awayFromZero {x} x#0))
  where
  go : AwayFromZero x → Positive ∣ x ∣
  go (awayFromZero N bnd) = eventually-pos ∣ x ∣ N N bnd

0<∣∣⇔#0 : ∀ {x} → 0ℝ < ∣ x ∣ ⇔ x # 0ℝ
0<∣∣⇔#0 {x} = mk⇔ (0<∣∣⇒#0 {x}) (#0⇒0<∣∣ {x})
