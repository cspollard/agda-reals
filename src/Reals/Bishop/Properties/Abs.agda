{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- ∣ x ∣ ≤ e as the two inequalities x ≤ e and - x ≤ e, and a distance
-- bound ∣ x - y ∣ ≤ e as x - y ≤ e and y - x ≤ e. This is the form of
-- the bounds in the internal specification (Within, Reals.Specification).
------------------------------------------------------------------------

module Reals.Bishop.Properties.Abs where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)

open import Reals.Bishop.Base
open import Reals.Bishop.Properties.Equality
open import Reals.Bishop.Properties.Order using (≤-trans; ≤-reflexive)
import Reals.Rational as Q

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

neg-sub : ∀ x y → - (x - y) ≃ y - x
neg-sub x y = pointwise-≃ { - (x - y)} {y - x} λ n →
  solve 2 (λ p q → :- (p :+ :- q) := q :+ :- p) refl (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])

≤-respˡ-≃ : ∀ {x x′ y} → x ≃ x′ → x ≤ y → x′ ≤ y
≤-respˡ-≃ {x} {x′} {y} eq h = ≤-trans {x′} {x} {y} (≤-reflexive {x′} {x} (≃-sym {x} {x′} eq)) h

≤-respʳ-≃ : ∀ {x y y′} → y ≃ y′ → x ≤ y → x ≤ y′
≤-respʳ-≃ {x} {y} {y′} eq h = ≤-trans {x} {y} {y′} h (≤-reflexive {y} {y′} eq)

within⇒dist : ∀ {x y e} → x - y ≤ e → y - x ≤ e → ∣ x - y ∣ ≤ e
within⇒dist {x} {y} {e} p q =
  ∣∣≤ {x - y} {e} p (≤-respˡ-≃ {y - x} { - (x - y)} {e} (≃-sym { - (x - y)} {y - x} (neg-sub x y)) q)

dist⇒within : ∀ {x y e} → ∣ x - y ∣ ≤ e → (x - y ≤ e) × (y - x ≤ e)
dist⇒within {x} {y} {e} h =
  ≤-trans {x - y} {∣ x - y ∣} {e} (≤-∣∣ (x - y)) h ,
  ≤-respˡ-≃ { - (x - y)} {y - x} {e} (neg-sub x y) (≤-trans { - (x - y)} {∣ x - y ∣} {e} (neg≤-∣∣ (x - y)) h)
