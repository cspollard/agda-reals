{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Real powers  x ^ʳ y = exp (y * log x), for 0 < x, over any IsLog
-- (PLAN.md M15c; no completeness or Archimedean property needed).
--
-- The operation takes the positivity of the base as an explicit proof,
-- like log,
--
--   x ^ʳ⟨ p ⟩ y  =  exp (y * log x p)         (p : 0# < x)
--
-- and, as log is, it is proof-irrelevant up to ≈ (pow-irrel) and
-- congruent in both arguments (pow-cong).  Laws:
--
--   x ^ʳ 0 ≈ 1,   x ^ʳ 1 ≈ x,   x ^ʳ (y + z) ≈ x ^ʳ y * x ^ʳ z,
--   (x * y) ^ʳ z ≈ x ^ʳ z * y ^ʳ z,   (x ^ʳ y) ^ʳ z ≈ x ^ʳ (y * z),
--   x ^ʳ fromℕ n ≈ x ^ n  (stdlib's repeated multiplication),
--   0 < x ^ʳ y,
--   monotone in y for 1 < x (resp. 1 ≤ x), in x for 0 < y (resp. 0 ≤ y).
--
-- Square roots are in Data.Real.Abstract.Exp.Power.Sqrt.
-- Every operation is written with its arguments parenthesised, as the
-- field's operations of a module parameter have no fixity.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Structures using (IsLog)

module Data.Real.Abstract.Exp.Power
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {exp : Op₁ A} {log : (x : A) → 0# < x → A} (Lg : IsLog F exp log) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (proj₁; proj₂)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-suc)
open IsLog Lg

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

-- stdlib's repeated multiplication: x ^ zero = 1#, x ^ suc n = x * x ^ n
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring CR) using (_^_)

open import Data.Real.Abstract.Exp.Properties isExp
  using (exp-pos; exp-injective; exp-mono-≤; exp-reflects-≤)
import Data.Real.Abstract.Exp.Properties isExp as P
open P.Log Lg using (log-1; log-*; log-mono-<)

------------------------------------------------------------------------
-- The operation

_^ʳ⟨_⟩_ : (x : A) → 0# < x → A → A
x ^ʳ⟨ p ⟩ y = exp (y * log x p)

pow-irrel : ∀ x (p q : 0# < x) y → (x ^ʳ⟨ p ⟩ y) ≈ (x ^ʳ⟨ q ⟩ y)
pow-irrel x p q y = exp-cong (*-cong refl (log-cong refl p q))

pow-cong : ∀ {x x′ y y′} (p : 0# < x) (q : 0# < x′) → x ≈ x′ → y ≈ y′ →
           (x ^ʳ⟨ p ⟩ y) ≈ (x′ ^ʳ⟨ q ⟩ y′)
pow-cong p q ex ey = exp-cong (*-cong ey (log-cong ex p q))

pow-pos : ∀ x (p : 0# < x) y → 0# < (x ^ʳ⟨ p ⟩ y)
pow-pos x p y = exp-pos (y * log x p)

------------------------------------------------------------------------
-- Laws

pow-0 : ∀ x (p : 0# < x) → (x ^ʳ⟨ p ⟩ 0#) ≈ 1#
pow-0 x p = trans (exp-cong (zeroˡ (log x p))) exp-0

pow-1 : ∀ x (p : 0# < x) → (x ^ʳ⟨ p ⟩ 1#) ≈ x
pow-1 x p = trans (exp-cong (*-identityˡ (log x p))) (exp-log p)

pow-+ : ∀ x (p : 0# < x) y z →
        (x ^ʳ⟨ p ⟩ (y + z)) ≈ ((x ^ʳ⟨ p ⟩ y) * (x ^ʳ⟨ p ⟩ z))
pow-+ x p y z = trans (exp-cong (proj₂ distrib (log x p) y z)) (exp-+ (y * log x p) (z * log x p))

-- r is the positivity of x * y
pow-* : ∀ x y (p : 0# < x) (q : 0# < y) (r : 0# < (x * y)) z →
        ((x * y) ^ʳ⟨ r ⟩ z) ≈ ((x ^ʳ⟨ p ⟩ z) * (y ^ʳ⟨ q ⟩ z))
pow-* x y p q r z =
  trans (exp-cong (trans (*-cong refl (log-* p q r)) (proj₁ distrib z (log x p) (log y q))))
        (exp-+ (z * log x p) (z * log y q))

pow-pow : ∀ x (p : 0# < x) y z →
          ((x ^ʳ⟨ p ⟩ y) ^ʳ⟨ pow-pos x p y ⟩ z) ≈ (x ^ʳ⟨ p ⟩ (y * z))
pow-pow x p y z =
  exp-cong (trans (*-cong refl (log-exp (y * log x p) (exp-pos (y * log x p))))
                  (trans (sym (*-assoc z y (log x p))) (*-cong (*-comm z y) refl)))

pow-fromℕ : ∀ x (p : 0# < x) n → (x ^ʳ⟨ p ⟩ fromℕ n) ≈ (x ^ n)
pow-fromℕ x p zero    = pow-0 x p
pow-fromℕ x p (suc n) = trans (pow-+ x p 1# (fromℕ n)) (*-cong (pow-1 x p) (pow-fromℕ x p n))

------------------------------------------------------------------------
-- Monotonicity

log-mono-≤ : ∀ {x y} (p : 0# < x) (q : 0# < y) → x ≤ y → log x p ≤ log y q
log-mono-≤ p q x≤y = exp-reflects-≤ (≤-respˡ-≈ (sym (exp-log p)) (≤-respʳ-≈ (sym (exp-log q)) x≤y))

0<log : ∀ {x} (p : 0# < x) → 1# < x → 0# < log x p
0<log p 1<x = <-respˡ-≈ (log-1 0<1) (log-mono-< 0<1 p 1<x)

0≤log : ∀ {x} (p : 0# < x) → 1# ≤ x → 0# ≤ log x p
0≤log p 1≤x = exp-reflects-≤ (≤-respˡ-≈ (sym exp-0) (≤-respʳ-≈ (sym (exp-log p)) 1≤x))

pow-mono-<ʸ : ∀ x (p : 0# < x) → 1# < x → ∀ {y z} → y < z →
              (x ^ʳ⟨ p ⟩ y) < (x ^ʳ⟨ p ⟩ z)
pow-mono-<ʸ x p 1<x y<z = exp-mono-< (*-mono-<-pos (0<log p 1<x) y<z)

pow-mono-≤ʸ : ∀ x (p : 0# < x) → 1# ≤ x → ∀ {y z} → y ≤ z →
              (x ^ʳ⟨ p ⟩ y) ≤ (x ^ʳ⟨ p ⟩ z)
pow-mono-≤ʸ x p 1≤x y≤z = exp-mono-≤ (*-mono-≤-nonneg (0≤log p 1≤x) y≤z)

pow-mono-<ˣ : ∀ {x x′} (p : 0# < x) (q : 0# < x′) {y} → 0# < y → x < x′ →
              (x ^ʳ⟨ p ⟩ y) < (x′ ^ʳ⟨ q ⟩ y)
pow-mono-<ˣ {x} {x′} p q {y} 0<y x<x′ =
  exp-mono-< (<-respˡ-≈ (*-comm (log x p) y) (<-respʳ-≈ (*-comm (log x′ q) y)
                (*-mono-<-pos 0<y (log-mono-< p q x<x′))))

pow-mono-≤ˣ : ∀ {x x′} (p : 0# < x) (q : 0# < x′) {y} → 0# ≤ y → x ≤ x′ →
              (x ^ʳ⟨ p ⟩ y) ≤ (x′ ^ʳ⟨ q ⟩ y)
pow-mono-≤ˣ {x} {x′} p q {y} 0≤y x≤x′ =
  exp-mono-≤ (≤-respˡ-≈ (*-comm (log x p) y) (≤-respʳ-≈ (*-comm (log x′ q) y)
                (*-mono-≤-nonneg 0≤y (log-mono-≤ p q x≤x′))))
