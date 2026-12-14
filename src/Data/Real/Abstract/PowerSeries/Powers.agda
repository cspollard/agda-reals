{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Estimates on powers for termwise differentiation (PLAN.md M18b), over an
-- ordered Heyting field with a pseudo-ordered lattice.
--
--   abs-pow-≤      ∣ x ∣ ≤ K  →  ∣ x ^ n ∣ ≤ K ^ n
--   bernoulli      K ^ suc n + (n + 1) K ^ n ≤ (1 + K) ^ suc n       (0 ≤ K)
--   F x y n        y^(n+2) - x^(n+2) - (n + 2) x^(n+1) (y - x)   (the second-order remainder)
--   F-step         F x y (suc n) ≈ y * F x y n + (n + 2) x^(n+1) (y - x)²
--   F-bound        ∣ x ∣, ∣ y ∣ ≤ K,  ∣ (y - x)² ∣ ≤ q   →
--                  ∣ F x y n ∣ ≤ (n + 1)(n + 2) K ^ n q
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.PowerSeries.Powers
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Root.Power F L using (^-nonneg)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

abs-nonneg-≈ : ∀ {c} → 0# ≤ c → ∣ c ∣ ≈ c
abs-nonneg-≈ {c} 0≤c = ≤-antisym (∣∣≤-nonneg 0≤c) (x≤∣x∣ c)

abs-pow-≤ : ∀ {x K} → ∣ x ∣ ≤ K → ∀ n → ∣ x ^ n ∣ ≤ (K ^ n)
abs-pow-≤ {x} {K} h zero    = ∣∣≤-nonneg (<⇒≤ 0<1)
abs-pow-≤ {x} {K} h (suc n) = ≤-trans {∣ x ^ suc n ∣} {∣ x ∣ * ∣ x ^ n ∣} {K * (K ^ n)}
  (≤-respˡ-≈ (sym (∣x*y∣≈∣x∣*∣y∣ x (x ^ n))) ≤-refl)
  (≤-trans {∣ x ∣ * ∣ x ^ n ∣} {K * ∣ x ^ n ∣} {K * (K ^ n)}
     (*-mono-≤-nonneg {∣ x ∣} {K} {∣ x ^ n ∣} (0≤∣x∣ (x ^ n)) h)
     (≤-respˡ-≈ (*-comm _ _) (≤-respʳ-≈ (*-comm _ _)
        (*-mono-≤-nonneg {∣ x ^ n ∣} {K ^ n} {K} (≤-trans {0#} {∣ x ∣} {K} (0≤∣x∣ x) h) (abs-pow-≤ h n)))))

bernoulli : ∀ {K} → 0# ≤ K → ∀ n →
  ((K ^ suc n) + (fromℕ (suc n) * (K ^ n))) ≤ ((1# + K) ^ suc n)
bernoulli {K} 0≤K zero =
  ≤-respˡ-≈ (sym (solve 1 (λ k → k :* con (+ 1) :+ (con (+ 1) :+ con (+ 0)) :* con (+ 1) := (con (+ 1) :+ k) :* con (+ 1)) refl K)) ≤-refl
bernoulli {K} 0≤K (suc n) = begin
  (K ^ suc (suc n)) + (fromℕ (suc (suc n)) * (K ^ suc n))
    ≤⟨ ≤-respˡ-≈ (+-identityʳ _) (+-mono-≤-≤ (≤-refl {(K ^ suc (suc n)) + (fromℕ (suc (suc n)) * (K ^ suc n))}) 0≤z) ⟩
  ((K ^ suc (suc n)) + (fromℕ (suc (suc n)) * (K ^ suc n))) + z
    ≈⟨ solve 3 (λ k q m → (k :* (k :* q) :+ (con (+ 1) :+ (con (+ 1) :+ m)) :* (k :* q)) :+ (con (+ 1) :+ m) :* q
                          := (k :* q :+ (con (+ 1) :+ m) :* q) :* (con (+ 1) :+ k)) refl K (K ^ n) (fromℕ n) ⟩
  ((K ^ suc n) + z) * (1# + K)
    ≤⟨ *-mono-≤-nonneg {(K ^ suc n) + z} {(1# + K) ^ suc n} {1# + K} 0≤1+K (bernoulli 0≤K n) ⟩
  ((1# + K) ^ suc n) * (1# + K)
    ≈⟨ *-comm _ _ ⟩
  (1# + K) ^ suc (suc n)
    ∎
  where
  z : A
  z = fromℕ (suc n) * (K ^ n)
  0≤z : 0# ≤ z
  0≤z = 0≤*0≤ (0≤fromℕ (suc n)) (^-nonneg n 0≤K)
  0≤1+K : 0# ≤ (1# + K)
  0≤1+K = 0≤+0≤ (<⇒≤ 0<1) 0≤K

-- the second-order remainder of  y ^ (n + 2)  about x
Rem : A → A → ℕ → A
Rem x y n = ((y ^ suc (suc n)) - (x ^ suc (suc n))) - ((fromℕ (suc (suc n)) * (x ^ suc n)) * (y - x))

Rem-zero : ∀ x y → Rem x y 0 ≈ ((y - x) * (y - x))
Rem-zero x y = solve 2 (λ x y → (y :* (y :* con (+ 1)) :- x :* (x :* con (+ 1))) :- ((con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* (x :* con (+ 1))) :* (y :- x)
                                := (y :- x) :* (y :- x)) refl x y

Rem-step : ∀ x y n → Rem x y (suc n) ≈ ((y * Rem x y n) + ((fromℕ (suc (suc n)) * (x ^ suc n)) * ((y - x) * (y - x))))
Rem-step x y n = solve 5 (λ x y X Y m →
    (y :* (y :* (y :* Y)) :- x :* (x :* (x :* X))) :- ((con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ m))) :* (x :* (x :* X))) :* (y :- x)
    := y :* ((y :* (y :* Y) :- x :* (x :* X)) :- ((con (+ 1) :+ (con (+ 1) :+ m)) :* (x :* X)) :* (y :- x))
       :+ ((con (+ 1) :+ (con (+ 1) :+ m)) :* (x :* X)) :* ((y :- x) :* (y :- x))) refl x y (x ^ n) (y ^ n) (fromℕ n)

-- ∣ Rem x y n ∣ ≤ (n + 1)(n + 2) K ^ n q  when  ∣ x ∣, ∣ y ∣ ≤ K  and  ∣ (y - x)² ∣ ≤ q
Rem-bound : ∀ {x y K q} → ∣ x ∣ ≤ K → ∣ y ∣ ≤ K → 0# ≤ q → ∣ (y - x) * (y - x) ∣ ≤ q → ∀ n →
  ∣ Rem x y n ∣ ≤ (((fromℕ (suc n) * fromℕ (suc (suc n))) * (K ^ n)) * q)
Rem-bound {x} {y} {K} {q} hx hy 0≤q hq zero =
  ≤-trans {∣ Rem x y 0 ∣} {q} {_}
    (∣∣≤-resp-≈ (sym (Rem-zero x y)) hq)
    (≤-respʳ-≈ (solve 1 (λ q → q :+ q := (((con (+ 1) :+ con (+ 0)) :* (con (+ 1) :+ (con (+ 1) :+ con (+ 0)))) :* con (+ 1)) :* q) refl q)
       (≤-respˡ-≈ (+-identityʳ q) (+-mono-≤-≤ (≤-refl {q}) 0≤q)))
Rem-bound {x} {y} {K} {q} hx hy 0≤q hq (suc n) = begin
  ∣ Rem x y (suc n) ∣
    ≈⟨ ∣∣-cong (Rem-step x y n) ⟩
  ∣ (y * Rem x y n) + T ∣
    ≤⟨ ∣x+y∣≤∣x∣+∣y∣ (y * Rem x y n) T ⟩
  ∣ y * Rem x y n ∣ + ∣ T ∣
    ≤⟨ +-mono-≤-≤ (∣*∣≤ {y} {Rem x y n} {K} hy (Rem-bound hx hy 0≤q hq n)) tb ⟩
  (K * (((fromℕ (suc n) * fromℕ (suc (suc n))) * (K ^ n)) * q)) + ((fromℕ (suc (suc n)) * (K ^ suc n)) * q)
    ≤⟨ ≤-respˡ-≈ (+-identityʳ _) (+-mono-≤-≤ (≤-refl {_}) 0≤z) ⟩
  ((K * (((fromℕ (suc n) * fromℕ (suc (suc n))) * (K ^ n)) * q)) + ((fromℕ (suc (suc n)) * (K ^ suc n)) * q))
    + ((fromℕ (suc (suc n)) * (K ^ suc n)) * q)
    ≈⟨ solve 4 (λ k Kn m qq →
         (k :* (((((con (+ 1) :+ m) :* (con (+ 1) :+ (con (+ 1) :+ m))) :* Kn) :* qq)) :+ (((con (+ 1) :+ (con (+ 1) :+ m)) :* (k :* Kn)) :* qq))
          :+ (((con (+ 1) :+ (con (+ 1) :+ m)) :* (k :* Kn)) :* qq)
         := ((((con (+ 1) :+ (con (+ 1) :+ m)) :* (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ m)))) :* (k :* Kn)) :* qq)) refl K (K ^ n) (fromℕ n) q ⟩
  (((fromℕ (suc (suc n)) * fromℕ (suc (suc (suc n)))) * (K ^ suc n)) * q)
    ∎
  where
  T : A
  T = (fromℕ (suc (suc n)) * (x ^ suc n)) * ((y - x) * (y - x))
  0≤K : 0# ≤ K
  0≤K = ≤-trans {0#} {∣ x ∣} {K} (0≤∣x∣ x) hx
  tb : ∣ T ∣ ≤ ((fromℕ (suc (suc n)) * (K ^ suc n)) * q)
  tb = ∣*∣≤ {fromℕ (suc (suc n)) * (x ^ suc n)} {(y - x) * (y - x)}
         (∣*∣≤ {fromℕ (suc (suc n))} {x ^ suc n} (∣∣≤-nonneg (0≤fromℕ (suc (suc n)))) (abs-pow-≤ hx (suc n))) hq
  0≤z : 0# ≤ ((fromℕ (suc (suc n)) * (K ^ suc n)) * q)
  0≤z = 0≤*0≤ (0≤*0≤ (0≤fromℕ (suc (suc n))) (^-nonneg (suc n) 0≤K)) 0≤q
