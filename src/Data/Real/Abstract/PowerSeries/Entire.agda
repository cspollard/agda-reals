{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Entire power series  Σ c n * x ^ n  over the abstract field (PLAN.md
-- M18b), with termwise derivative and antiderivative coefficients.
--
--   IsEntire c      for every K : ℕ,  Σ ∣ c n ∣ * K ^ n  is absolutely summable
--   eval E x        the sum at x          (summable at every x by comparison)
--   deriv c         (deriv c) n = (n + 1) * c (n + 1)
--   integ c         (integ c) 0 = 0,  (integ c) (n + 1) = c n * 1/[1+ n ]
--
-- Here: deriv and integ preserve IsEntire, deriv (integ c) ≈ c, eval is
-- congruent in the coefficients.  That eval (deriv c) is the derivative of
-- eval c is in PowerSeries.Derivative.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.PowerSeries.Entire
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete; 1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ; 0≤1/[1+]; 1/[1+]≤1)
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Root.Power F L using (^-nonneg)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Series.Ratio F L using (comparison)
open import Data.Real.Abstract.PowerSeries.Sum F L
open import Data.Real.Abstract.PowerSeries.Shift F L
open import Data.Real.Abstract.PowerSeries.Powers F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

-- the terms at x
term : (ℕ → A) → A → ℕ → A
term c x n = c n * (x ^ n)

record IsEntire (c : ℕ → A) : Set (a ⊔ˡ ℓ₃) where
  field
    summable : ∀ K → IsAbsSummable (λ n → ∣ c n ∣ * (fromℕ K ^ n))

deriv : (ℕ → A) → ℕ → A
deriv c n = fromℕ (suc n) * c (suc n)

integ : (ℕ → A) → ℕ → A
integ c zero    = 0#
integ c (suc n) = c n * 1/[1+ n ]

-- c * x ≤ c * y for c ≥ 0
*-monoˡ-≤ : ∀ {c x y} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
*-monoˡ-≤ {c} {x} {y} 0≤c x≤y = ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg {x} {y} {c} 0≤c x≤y))

module Entire (arch : IsArchimedean) (C : IsCauchyComplete) where
  open Sums arch C

  -- summability at a point, by comparison with K ≥ ∣ x ∣
  term-summable : ∀ {c} → IsEntire c → ∀ x → IsAbsSummable (term c x)
  term-summable {c} E x = comparison (IsEntire.summable E K) cmp
    where
    K : ℕ
    K = proj₁ (bound-ℕ arch ∣ x ∣)
    hx : ∣ x ∣ ≤ fromℕ K
    hx = proj₂ (bound-ℕ arch ∣ x ∣)
    cmp : ∀ i → _ → ∣ term c x i ∣ ≤ ∣ ∣ c i ∣ * (fromℕ K ^ i) ∣
    cmp i _ = ≤-trans {∣ term c x i ∣} {∣ c i ∣ * (fromℕ K ^ i)} {_}
      (≤-trans {∣ term c x i ∣} {∣ c i ∣ * ∣ x ^ i ∣} {_}
         (≤-respˡ-≈ (sym (∣x*y∣≈∣x∣*∣y∣ (c i) (x ^ i))) ≤-refl)
         (*-monoˡ-≤ {∣ c i ∣} (0≤∣x∣ (c i)) (abs-pow-≤ hx i)))
      (x≤∣x∣ _)

  eval : ∀ {c} → IsEntire c → A → A
  eval E x = Σ∞ (term-summable E x)

  -- congruence in the coefficients
  eval-cong : ∀ {c d} (E : IsEntire c) (E′ : IsEntire d) → (∀ n → c n ≈ d n) → ∀ x → eval E x ≈ eval E′ x
  eval-cong E E′ h x = Σ∞-cong (term-summable E x) (term-summable E′ x) (λ i → *-cong (h i) refl)

  -- congruence in the argument
  ^-cong : ∀ {x y} → x ≈ y → ∀ n → (x ^ n) ≈ (y ^ n)
  ^-cong h zero    = refl
  ^-cong h (suc n) = *-cong h (^-cong h n)

  eval-cong-arg : ∀ {c} (E : IsEntire c) {x y} → x ≈ y → eval E x ≈ eval E y
  eval-cong-arg {c} E {x} {y} h = Σ∞-cong (term-summable E x) (term-summable E y) (λ i → *-cong refl (^-cong h i))

  deriv-entire : ∀ {c} → IsEntire c → IsEntire (deriv c)
  deriv-entire {c} E = record { summable = λ K → comparison (summable-drop (IsEntire.summable E (suc K))) (cmp K) }
    where
    cmp : ∀ K i → _ → ∣ ∣ deriv c i ∣ * (fromℕ K ^ i) ∣ ≤ ∣ ∣ c (suc i) ∣ * (fromℕ (suc K) ^ suc i) ∣
    cmp K i _ = begin
      ∣ ∣ deriv c i ∣ * (fromℕ K ^ i) ∣
        ≤⟨ ∣∣≤-nonneg (0≤*0≤ (0≤∣x∣ _) (^-nonneg i 0≤K)) ⟩
      ∣ deriv c i ∣ * (fromℕ K ^ i)
        ≈⟨ *-cong (trans (∣x*y∣≈∣x∣*∣y∣ (fromℕ (suc i)) (c (suc i))) (*-cong (abs-nonneg-≈ (0≤fromℕ (suc i))) refl)) refl ⟩
      (fromℕ (suc i) * ∣ c (suc i) ∣) * (fromℕ K ^ i)
        ≈⟨ solve 3 (λ n d p → (n :* d) :* p := d :* (n :* p)) refl (fromℕ (suc i)) ∣ c (suc i) ∣ (fromℕ K ^ i) ⟩
      ∣ c (suc i) ∣ * (fromℕ (suc i) * (fromℕ K ^ i))
        ≤⟨ *-monoˡ-≤ {∣ c (suc i) ∣} (0≤∣x∣ _) (≤-trans {fromℕ (suc i) * (fromℕ K ^ i)} {(fromℕ K ^ suc i) + (fromℕ (suc i) * (fromℕ K ^ i))} {_}
             (≤-respˡ-≈ (+-identityˡ _) (+-mono-≤-≤ (^-nonneg (suc i) 0≤K) (≤-refl {fromℕ (suc i) * (fromℕ K ^ i)})))
             (bernoulli 0≤K i)) ⟩
      ∣ c (suc i) ∣ * (fromℕ (suc K) ^ suc i)
        ≤⟨ x≤∣x∣ _ ⟩
      ∣ ∣ c (suc i) ∣ * (fromℕ (suc K) ^ suc i) ∣
        ∎
      where 0≤K = 0≤fromℕ K

  integ-entire : ∀ {c} → IsEntire c → IsEntire (integ c)
  integ-entire {c} E = record { summable = λ K →
    comparison (summable-cons 0# (summable-scale (fromℕ K) (IsEntire.summable E K))) (cmp K) }
    where
    cmp : ∀ K i → _ → ∣ ∣ integ c i ∣ * (fromℕ K ^ i) ∣ ≤ ∣ cons 0# (λ n → fromℕ K * (∣ c n ∣ * (fromℕ K ^ n))) i ∣
    cmp K zero ()
    cmp K (suc n) _ = begin
      ∣ ∣ c n * 1/[1+ n ] ∣ * (fromℕ K ^ suc n) ∣
        ≤⟨ ∣∣≤-nonneg (0≤*0≤ (0≤∣x∣ _) (^-nonneg (suc n) 0≤K)) ⟩
      ∣ c n * 1/[1+ n ] ∣ * (fromℕ K ^ suc n)
        ≤⟨ *-mono-≤-nonneg {∣ c n * 1/[1+ n ] ∣} {∣ c n ∣} {fromℕ K ^ suc n} (^-nonneg (suc n) 0≤K) small ⟩
      ∣ c n ∣ * (fromℕ K ^ suc n)
        ≈⟨ solve 3 (λ d k p → d :* (k :* p) := k :* (d :* p)) refl ∣ c n ∣ (fromℕ K) (fromℕ K ^ n) ⟩
      fromℕ K * (∣ c n ∣ * (fromℕ K ^ n))
        ≤⟨ x≤∣x∣ _ ⟩
      ∣ fromℕ K * (∣ c n ∣ * (fromℕ K ^ n)) ∣
        ∎
      where
      0≤K = 0≤fromℕ K
      small : ∣ c n * 1/[1+ n ] ∣ ≤ ∣ c n ∣
      small = begin
        ∣ c n * 1/[1+ n ] ∣
          ≈⟨ ∣x*y∣≈∣x∣*∣y∣ (c n) 1/[1+ n ] ⟩
        ∣ c n ∣ * ∣ 1/[1+ n ] ∣
          ≈⟨ *-cong refl (abs-nonneg-≈ (0≤1/[1+] n)) ⟩
        ∣ c n ∣ * 1/[1+ n ]
          ≤⟨ *-monoˡ-≤ {∣ c n ∣} (0≤∣x∣ _) (1/[1+]≤1 n) ⟩
        ∣ c n ∣ * 1#
          ≈⟨ *-identityʳ _ ⟩
        ∣ c n ∣
          ∎

  -- algebra of coefficients:  deriv (integ c) ≈ c  pointwise
  deriv-integ : ∀ c n → deriv (integ c) n ≈ c n
  deriv-integ c n = trans (solve 3 (λ m x e → m :* (x :* e) := x :* (m :* e)) refl (fromℕ (suc n)) (c n) 1/[1+ n ])
                          (trans (*-cong refl (1/[1+]-inverse n)) (*-identityʳ _))
