{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The two standard majorants (PLAN.md M17a), over an Archimedean ordered
-- Heyting field with a pseudo-ordered lattice:
--
--   geometric   C * r ^ i, for 0 ≤ r with a gap  r + 1/[1+ e ] ≤ 1#
--   expTerm x   x ^ n / n! by the term recursion
--                   expTerm x 0 = 1#,
--                   expTerm x (suc n) = expTerm x n * x * 1/[1+ n ]
--               (no division proofs; ratio ∣ x ∣ / (n + 1) ≤ 1/2 from
--               n ≥ 2 K - 1 when ∣ x ∣ ≤ K)
--
-- both IsAbsSummable (by the ratio test), and the comparison tests with
-- them: ∣ f i ∣ ≤ C * r ^ i, or ∣ f i ∣ ≤ expTerm (fromℕ K) i, gives
-- IsAbsSummable f.  expTerm-∣∣≤ says  ∣ x ∣ ≤ y  gives
-- ∣ expTerm x n ∣ ≤ expTerm y n.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Series.Standard
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Series.Ratio F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

geometric-summable : IsArchimedean → ∀ (C r : A) (e : ℕ) → 0# ≤ r → (r + 1/[1+ e ]) ≤ 1# →
                     IsAbsSummable (λ i → C * (r ^ i))
geometric-summable arch C r e 0≤r gap = ratio-summable arch 0 e r gap hr
  where
  hr : ∀ i → 0 ℕ.≤ i → ∣ C * (r ^ suc i) ∣ ≤ (r * ∣ C * (r ^ i) ∣)
  hr i _ = begin
    ∣ C * (r ^ suc i) ∣
      ≈⟨ ∣∣-cong (solve 3 (λ C r p → C :* (r :* p) := r :* (C :* p)) refl C r (r ^ i)) ⟩
    ∣ r * (C * (r ^ i)) ∣
      ≈˘⟨ nonneg-*∣∣ 0≤r (C * (r ^ i)) ⟩
    r * ∣ C * (r ^ i) ∣
      ∎

summable-by-geometric : IsArchimedean → ∀ {f} (C r : A) (e : ℕ) → 0# ≤ r → (r + 1/[1+ e ]) ≤ 1# →
                        (∀ i → ∣ f i ∣ ≤ (C * (r ^ i))) → IsAbsSummable f
summable-by-geometric arch C r e 0≤r gap h =
  comparison (geometric-summable arch C r e 0≤r gap) (λ i _ → ≤-trans {∣ _ ∣} {C * (r ^ i)} {∣ C * (r ^ i) ∣} (h i) (x≤∣x∣ (C * (r ^ i))))

expTerm : A → ℕ → A
expTerm x zero    = 1#
expTerm x (suc n) = (expTerm x n * x) * 1/[1+ n ]

expTerm-∣∣≤ : ∀ {x y} → ∣ x ∣ ≤ y → ∀ n → ∣ expTerm x n ∣ ≤ expTerm y n
expTerm-∣∣≤ hx zero    = ∣∣≤-nonneg (<⇒≤ 0<1)
expTerm-∣∣≤ {x} {y} hx (suc n) =
  ∣*∣≤ {expTerm x n * x} {1/[1+ n ]} {expTerm y n * y} {1/[1+ n ]}
    (∣*∣≤ {expTerm x n} {x} {expTerm y n} {y} (expTerm-∣∣≤ hx n) hx)
    (∣∣≤-nonneg (0≤1/[1+] n))

expTerm-summable : IsArchimedean → ∀ x → IsAbsSummable (expTerm x)
expTerm-summable arch x = ratio-summable arch (1 ⊗ k) 1 1/2 gap hr
  where
  b : Σ[ K ∈ ℕ ] (∣ x ∣ ≤ fromℕ K)
  b = bound-ℕ arch ∣ x ∣

  k : ℕ
  k = proj₁ b

  1/2 : A
  1/2 = 1/[1+ 1 ]

  x≤ : ∣ x ∣ ≤ fromℕ (suc k)
  x≤ = ≤-trans {∣ x ∣} {fromℕ k} {fromℕ (suc k)} (proj₂ b) (fromℕ≤suc k)

  e0≈1 : 1/[1+ 0 ] ≈ 1#
  e0≈1 = trans (sym (*-identityˡ 1/[1+ 0 ]))
           (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

  gap : (1/2 + 1/2) ≤ 1#
  gap = ≤-respˡ-≈ (sym (trans (1/[1+]-half 0) e0≈1)) ≤-refl

  hr : ∀ i → (1 ⊗ k) ℕ.≤ i → ∣ expTerm x (suc i) ∣ ≤ (1/2 * ∣ expTerm x i ∣)
  hr i M≤i = begin
    ∣ (expTerm x i * x) * 1/[1+ i ] ∣
      ≤⟨ ∣*∣≤ {expTerm x i * x} {1/[1+ i ]} {∣ expTerm x i ∣ * fromℕ (suc k)} {1/[1+ i ]}
           (∣*∣≤ {expTerm x i} {x} {∣ expTerm x i ∣} {fromℕ (suc k)} ≤-refl x≤)
           (∣∣≤-nonneg (0≤1/[1+] i)) ⟩
    (∣ expTerm x i ∣ * fromℕ (suc k)) * 1/[1+ i ]
      ≈⟨ trans (*-assoc ∣ expTerm x i ∣ (fromℕ (suc k)) 1/[1+ i ]) (*-comm ∣ expTerm x i ∣ _) ⟩
    (fromℕ (suc k) * 1/[1+ i ]) * ∣ expTerm x i ∣
      ≤⟨ *-mono-≤-nonneg (0≤∣x∣ (expTerm x i))
           (≤-trans {fromℕ (suc k) * 1/[1+ i ]} {fromℕ (suc k) * 1/[1+ 1 ⊗ k ]} {1/2}
              (*-mono-≤ˡ (0≤fromℕ (suc k)) (1/[1+]-anti M≤i))
              (≤-respʳ-≈ refl (≤-respˡ-≈ refl (≤-respʳ-≈ (1/[1+]-⊗ 1 k) ≤-refl)))) ⟩
    1/2 * ∣ expTerm x i ∣
      ∎

summable-by-exp : IsArchimedean → ∀ {f} (K : ℕ) → (∀ i → ∣ f i ∣ ≤ expTerm (fromℕ K) i) → IsAbsSummable f
summable-by-exp arch K h =
  comparison (expTerm-summable arch (fromℕ K))
    (λ i _ → ≤-trans {∣ _ ∣} {expTerm (fromℕ K) i} {∣ expTerm (fromℕ K) i ∣} (h i) (x≤∣x∣ (expTerm (fromℕ K) i)))
