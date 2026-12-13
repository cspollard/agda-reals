{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The terms of the sine and cosine series (PLAN.md M17b), over an
-- Archimedean ordered Heyting field with a pseudo-ordered lattice.
--
--   trm x n = (ct x n , st x n)      the real and imaginary part of (i x)^n / n!
--   ct-weight, st-weight             (n + 1) * term (n + 1) = ∓ x * term n
--                                    (the recursion with the division cleared)
--   terms-∣∣≤                        both are bounded by expTerm ∣ x ∣
--   terms-cong, terms-neg            congruence; ct (- x) = ct x, st (- x) = - st x
--   ct-summable, st-summable         absolute summability, by comparison with expTerm
--   exp-tail                         for ∣ h ∣ ≤ 1#, n ≥ 2:  ∣ l - Σ[< n ] f ∣ ≤ 2 * expTerm ∣ h ∣ n
--   small-tail                       for ∣ h ∣ ≤ 1#:  ∣ l - Σ[< 2 ] f ∣ ≤ h * h
--                                    when ∣ f i ∣ ≤ expTerm ∣ h ∣ i and f sums to l
--                                    (ratio test from index 2 with ratio 1/2: the tail
--                                    bound at 2 is  2 * expTerm ∣ h ∣ 2 = h * h)
--   Σ²-ct, Σ²-st                    the first two partial sums are 1 and h
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Trig.Series.Terms
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]-anti; 1/[1+]-half)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Series.Base F L
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Series.Ratio F L
open import Data.Real.Abstract.Series.Standard F L
import Data.Nat.Properties as ℕP

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

-- the pair (cosine term, sine term): the real and imaginary part of (i x) ^ n / n!,
--   trm x 0 = (1 , 0),  trm x (suc n) = (- s * x / (n + 1) , c * x / (n + 1))
trm : A → ℕ → A × A
trm x zero    = 1# , 0#
trm x (suc n) = (((- proj₂ (trm x n)) * x) * 1/[1+ n ]) , ((proj₁ (trm x n) * x) * 1/[1+ n ])

ct st : A → ℕ → A
ct x n = proj₁ (trm x n)
st x n = proj₂ (trm x n)

-- the term recursions, with the division removed
ct-weight : ∀ x n → (fromℕ (suc n) * ct x (suc n)) ≈ ((- x) * st x n)
ct-weight x n =
  trans (solve 4 (λ g q s x → g :* ((:- s :* x) :* q) := (:- x :* s) :* (g :* q)) refl (fromℕ (suc n)) 1/[1+ n ] (st x n) x)
        (trans (*-cong refl (1/[1+]-inverse n)) (*-identityʳ _))

st-weight : ∀ x n → (fromℕ (suc n) * st x (suc n)) ≈ (x * ct x n)
st-weight x n =
  trans (solve 4 (λ g q c x → g :* ((c :* x) :* q) := (x :* c) :* (g :* q)) refl (fromℕ (suc n)) 1/[1+ n ] (ct x n) x)
        (trans (*-cong refl (1/[1+]-inverse n)) (*-identityʳ _))

-- both are bounded by the exponential term of ∣ x ∣
terms-∣∣≤ : ∀ x n → (∣ ct x n ∣ ≤ expTerm (∣ x ∣) n) × (∣ st x n ∣ ≤ expTerm (∣ x ∣) n)
terms-∣∣≤ x zero    = ∣∣≤-nonneg (<⇒≤ 0<1) , ∣∣≤-intro (<⇒≤ 0<1) (≤-respˡ-≈ (sym -0≈0) (<⇒≤ 0<1))
terms-∣∣≤ x (suc n) with terms-∣∣≤ x n
... | hc , hs =
  ∣*∣≤ {(- st x n) * x} {1/[1+ n ]} {expTerm (∣ x ∣) n * ∣ x ∣} {1/[1+ n ]}
    (∣*∣≤ {(- st x n)} {x} {expTerm (∣ x ∣) n} {∣ x ∣} (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ (st x n))) hs) ≤-refl)
    (∣∣≤-nonneg (0≤1/[1+] n)) ,
  ∣*∣≤ {ct x n * x} {1/[1+ n ]} {expTerm (∣ x ∣) n * ∣ x ∣} {1/[1+ n ]}
    (∣*∣≤ {ct x n} {x} {expTerm (∣ x ∣) n} {∣ x ∣} hc ≤-refl)
    (∣∣≤-nonneg (0≤1/[1+] n))

terms-cong : ∀ {x y} → x ≈ y → ∀ n → (ct x n ≈ ct y n) × (st x n ≈ st y n)
terms-cong h zero    = refl , refl
terms-cong h (suc n) with terms-cong h n
... | hc , hs = *-cong (*-cong (-‿cong hs) h) refl , *-cong (*-cong hc h) refl

terms-neg : ∀ x n → (ct (- x) n ≈ ct x n) × (st (- x) n ≈ (- st x n))
terms-neg x zero    = refl , sym -0≈0
terms-neg x (suc n) with terms-neg x n
... | hc , hs =
  trans (*-cong (*-cong (-‿cong hs) refl) refl)
        (*-cong (solve 2 (λ s x → :- (:- s) :* :- x := :- s :* x) refl (st x n) x) refl) ,
  trans (*-cong (*-cong hc refl) refl)
        (solve 3 (λ c x q → (c :* :- x) :* q := :- ((c :* x) :* q)) refl (ct x n) x 1/[1+ n ])

ct-summable : IsArchimedean → ∀ x → IsAbsSummable (ct x)
ct-summable arch x = comparison (expTerm-summable arch ∣ x ∣)
  (λ i _ → ≤-trans {∣ ct x i ∣} {expTerm (∣ x ∣) i} {∣ expTerm (∣ x ∣) i ∣} (proj₁ (terms-∣∣≤ x i)) (x≤∣x∣ _))
st-summable : IsArchimedean → ∀ x → IsAbsSummable (st x)
st-summable arch x = comparison (expTerm-summable arch ∣ x ∣)
  (λ i _ → ≤-trans {∣ st x i ∣} {expTerm (∣ x ∣) i} {∣ expTerm (∣ x ∣) i ∣} (proj₂ (terms-∣∣≤ x i)) (x≤∣x∣ _))

private
  e0≈1 : 1/[1+ 0 ] ≈ 1#
  e0≈1 = trans (sym (*-identityˡ 1/[1+ 0 ])) (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

-- the tail estimate for a small argument, at any index n ≥ 2: with ∣ h ∣ ≤ 1# and
-- ∣ f i ∣ ≤ expTerm (∣ h ∣) i, the sum differs from its n-th partial sum by at most
-- 2 * expTerm ∣ h ∣ n  (the ratio test from index 2 with ratio 1/2)
exp-tail : IsArchimedean → ∀ h → ∣ h ∣ ≤ 1# → ∀ (f : ℕ → A) → (∀ i → ∣ f i ∣ ≤ expTerm (∣ h ∣) i) →
           ∀ {l} → Converges f l → ∀ {n} → 2 ℕ.≤ n → ∣ l - (Σ[< n ] f) ∣ ≤ (fromℕ 2 * ∣ expTerm (∣ h ∣) n ∣)
exp-tail arch h h≤1 f hf {l} cf {n} 2≤n =
  Converges-tail (comparison S (λ i _ → ≤-trans {∣ f i ∣} {expTerm (∣ h ∣) i} {∣ expTerm (∣ h ∣) i ∣} (hf i) (x≤∣x∣ _)))
                 arch cf {n} 2≤n
  where
  ½ : A
  ½ = 1/[1+ 1 ]

  gap : (½ + ½) ≤ 1#
  gap = ≤-respˡ-≈ (sym (trans (1/[1+]-half 0) e0≈1)) ≤-refl

  h1 : ∣ ∣ h ∣ ∣ ≤ 1#
  h1 = ∣∣≤-mono (∣∣≤-nonneg (0≤∣x∣ h)) h≤1

  hr : ∀ i → 2 ℕ.≤ i → ∣ expTerm (∣ h ∣) (suc i) ∣ ≤ (½ * ∣ expTerm (∣ h ∣) i ∣)
  hr i 2≤i = begin
    ∣ (expTerm (∣ h ∣) i * ∣ h ∣) * 1/[1+ i ] ∣
      ≤⟨ ∣*∣≤ {expTerm (∣ h ∣) i * ∣ h ∣} {1/[1+ i ]} {∣ expTerm (∣ h ∣) i ∣ * 1#} {1/[1+ i ]}
           (∣*∣≤ {expTerm (∣ h ∣) i} {∣ h ∣} {∣ expTerm (∣ h ∣) i ∣} {1#} ≤-refl h1)
           (∣∣≤-nonneg (0≤1/[1+] i)) ⟩
    (∣ expTerm (∣ h ∣) i ∣ * 1#) * 1/[1+ i ]
      ≈⟨ trans (*-cong (*-identityʳ ∣ expTerm (∣ h ∣) i ∣) refl) (*-comm ∣ expTerm (∣ h ∣) i ∣ 1/[1+ i ]) ⟩
    1/[1+ i ] * ∣ expTerm (∣ h ∣) i ∣
      ≤⟨ *-mono-≤-nonneg (0≤∣x∣ (expTerm (∣ h ∣) i)) (1/[1+]-anti (ℕP.≤-trans (ℕP.n≤1+n 1) 2≤i)) ⟩
    ½ * ∣ expTerm (∣ h ∣) i ∣
      ∎

  S : IsAbsSummable (expTerm (∣ h ∣))
  S = ratio-summable arch 2 1 ½ gap hr

-- the tail estimate for a small argument: with ∣ h ∣ ≤ 1# and ∣ f i ∣ ≤ expTerm (∣ h ∣) i,
-- the sum differs from its first two partial sums by at most h * h
small-tail : IsArchimedean → ∀ h → ∣ h ∣ ≤ 1# → ∀ (f : ℕ → A) → (∀ i → ∣ f i ∣ ≤ expTerm (∣ h ∣) i) →
             ∀ {l} → Converges f l → ∣ l - (Σ[< 2 ] f) ∣ ≤ (h * h)
small-tail arch h h≤1 f hf {l} cf = ≤-respʳ-≈ e (exp-tail arch h h≤1 f hf cf {2} ℕP.≤-refl)
  where
  ½ : A
  ½ = 1/[1+ 1 ]

  e1 : expTerm (∣ h ∣) 1 ≈ ∣ h ∣
  e1 = trans (*-cong (*-identityˡ ∣ h ∣) e0≈1) (*-identityʳ ∣ h ∣)

  e2 : expTerm (∣ h ∣) 2 ≈ ((∣ h ∣ * ∣ h ∣) * ½)
  e2 = *-cong (*-cong e1 refl) refl

  nn : 0# ≤ ((∣ h ∣ * ∣ h ∣) * ½)
  nn = 0≤*0≤ (0≤*0≤ (0≤∣x∣ h) (0≤∣x∣ h)) (0≤1/[1+] 1)

  abs-eq : ∣ expTerm (∣ h ∣) 2 ∣ ≈ ((∣ h ∣ * ∣ h ∣) * ½)
  abs-eq = trans (∣∣-cong e2) (≤-antisym (∣∣≤-nonneg nn) (x≤∣x∣ _))

  hh : (∣ h ∣ * ∣ h ∣) ≈ (h * h)
  hh = trans (sym (∣x*y∣≈∣x∣*∣y∣ h h)) (≤-antisym (∣∣≤-nonneg (square-nonneg h)) (x≤∣x∣ (h * h)))

  e : (fromℕ 2 * ∣ expTerm (∣ h ∣) 2 ∣) ≈ (h * h)
  e = trans (*-cong refl abs-eq)
        (trans (solve 3 (λ g u q → g :* (u :* q) := u :* (g :* q)) refl (fromℕ 2) (∣ h ∣ * ∣ h ∣) ½)
          (trans (*-cong refl (1/[1+]-inverse 1)) (trans (*-identityʳ _) hh)))

Σ²-ct : ∀ h → (Σ[< 2 ] ct h) ≈ 1#
Σ²-ct h = trans (+-cong (+-identityˡ 1#) z1) (+-identityʳ 1#)
  where
  z1 : ct h 1 ≈ 0#
  z1 = trans (*-cong (trans (*-cong -0≈0 refl) (zeroˡ h)) refl) (zeroˡ 1/[1+ 0 ])

Σ²-st : ∀ h → (Σ[< 2 ] st h) ≈ h
Σ²-st h = trans (+-cong (+-identityˡ 0#) (trans (*-cong (*-identityˡ h) e0≈1) (*-identityʳ h))) (+-identityˡ h)
