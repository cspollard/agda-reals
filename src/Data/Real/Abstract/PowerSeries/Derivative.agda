{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Termwise differentiation of an entire power series (PLAN.md M18b):
--
--   entire-derivative E l u : IsDerivative l u (eval E) (eval (deriv-entire E))
--   integ-derivative E l u  : IsDerivative l u (eval (integ-entire E)) (eval E)
--
-- For ∣ x ∣, ∣ y ∣ ≤ K, the remainder  f y - f x - f′ x (y - x)  is the sum
-- of  c n (y ^ n - x ^ n - n x ^ (n - 1) (y - x)), and the terms with
-- n = 0, 1 vanish.  From n = m + 2 the term is bounded by
-- ∣ c (m + 2) ∣ (m + 1)(m + 2) K ^ m (y - x)² (Powers.Rem-bound), the
-- coefficients of the second derivative series (m + 1)(m + 2) c (m + 2)
-- against K ^ m.  So the remainder is at most (y - x)² B with
-- B the sum of that majorant (Remainder.remainder-bound), whence the
-- derivative modulus ω n = n ⊗ B.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.PowerSeries.Derivative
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
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete; 1/[1+_])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ; fromℕ≤suc; 1/[1+]-⊗; _⊗_; 0≤1/[1+])
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-resp-f′)
open import Data.Real.Abstract.PowerSeries.Sum F L
open import Data.Real.Abstract.PowerSeries.Shift F L
open import Data.Real.Abstract.PowerSeries.Powers F L
open import Data.Real.Abstract.PowerSeries.Entire F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

-- the coefficient of (y - x) in the expansion of  y ^ n  about x:  n x ^ (n - 1)
pd : ℕ → A → A
pd zero    x = 0#
pd (suc n) x = fromℕ (suc n) * (x ^ n)

module Derivatives (arch : IsArchimedean) (C : IsCauchyComplete) where
  open Sums arch C
  open Entire arch C

  -- ∣ l ∣ ≤ m when the series of ∣ f ∣ is dominated termwise by a series with sum m
  Converges-abs-≤ : ∀ {f g l m} → Converges f l → Converges g m → (∀ i → ∣ f i ∣ ≤ g i) → ∣ l ∣ ≤ m
  Converges-abs-≤ {f} {g} cf cg h = ∣∣≤-intro
    (limit-≤ arch cf cg (λ i → ≤-trans {f i} {∣ f i ∣} {g i} (x≤∣x∣ _) (h i)))
    (limit-≤ arch (Converges-neg cf) cg (λ i → ≤-trans { - f i} {∣ f i ∣} {g i} (-x≤∣x∣ _) (h i)))

  -- the shifted derivative series:  Σ c n * pd n x  converges to  eval (deriv c) x
  sx-conv : ∀ {c} (E : IsEntire c) x → Converges (λ n → c n * pd n x) (eval (deriv-entire E) x)
  sx-conv {c} E x = Converges-resp-≈ (λ _ → refl) e (Converges-pre 1 {λ n → c n * pd n x} shifted)
    where
    shifted : Converges (λ i → c (suc i) * pd (suc i) x) (eval (deriv-entire E) x)
    shifted = Converges-resp-≈
      (λ i → solve 3 (λ n d p → (n :* d) :* p := d :* (n :* p)) refl (fromℕ (suc i)) (c (suc i)) (x ^ i))
      refl (Σ∞-conv (term-summable (deriv-entire E) x))
    e : (eval (deriv-entire E) x + (Σ[< 1 ] (λ n → c n * pd n x))) ≈ eval (deriv-entire E) x
    e = solve 2 (λ l d → l :+ (con (+ 0) :+ d :* con (+ 0)) := l) refl (eval (deriv-entire E) x) (c 0)

  abs-dd : ∀ m (cc : A) → ∣ fromℕ (suc m) * (fromℕ (suc (suc m)) * cc) ∣ ≈ (fromℕ (suc m) * (fromℕ (suc (suc m)) * ∣ cc ∣))
  abs-dd m cc = trans (∣x*y∣≈∣x∣*∣y∣ _ _)
    (trans (*-cong (abs-nonneg-≈ (0≤fromℕ (suc m))) (∣x*y∣≈∣x∣*∣y∣ _ _))
           (*-cong refl (*-cong (abs-nonneg-≈ (0≤fromℕ (suc (suc m)))) refl)))

  zero-abs : ∀ {t} → t ≈ 0# → ∣ t ∣ ≤ 0#
  zero-abs h = ∣∣≤-resp-≈ (sym h) (∣∣≤-intro (≤-refl {0#}) (≤-respˡ-≈ (sym -0≈0) (≤-refl {0#})))

  -- the remainder is at most (y - x)² times the sum of the second-derivative majorant at K
  remainder-bound : ∀ {c} (E : IsEntire c) (K : ℕ) {x y} → ∣ x ∣ ≤ fromℕ K → ∣ y ∣ ≤ fromℕ K →
    ∣ (eval E y + (- eval E x)) + (- ((y - x) * eval (deriv-entire E) x)) ∣
      ≤ ((∣ y - x ∣ * ∣ y - x ∣) * Σ∞ (IsEntire.summable (deriv-entire (deriv-entire E)) K))
  remainder-bound {c} E K {x} {y} hx hy = Converges-abs-≤ conv conv-g bound
    where
    d : A
    d = y - x
    q : A
    q = ∣ d ∣ * ∣ d ∣
    S : IsAbsSummable (λ n → ∣ deriv (deriv c) n ∣ * (fromℕ K ^ n))
    S = IsEntire.summable (deriv-entire (deriv-entire E)) K

    τ : ℕ → A
    τ n = ((c n * (y ^ n)) + (- (c n * (x ^ n)))) + (- (d * (c n * pd n x)))

    conv : Converges τ ((eval E y + (- eval E x)) + (- (d * eval (deriv-entire E) x)))
    conv = Converges-+ (Converges-+ (Σ∞-conv (term-summable E y)) (Converges-neg (Σ∞-conv (term-summable E x))))
                       (Converges-neg (Converges-*ˡ arch d (sx-conv E x)))

    g : ℕ → A
    g zero          = 0#
    g (suc zero)    = 0#
    g (suc (suc m)) = q * (∣ deriv (deriv c) m ∣ * (fromℕ K ^ m))

    conv-g : Converges g (q * Σ∞ S)
    conv-g = Converges-resp-≈ (λ _ → refl)
      (solve 1 (λ s → s :+ ((con (+ 0) :+ con (+ 0)) :+ con (+ 0)) := s) refl (q * Σ∞ S))
      (Converges-pre 2 {g} (Converges-*ˡ arch q (Σ∞-conv S)))

    0≤q : 0# ≤ q
    0≤q = 0≤*0≤ (0≤∣x∣ d) (0≤∣x∣ d)
    hq : ∣ d * d ∣ ≤ q
    hq = ≤-respˡ-≈ (sym (∣x*y∣≈∣x∣*∣y∣ d d)) (≤-refl {q})

    bound : ∀ n → ∣ τ n ∣ ≤ g n
    bound zero = zero-abs (solve 2 (λ c d → (c :* con (+ 1) :+ :- (c :* con (+ 1))) :+ :- (d :* (c :* con (+ 0))) := con (+ 0)) refl (c 0) d)
    bound (suc zero) = zero-abs (solve 3 (λ c x y → (c :* (y :* con (+ 1)) :+ :- (c :* (x :* con (+ 1)))) :+ :- ((y :- x) :* (c :* ((con (+ 1) :+ con (+ 0)) :* con (+ 1)))) := con (+ 0)) refl (c 1) x y)
    bound (suc (suc m)) = begin
      ∣ τ (suc (suc m)) ∣
        ≈⟨ ∣∣-cong tτ ⟩
      ∣ c′ * Rem x y m ∣
        ≈⟨ ∣x*y∣≈∣x∣*∣y∣ c′ (Rem x y m) ⟩
      ∣ c′ ∣ * ∣ Rem x y m ∣
        ≤⟨ *-monoˡ-≤ {∣ c′ ∣} (0≤∣x∣ c′) (Rem-bound hx hy 0≤q hq m) ⟩
      ∣ c′ ∣ * (((fromℕ (suc m) * fromℕ (suc (suc m))) * (fromℕ K ^ m)) * q)
        ≈⟨ solve 4 (λ cc Km qq m′ → cc :* ((((con (+ 1) :+ m′) :* (con (+ 1) :+ (con (+ 1) :+ m′))) :* Km) :* qq)
                      := qq :* (((con (+ 1) :+ m′) :* ((con (+ 1) :+ (con (+ 1) :+ m′)) :* cc)) :* Km)) refl ∣ c′ ∣ (fromℕ K ^ m) q (fromℕ m) ⟩
      q * ((fromℕ (suc m) * (fromℕ (suc (suc m)) * ∣ c′ ∣)) * (fromℕ K ^ m))
        ≈⟨ *-cong refl (*-cong (sym (abs-dd m c′)) refl) ⟩
      q * (∣ deriv (deriv c) m ∣ * (fromℕ K ^ m))
        ∎
      where
      c′ : A
      c′ = c (suc (suc m))
      tτ : τ (suc (suc m)) ≈ (c′ * Rem x y m)
      tτ = solve 6 (λ cc x y X Y m′ →
            (cc :* (y :* (y :* Y)) :+ :- (cc :* (x :* (x :* X)))) :+ :- ((y :- x) :* (cc :* ((con (+ 1) :+ (con (+ 1) :+ m′)) :* (x :* X))))
            := cc :* (((y :* (y :* Y)) :- (x :* (x :* X))) :- (((con (+ 1) :+ (con (+ 1) :+ m′)) :* (x :* X)) :* (y :- x))))
            refl c′ x y (x ^ m) (y ^ m) (fromℕ m)

  -- every x ∈ [ l , u ] has ∣ x ∣ ≤ K for one natural K
  interval-bound : ∀ l u → Σ[ K ∈ ℕ ] (∀ {x} → x ∈[ l , u ] → ∣ x ∣ ≤ fromℕ K)
  interval-bound l u = proj₁ Kh , ∈-bound
    where
    Kh : Σ[ K ∈ ℕ ] ((∣ l ∣ + ∣ u ∣) ≤ fromℕ K)
    Kh = bound-ℕ arch (∣ l ∣ + ∣ u ∣)
    ∣u∣≤ : ∣ u ∣ ≤ (∣ l ∣ + ∣ u ∣)
    ∣u∣≤ = ≤-respˡ-≈ (+-identityˡ ∣ u ∣) (+-mono-≤-≤ (0≤∣x∣ l) (≤-refl {∣ u ∣}))
    ∣l∣≤ : ∣ l ∣ ≤ (∣ l ∣ + ∣ u ∣)
    ∣l∣≤ = ≤-respˡ-≈ (+-identityʳ ∣ l ∣) (+-mono-≤-≤ (≤-refl {∣ l ∣}) (0≤∣x∣ u))
    ∈-bound : ∀ {x} → x ∈[ l , u ] → ∣ x ∣ ≤ fromℕ (proj₁ Kh)
    ∈-bound {x} x∈ = ∣∣≤-intro
      (≤-trans {x} {u} {fromℕ (proj₁ Kh)} (_∈[_,_].hi x∈) (≤-trans {u} {∣ u ∣} {fromℕ (proj₁ Kh)} (x≤∣x∣ u) (≤-trans {∣ u ∣} {∣ l ∣ + ∣ u ∣} {fromℕ (proj₁ Kh)} ∣u∣≤ (proj₂ Kh))))
      (≤-trans { - x} { - l} {fromℕ (proj₁ Kh)} (-‿anti-≤ (_∈[_,_].lo x∈)) (≤-trans { - l} {∣ l ∣} {fromℕ (proj₁ Kh)} (-x≤∣x∣ l) (≤-trans {∣ l ∣} {∣ l ∣ + ∣ u ∣} {fromℕ (proj₁ Kh)} ∣l∣≤ (proj₂ Kh))))

  -- headline: termwise differentiation on every compact interval
  entire-derivative : ∀ {c} (E : IsEntire c) l u → IsDerivative l u (eval E) (eval (deriv-entire E))
  entire-derivative {c} E l u = record { ω = λ n → n ⊗ B ; est = est }
    where
    Kh : Σ[ K ∈ ℕ ] ((∣ l ∣ + ∣ u ∣) ≤ fromℕ K)
    Kh = bound-ℕ arch (∣ l ∣ + ∣ u ∣)
    K : ℕ
    K = proj₁ Kh
    S : IsAbsSummable (λ n → ∣ deriv (deriv c) n ∣ * (fromℕ K ^ n))
    S = IsEntire.summable (deriv-entire (deriv-entire E)) K
    mh : A
    mh = Σ∞ S
    Bh : Σ[ B ∈ ℕ ] (∣ mh ∣ ≤ fromℕ B)
    Bh = bound-ℕ arch ∣ mh ∣
    B : ℕ
    B = proj₁ Bh
    Q : A
    Q = fromℕ (suc B)
    0≤Q : 0# ≤ Q
    0≤Q = 0≤fromℕ (suc B)
    mh≤Q : mh ≤ Q
    mh≤Q = ≤-trans {mh} {fromℕ B} {Q} (≤-trans {mh} {∣ mh ∣} {fromℕ B} (x≤∣x∣ mh) (proj₂ Bh)) (fromℕ≤suc B)

    ∣u∣≤ : ∣ u ∣ ≤ (∣ l ∣ + ∣ u ∣)
    ∣u∣≤ = ≤-respˡ-≈ (+-identityˡ ∣ u ∣) (+-mono-≤-≤ (0≤∣x∣ l) (≤-refl {∣ u ∣}))
    ∣l∣≤ : ∣ l ∣ ≤ (∣ l ∣ + ∣ u ∣)
    ∣l∣≤ = ≤-respˡ-≈ (+-identityʳ ∣ l ∣) (+-mono-≤-≤ (≤-refl {∣ l ∣}) (0≤∣x∣ u))

    ∈-bound : ∀ {x} → x ∈[ l , u ] → ∣ x ∣ ≤ fromℕ K
    ∈-bound {x} x∈ = ∣∣≤-intro
      (≤-trans {x} {u} {fromℕ K} (_∈[_,_].hi x∈) (≤-trans {u} {∣ u ∣} {fromℕ K} (x≤∣x∣ u) (≤-trans {∣ u ∣} {∣ l ∣ + ∣ u ∣} {fromℕ K} ∣u∣≤ (proj₂ Kh))))
      (≤-trans { - x} { - l} {fromℕ K} (-‿anti-≤ (_∈[_,_].lo x∈)) (≤-trans { - l} {∣ l ∣} {fromℕ K} (-x≤∣x∣ l) (≤-trans {∣ l ∣} {∣ l ∣ + ∣ u ∣} {fromℕ K} ∣l∣≤ (proj₂ Kh))))

    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ n ⊗ B ] →
          ∣ (eval E y - eval E x) - (eval (deriv-entire E) x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y x∈ y∈ hd = begin
      ∣ (eval E y - eval E x) - (eval (deriv-entire E) x * (y - x)) ∣
        ≈⟨ ∣∣-cong (sym (solve 3 (λ fy fx fd → (fy :+ :- fx) :+ :- fd := (fy :- fx) :- fd) refl (eval E y) (eval E x) (eval (deriv-entire E) x * (y - x)))) ⟩
      ∣ (eval E y + (- eval E x)) + (- (eval (deriv-entire E) x * (y - x))) ∣
        ≈⟨ ∣∣-cong (+-cong refl (-‿cong (*-comm _ _))) ⟩
      ∣ (eval E y + (- eval E x)) + (- ((y - x) * eval (deriv-entire E) x)) ∣
        ≤⟨ remainder-bound E K (∈-bound x∈) (∈-bound y∈) ⟩
      (∣ y - x ∣ * ∣ y - x ∣) * mh
        ≤⟨ *-monoˡ-≤ {∣ y - x ∣ * ∣ y - x ∣} (0≤*0≤ (0≤∣x∣ _) (0≤∣x∣ _)) mh≤Q ⟩
      (∣ y - x ∣ * ∣ y - x ∣) * Q
        ≈⟨ *-assoc _ _ _ ⟩
      ∣ y - x ∣ * (∣ y - x ∣ * Q)
        ≤⟨ *-monoˡ-≤ {∣ y - x ∣} (0≤∣x∣ _) (*-mono-≤-nonneg {∣ y - x ∣} {1/[1+ n ⊗ B ]} {Q} 0≤Q
             (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) hd)) ⟩
      ∣ y - x ∣ * (1/[1+ n ⊗ B ] * Q)
        ≈⟨ *-cong refl (trans (*-comm _ _) (1/[1+]-⊗ n B)) ⟩
      ∣ y - x ∣ * 1/[1+ n ]
        ≈⟨ *-comm _ _ ⟩
      1/[1+ n ] * ∣ y - x ∣
        ∎

  -- headline: the antiderivative
  integ-derivative : ∀ {c} (E : IsEntire c) l u → IsDerivative l u (eval (integ-entire E)) (eval E)
  integ-derivative {c} E l u = derivative-resp-f′ (λ x _ → eval-cong (deriv-entire (integ-entire E)) E (deriv-integ c) x)
    (entire-derivative (integ-entire E) l u)
