{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The error function as the antiderivative power series of the Gaussian
-- (PLAN.md M18c).
--
--   erf₀ x = Σ (-1)^k x^(2k+1) / (k! (2k+1))       (= ∫₀ˣ exp (- t²) dt)
--   erf x  = κ * erf₀ x   with  κ * √π = 2          (κ = 2/√π)
--
-- gc k = (-1)^k / k! (by  gc (k+1) = - (gc k * 1/[1+ k ]), so only the
-- numbers 1/[1+ k ] occur); the Gaussian coefficient sequence is its
-- interleaving with zeros, gcoef = interleave gc, and erf₀'s coefficients
-- are  integ gcoef.  exp is a parameter with its series model, as sin and
-- cos are in Trig.Series; κ is a parameter with its specification, as no
-- division is built into IsSqrt.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Root.Structures using (IsSqrt)

module Data.Real.Abstract.Erf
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
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ; small-ℕ)
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-resp-f′; derivative-const-*)
open import Data.Real.Abstract.Derivative.Increasing F L using (derivative⇒strictly-increasing)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing)
open import Data.Real.Abstract.Root.Power F L using (^-nonneg)
open import Data.Real.Abstract.Series.Standard F L using (expTerm; expTerm-summable)
open import Data.Real.Abstract.Series.Ratio F L using (comparison)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.PowerSeries.Sum F L
open import Data.Real.Abstract.PowerSeries.Entire F L
open import Data.Real.Abstract.PowerSeries.Derivative F L
open import Data.Real.Abstract.PowerSeries.Powers F L using (abs-nonneg-≈)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

-- (-1)^k / k!
gc : ℕ → A
gc zero    = 1#
gc (suc k) = - (gc k * 1/[1+ k ])

module Erfs (arch : IsArchimedean) (C : IsCauchyComplete)
            {exp : A → A} (N : IsNaturalExp F exp)
            (exp-series : ∀ x → Converges (expTerm x) (exp x))
            {√_ : A → A} (S : IsSqrt F L √_) (π : A)
            (κ : A) (κ-spec : (κ * (√ π)) ≈ (1# + 1#)) where
  open Sums arch C
  open Entire arch C
  open Derivatives arch C
  open IsNaturalExp N using (isExp)
  open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)

  -- coefficients of exp (- x²):  g (2k) = (-1)^k / k!,  g (2k+1) = 0
  gcoef : ℕ → A
  gcoef = interleave gc

  -- coefficients of erf₀
  ecoef : ℕ → A
  ecoef = integ gcoef

  ----------------------------------------------------------------------
  -- interleaving and powers

  interleave-cong : ∀ {f g} → (∀ j → f j ≈ g j) → ∀ n → interleave f n ≈ interleave g n
  interleave-cong h zero          = h 0
  interleave-cong h (suc zero)    = refl
  interleave-cong h (suc (suc n)) = interleave-cong (λ j → h (suc j)) n

  interleave-pow : ∀ f c x n → (interleave f n * (c * (x ^ n))) ≈ interleave (λ j → f j * (c * ((x * x) ^ j))) n
  interleave-pow f c x zero          = refl
  interleave-pow f c x (suc zero)    = zeroˡ _
  interleave-pow f c x (suc (suc n)) =
    trans (*-cong refl (solve 3 (λ c x X → c :* (x :* (x :* X)) := (c :* (x :* x)) :* X) refl c x (x ^ n)))
      (trans (interleave-pow (λ i → f (suc i)) (c * (x * x)) x n)
             (interleave-cong (λ j → *-cong refl (solve 3 (λ c x P → (c :* (x :* x)) :* P := c :* ((x :* x) :* P)) refl c x ((x * x) ^ j))) n))

  gc-exp : ∀ t k → expTerm (- t) k ≈ (gc k * (t ^ k))
  gc-exp t zero    = sym (*-identityˡ 1#)
  gc-exp t (suc k) = trans (*-cong (*-cong (gc-exp t k) refl) refl)
    (solve 4 (λ g t T e → ((g :* T) :* (:- t)) :* e := (:- (g :* e)) :* (t :* T)) refl (gc k) t (t ^ k) 1/[1+ k ])

  -- the terms of the Gaussian series at x are the interleaved terms of exp (- x²)
  gcoef-term : ∀ x n → term gcoef x n ≈ interleave (expTerm (- (x * x))) n
  gcoef-term x n = trans (*-cong refl (sym (*-identityˡ (x ^ n))))
    (trans (interleave-pow gc 1# x n)
           (interleave-cong (λ j → trans (*-cong refl (*-identityˡ _)) (sym (gc-exp (x * x) j))) n))

  ----------------------------------------------------------------------
  -- the Gaussian series

  gcoef-entire : IsEntire gcoef
  gcoef-entire = record { summable = λ K → comparison-step K }
    where
    comparison-step : ∀ K → IsAbsSummable (λ n → ∣ gcoef n ∣ * (fromℕ K ^ n))
    comparison-step K = comparison (summable-interleave (expTerm-summable arch (- (fromℕ K * fromℕ K)))) cmp
      where
      cmp : ∀ i → _ → ∣ ∣ gcoef i ∣ * (fromℕ K ^ i) ∣ ≤ ∣ interleave (expTerm (- (fromℕ K * fromℕ K))) i ∣
      cmp i _ = begin
        ∣ ∣ gcoef i ∣ * (fromℕ K ^ i) ∣
          ≤⟨ ∣∣≤-nonneg (0≤*0≤ (0≤∣x∣ _) (^-nonneg i (0≤fromℕ K))) ⟩
        ∣ gcoef i ∣ * (fromℕ K ^ i)
          ≈⟨ *-cong refl (sym (abs-nonneg-≈ (^-nonneg i (0≤fromℕ K)))) ⟩
        ∣ gcoef i ∣ * ∣ fromℕ K ^ i ∣
          ≈⟨ sym (∣x*y∣≈∣x∣*∣y∣ _ _) ⟩
        ∣ gcoef i * (fromℕ K ^ i) ∣
          ≈⟨ ∣∣-cong (gcoef-term (fromℕ K) i) ⟩
        ∣ interleave (expTerm (- (fromℕ K * fromℕ K))) i ∣
          ∎

  gauss : ∀ x → eval gcoef-entire x ≈ exp (- (x * x))
  gauss x = Σ∞-≈ (term-summable gcoef-entire x)
    (Converges-resp-≈ (λ n → sym (gcoef-term x n)) refl (Converges-interleave (exp-series (- (x * x)))))

  ecoef-entire : IsEntire ecoef
  ecoef-entire = integ-entire gcoef-entire

  erf₀ : A → A
  erf₀ = eval ecoef-entire

  erf : A → A
  erf x = κ * erf₀ x

  erf₀-0 : erf₀ 0# ≈ 0#
  erf₀-0 = Σ∞-≈ (term-summable ecoef-entire 0#) (Converges-resp-≈ (λ n → sym (z n)) refl Converges-zero)
    where
    z : ∀ n → term ecoef 0# n ≈ 0#
    z zero    = zeroˡ _
    z (suc n) = trans (*-cong refl (zeroˡ _)) (zeroʳ _)
  erf₀-odd : ∀ x → erf₀ (- x) ≈ (- erf₀ x)
  erf₀-odd x = Σ∞-≈ (term-summable ecoef-entire (- x))
    (Converges-resp-≈ (λ n → sym (termodd n)) refl (Converges-neg (Σ∞-conv (term-summable ecoef-entire x))))
    where
    odd-pow : ∀ f m → (interleave f m * ((- x) ^ suc m)) ≈ (- (interleave f m * (x ^ suc m)))
    odd-pow f zero          = solve 2 (λ f x → f :* ((:- x) :* con (+ 1)) := :- (f :* (x :* con (+ 1)))) refl (f 0) x
    odd-pow f (suc zero)    = trans (zeroˡ _) (sym (trans (-‿cong (zeroˡ _)) -0≈0))
    odd-pow f (suc (suc m)) =
      trans (solve 3 (λ x I P → I :* ((:- x) :* ((:- x) :* P)) := (x :* x) :* (I :* P)) refl x (interleave (λ i → f (suc i)) m) ((- x) ^ suc m))
        (trans (*-cong refl (odd-pow (λ i → f (suc i)) m))
               (solve 3 (λ x I Q → (x :* x) :* (:- (I :* Q)) := :- (I :* (x :* (x :* Q)))) refl x (interleave (λ i → f (suc i)) m) (x ^ suc m)))

    termodd : ∀ n → term ecoef (- x) n ≈ (- term ecoef x n)
    termodd zero    = trans (zeroˡ _) (sym (trans (-‿cong (zeroˡ _)) -0≈0))
    termodd (suc m) =
      trans (solve 3 (λ I e P → (I :* e) :* P := e :* (I :* P)) refl (gcoef m) 1/[1+ m ] ((- x) ^ suc m))
        (trans (*-cong refl (odd-pow gc m))
               (solve 3 (λ e I Q → e :* (:- (I :* Q)) := :- ((I :* e) :* Q)) refl 1/[1+ m ] (gcoef m) (x ^ suc m)))

  -- headline: erf′ = κ * exp (- x²) on every compact interval
  erf-derivative : ∀ l u → IsDerivative l u erf (λ x → κ * exp (- (x * x)))
  erf-derivative l u = derivative-const-* κ (proj₁ Kκ) (proj₂ Kκ)
    (derivative-resp-f′ (λ x _ → gauss x) (integ-derivative gcoef-entire l u))
    where
    Kκ : Σ[ K ∈ ℕ ] (∣ κ ∣ ≤ fromℕ K)
    Kκ = bound-ℕ arch ∣ κ ∣

  -- κ > 0, from κ * √π = 2
  κ-pos : 0# < κ
  κ-pos = 0<*⇒0<ˡ (<-respʳ-≈ (sym κ-spec) (0<+0< 0<1 0<1)) (IsSqrt.√-nonneg S π)

  erf-cong : ∀ {x y} → x ≈ y → erf x ≈ erf y
  erf-cong h = *-cong refl (eval-cong-arg ecoef-entire h)

  -- strictly increasing (erf′ > 0 as κ > 0) and uniformly continuous
  erf-increasing : ∀ l u → l < u → IsStrictlyIncreasing l u erf
  erf-increasing l u l<u = derivative⇒strictly-increasing arch (erf-derivative l u) (proj₁ Kc) lb l<u erf-cong
    where
    Kb : Σ[ K ∈ ℕ ] (∀ {x} → x ∈[ l , u ] → ∣ x ∣ ≤ fromℕ K)
    Kb = interval-bound l u
    b : A
    b = fromℕ (proj₁ Kb) * fromℕ (proj₁ Kb)
    xx≤b : ∀ {x} → x ∈[ l , u ] → (x * x) ≤ b
    xx≤b {x} x∈ = ≤-trans {x * x} {∣ x * x ∣} {b} (x≤∣x∣ (x * x))
      (∣*∣≤ {x} {x} {fromℕ (proj₁ Kb)} {fromℕ (proj₁ Kb)} (proj₂ Kb x∈) (proj₂ Kb x∈))
    0<c : 0# < (κ * exp (- b))
    0<c = *-pos κ-pos (exp-pos (- b))
    Kc : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ (κ * exp (- b)))
    Kc = small-ℕ arch 0<c
    lb : ∀ x → x ∈[ l , u ] → 1/[1+ proj₁ Kc ] ≤ (κ * exp (- (x * x)))
    lb x x∈ = ≤-trans {1/[1+ proj₁ Kc ]} {κ * exp (- b)} {κ * exp (- (x * x))} (proj₂ Kc)
                (*-monoˡ-≤ {κ} (<⇒≤ κ-pos) (exp-mono-≤ (-‿anti-≤ (xx≤b x∈))))
  erf-uc : ∀ l u → l < u → IsUniformlyContinuous l u erf
  erf-uc l u l<u = IsStrictlyIncreasing.uc (erf-increasing l u l<u)
