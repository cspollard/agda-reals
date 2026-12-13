{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sine and cosine as power series (PLAN.md M17b), over an Archimedean
-- Cauchy-complete ordered Heyting field with a pseudo-ordered lattice:
--
--   sin x = Σ (-1)^k x^(2k+1) / (2k+1)!        cos x = Σ (-1)^k x^(2k) / (2k)!
--
-- Following the categorical ExpAdd (Categories.Object.Reals.Analysis), but
-- with one series for both: the terms are the real and imaginary parts of
-- (i x)^n / n!, given by the pair recursion of Series.Terms
--
--   (ct x 0 , st x 0) = (1 , 0),
--   (ct x (suc n) , st x (suc n)) = (- st x n * x / (n + 1) , ct x n * x / (n + 1))
--
-- (so the terms of the wrong parity are 0), with no division proofs: only
-- the numbers 1/[1+ n ].  Both term sequences are majorised by
-- expTerm ∣ x ∣ (Series.Standard), so they are absolutely summable
-- (Series.Convergence.sum-exists) for every x.
--
-- The addition formulas are the Cauchy product (Series.Product) of the
-- series of x and of y, whose n-th coefficient is the n-th term for
-- x + y (the binomial identity of Series.Binomial: the real part of
-- (i (x + y))^n / n!).  Parity comes termwise.  The small-angle bounds
-- are the tail estimate for the series from index 2 on, majorised by
-- expTerm ∣ h ∣ for ∣ h ∣ ≤ 1# (Series.Terms.small-tail), since the first
-- two partial sums are 1 and h.  Then mkIsTrig gives the Pythagorean
-- identity.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Trig.Series
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Series.Product F L using (cauchy; cauchy-product)
open import Data.Real.Abstract.Trig.Structures using (IsTrig; mkIsTrig)
open import Data.Real.Abstract.Trig.Series.Terms F L
open import Data.Real.Abstract.Trig.Series.Binomial F L using (binomial)

module Trigs (arch : IsArchimedean) (C : IsCauchyComplete) where

  cos-pt : ∀ x → Σ[ l ∈ A ] Converges (ct x) l
  cos-pt x = sum-exists (ct-summable arch x) C

  sin-pt : ∀ x → Σ[ l ∈ A ] Converges (st x) l
  sin-pt x = sum-exists (st-summable arch x) C

  cos sin : A → A
  cos x = proj₁ (cos-pt x)
  sin x = proj₁ (sin-pt x)

  cos-conv : ∀ x → Converges (ct x) (cos x)
  cos-conv x = proj₂ (cos-pt x)

  sin-conv : ∀ x → Converges (st x) (sin x)
  sin-conv x = proj₂ (sin-pt x)

  cos-cong : ∀ {x y} → x ≈ y → cos x ≈ cos y
  cos-cong {x} {y} h =
    Converges-unique arch (Converges-resp-≈ (λ i → proj₁ (terms-cong h i)) refl (cos-conv x)) (cos-conv y)

  sin-cong : ∀ {x y} → x ≈ y → sin x ≈ sin y
  sin-cong {x} {y} h =
    Converges-unique arch (Converges-resp-≈ (λ i → proj₂ (terms-cong h i)) refl (sin-conv x)) (sin-conv y)

  cos-neg : ∀ x → cos (- x) ≈ cos x
  cos-neg x =
    Converges-unique arch (cos-conv (- x)) (Converges-resp-≈ (λ i → sym (proj₁ (terms-neg x i))) refl (cos-conv x))

  sin-neg : ∀ x → sin (- x) ≈ (- sin x)
  sin-neg x =
    Converges-unique arch (sin-conv (- x))
      (Converges-resp-≈ (λ i → sym (proj₂ (terms-neg x i))) refl (Converges-neg (sin-conv x)))

  cos-+ : ∀ x y → cos (x + y) ≈ ((cos x * cos y) - (sin x * sin y))
  cos-+ x y = Converges-unique arch (cos-conv (x + y))
    (Converges-resp-≈ (λ n → proj₁ (binomial x y n)) refl
      (Converges-+ (cauchy-product arch (ct-summable arch x) (ct-summable arch y) (cos-conv x) (cos-conv y))
                   (Converges-neg (cauchy-product arch (st-summable arch x) (st-summable arch y) (sin-conv x) (sin-conv y)))))

  sin-+ : ∀ x y → sin (x + y) ≈ ((sin x * cos y) + (cos x * sin y))
  sin-+ x y = Converges-unique arch (sin-conv (x + y))
    (Converges-resp-≈ (λ n → proj₂ (binomial x y n)) (+-comm (cos x * sin y) (sin x * cos y))
      (Converges-+ (cauchy-product arch (ct-summable arch x) (st-summable arch y) (cos-conv x) (sin-conv y))
                   (cauchy-product arch (st-summable arch x) (ct-summable arch y) (sin-conv x) (cos-conv y))))

  sin-small : ∀ h → ∣ h ∣ ≤ 1# → ∣ sin h - h ∣ ≤ (h * h)
  sin-small h h≤1 =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (Σ²-st h)))
      (small-tail arch h h≤1 (st h) (λ i → proj₂ (terms-∣∣≤ h i)) (sin-conv h))

  cos-small : ∀ h → ∣ h ∣ ≤ 1# → ∣ cos h - 1# ∣ ≤ (h * h)
  cos-small h h≤1 =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (Σ²-ct h)))
      (small-tail arch h h≤1 (ct h) (λ i → proj₁ (terms-∣∣≤ h i)) (cos-conv h))

  isTrig : IsTrig F L sin cos
  isTrig = mkIsTrig F L sin-cong cos-cong sin-+ cos-+ sin-neg cos-neg sin-small cos-small
