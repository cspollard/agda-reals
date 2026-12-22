{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The order properties of the series exp.
--
-- With ex = exp cc arch (Exp, ExpAdd, ExpContinuity), at every stage:
--
--   exp-0           ex 0 = 1
--   1+≤exp          0 ≤ x → 1 + x ≤ ex x      (the partial sum E (x, 2), expS≤exp)
--   1<exp           0 < x → 1 < ex x
--   exp-inv         ex x · ex (− x) = 1
--   0<exp           0 < ex x                  (a square, and invertible)
--   exp-mono-<      x < y → ex x < ex y       (ex y = ex x · ex (y − x), 1 < ex (y − x))
--   exp-reflects-<  ex x < ex y → x < y       (strong extensionality)
--   exp-cong        x = y → ex x = ex y       (congruence of composition)
--
-- exp-0: e = ex 0 satisfies e · e = e (exp-+) and 1 ≤ e (expS≤exp at
-- n = 1), so e is apart from 0 and cancels.
--
-- exp-reflects-<: from ex x < ex y, ex (y − x) > 1 (exp-+, cancelling
-- ex x > 0). By exp-lipschitz with K = δ = ∣d∣ (d = y − x),
-- ex d − 1 ≤ ∣d∣ · ex ∣d∣, so 0 < ∣d∣ · ex ∣d∣, and ∣d∣ > 0 (ex ∣d∣ > 0).
-- Then d # 0, that is d < 0 ∨ 0 < d on a binary cover; on the first
-- piece d < 0 gives ex d < 1 (exp-mono-<), refuted by 1 < ex d.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.ExpOrder
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; add-diff; <⇒0<-; 0<-⇒<; 0<1′; pos-cancel; ·-monoˡ-<; ·-cancelˡ-<; ·-cancelʳ-≈; +-monoˡ-<; +-mono-≤)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (IsArchimedean; IsCauchyComplete)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F using (within-resp)
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (0≤-sq; half; halves)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (psum-zero; psum-suc)
open import Categories.Object.Reals.Analysis.Exp regular extensive pnno F M using (term; term-zero; term-suc; expS; exp)
open import Categories.Object.Reals.Analysis.ExpAdd regular extensive pnno F M using (exp-+)
open import Categories.Object.Reals.Analysis.ExpContinuity regular extensive pnno F M using (expS≤exp; exp-lipschitz)
open import Categories.Object.Reals.Analysis.Kit regular extensive pnno F using (minus0)
open import Categories.Object.Reals.Analysis.KitMax regular extensive pnno F M using (W-abs)
open Lattice.Lattice regular extensive F M using (∣_∣; ∣∣-nonneg; ∣∣-pos; ∣0∣)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩)
open OF.OrderedField F
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)

  -- 0 ≤ c and c # 0 give 0 < c
  0≤#⇒< : ∀ {c : Γ ⇒ C} → 0# ≤ c → c # 0# → 0# < c
  0≤#⇒< (mk≤ nn) p =
    let (k , l , r) = to #⇔ p
    in glue⟨⟩ {φ = <ₛ} k (⊩-initial (nn (e₁ k) l)) r

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  private
    ex : C ⇒ C
    ex = exp cc arch

  -- ex is a congruence: composition is
  exp-cong : ∀ {x y : Γ ⇒ C} → x ≈ y → ex ∘ x ≈ ex ∘ y
  exp-cong p = refl⟩∘⟨ p

  ----------------------------------------------------------------------
  -- Partial sums at 0, 1 and 2

  -- E (x, 2) = 1 + x
  expS-2 : ∀ (x : Γ ⇒ C) → expS ∘ ⟨ x , ℕ.suc (ℕ.suc ℕ.zero) ⟩ ≈ 1# + x
  expS-2 {Γ} x = psum-suc term x (ℕ.suc ℕ.zero)
    ○ H.+-cong Γ (psum-suc term x ℕ.zero ○ H.+-cong Γ (psum-zero term x) (term-zero x) ○ H.+-identityˡ Γ 1#)
                 (term-suc x ℕ.zero ○ H.*-cong Γ (H.*-congʳ Γ (term-zero x) ○ H.*-identityˡ Γ x) (Spec.1/[1+0] F) ○ H.*-identityʳ Γ x)

  -- E (x, 1) = 1
  expS-1 : ∀ (x : Γ ⇒ C) → expS ∘ ⟨ x , ℕ.suc ℕ.zero ⟩ ≈ 1#
  expS-1 {Γ} x = psum-suc term x ℕ.zero ○ H.+-cong Γ (psum-zero term x) (term-zero x) ○ H.+-identityˡ Γ 1#

  1+≤exp : ∀ {x : Γ ⇒ C} → 0# ≤ x → 1# + x ≤ ex ∘ x
  1+≤exp {x = x} p = ≤-resp-≈ F (expS-2 x) refl (expS≤exp cc arch p (ℕ.suc (ℕ.suc ℕ.zero)))

  1≤exp : ∀ {x : Γ ⇒ C} → 0# ≤ x → 1# ≤ ex ∘ x
  1≤exp {x = x} p = ≤-resp-≈ F (expS-1 x) refl (expS≤exp cc arch p (ℕ.suc ℕ.zero))

  1<exp : ∀ {x : Γ ⇒ C} → 0# < x → 1# < ex ∘ x
  1<exp {Γ} {x} p = <-≤-trans (<-resp-≈ (H.+-identityʳ Γ 1#) refl (+-monoˡ-< F 1# p)) (1+≤exp (<⇒≤ p))

  ----------------------------------------------------------------------
  -- exp 0 = 1

  exp-0 : ex ∘ 0# {Γ} ≈ 1#
  exp-0 {Γ} = ·-cancelʳ-≈ F e#0 (⟺ (exp-+ cc arch 0# 0#) ○ exp-cong (H.+-identityˡ Γ 0#) ○ ⟺ (H.*-identityˡ Γ e0))
    where
    e0 : Γ ⇒ C
    e0 = ex ∘ 0#
    1≤e : 1# ≤ e0
    1≤e = 1≤exp (≤-refl {x = 0#})
    e#0 : e0 # 0#
    e#0 = #-inr (<-≤-trans (0<1′ F) 1≤e)

  ----------------------------------------------------------------------
  -- Positivity

  -- ex x · ex (− x) = 1
  exp-inv : ∀ (x : Γ ⇒ C) → ex ∘ x · ex ∘ (- x) ≈ 1#
  exp-inv {Γ} x = ⟺ (exp-+ cc arch x (- x)) ○ exp-cong (H.-‿inverseʳ Γ x) ○ exp-0

  -- ex x = (ex (x/2))²
  exp-sq : ∀ (x : Γ ⇒ C) → ex ∘ x ≈ ex ∘ (x · half) · ex ∘ (x · half)
  exp-sq x = exp-cong (⟺ (halves x)) ○ exp-+ cc arch (x · half) (x · half)

  0<exp : ∀ (x : Γ ⇒ C) → 0# < ex ∘ x
  0<exp x = 0≤#⇒< (≤-resp-≈ F refl (⟺ (exp-sq x)) (0≤-sq _)) (invertible⇒# (exp-inv x))

  ----------------------------------------------------------------------
  -- Monotonicity

  exp-mono-< : ∀ {x y : Γ ⇒ C} → x < y → ex ∘ x < ex ∘ y
  exp-mono-< {Γ} {x} {y} p =
    <-resp-≈ (H.*-identityʳ Γ (ex ∘ x)) (⟺ (exp-+ cc arch x (y - x)) ○ exp-cong (add-diff F x y))
      (·-monoˡ-< F (0<exp x) (1<exp (<⇒0<- F p)))

  -- d < 0 gives ex d < 1
  exp<1 : ∀ {d : Γ ⇒ C} → d < 0# → ex ∘ d < 1#
  exp<1 p = <-resp-≈ refl exp-0 (exp-mono-< p)

  ----------------------------------------------------------------------
  -- Strong extensionality

  -- 1 < ex d gives 0 < d
  1<exp⇒0< : ∀ {d : Γ ⇒ C} → 1# < ex ∘ d → 0# < d
  1<exp⇒0< {Γ} {d} p = go (to ∣∣-pos 0<∣d∣)
    where
    K : Γ ⇒ C
    K = ∣ d ∣

    hd : Spec.Within F K d 0#
    hd = from W-abs ≤-refl

    h0 : Spec.Within F K 0# 0#
    h0 = from W-abs (≤-resp-≈ F (⟺ ∣0∣) refl (∣∣-nonneg d))

    lip : Spec.Within F (K · ex ∘ K) (ex ∘ d) (ex ∘ 0#)
    lip = exp-lipschitz cc arch hd h0 hd

    -- 1 < ex d ≤ 1 + K · ex K
    0<ex-1 : 0# < ex ∘ d - ex ∘ 0#
    0<ex-1 = <⇒0<- F (<-resp-≈ (⟺ exp-0) refl p)

    0<K·ex : 0# < K · ex ∘ K
    0<K·ex = <-≤-trans 0<ex-1 (Spec.Within.upper lip)

    0<∣d∣ : 0# < K
    0<∣d∣ = pos-cancel F (0<exp K) 0<K·ex

    -- on the piece where d < 0, ex d < 1 contradicts 1 < ex d
    go : d # 0# → 0# < d
    go q = let (k , l , r) = to #⇔ q
           in glue⟨⟩ {φ = <ₛ} k (⊩-initial (<-asym (exp<1 (<-resp-≈ refl (∘-0 (e₁ k)) l))
                                                  (<-resp-≈ (∘-1 (e₁ k)) assoc (<-stable (e₁ k) p)))) r

  exp-reflects-< : ∀ {x y : Γ ⇒ C} → ex ∘ x < ex ∘ y → x < y
  exp-reflects-< {Γ} {x} {y} p = 0<-⇒< F (1<exp⇒0< (·-cancelˡ-< F (<⇒≤ (0<exp x)) (<-resp-≈ (⟺ (H.*-identityʳ Γ _)) (⟺ (exp-cong (add-diff F x y)) ○ exp-+ cc arch x (y - x)) p)))
