{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The alternating series test (Leibniz).
--
-- If a ≥ 0 is non-increasing, every block of Σ (−1)ⁿ aₙ is bounded by
-- its first term (alt-block):
--
--   |Σ_{m ≤ n < m+i} (−1)ⁿ aₙ| ≤ a m.
--
-- So if a (ν k) ≤ 1/(k+1), the partial sums have the Cauchy modulus
-- k ↦ ν (2k + 1) (alternating).
--
-- The block bound is two inductions on i (≤-ind). With the relative
-- sign ρ = (−1)ⁱ and c = (−1)ᵐ · block, each bound is inductive alone:
--
--   (1 − ρ) a(m+i) ≤ 2c    and    2c ≤ 2 a m − (1 + ρ) a(m+i).
--
-- Signs s = ±1 enter only through s² = 1, which gives 1 ± s ≥ 0 from
-- 2 (1 ± s) = (1 ± s)² (sign-pos): no case split on the sign.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.Alternating
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; 0≤-⇒≤; neg-≤)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (0≤-·; ·-monoˡ-≤; 0≤-sq; 0≤-half)
open import Categories.Object.Reals.Analysis.Cauchy regular extensive pnno F using (CauchyModulus; mkCauchy)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (r-odd; ≈-ind)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M
  using (psum; pow; pow-zero; pow-suc; ≤-ind; sh; sh-at; sh-pt; blk; blk-zero; blk-suc; blk-pt)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  ≤-reflexive : ∀ {x y : Γ ⇒ C} → x ≈ y → x ≤ y
  ≤-reflexive p = ≤-resp-≈ F refl p ≤-refl

  -- s² = 1 gives 1 + s ≥ 0 and 1 − s ≥ 0
  sign-pos : ∀ {s : Γ ⇒ C} → s · s ≈ 1# → 0# ≤ 1# + s × 0# ≤ 1# - s
  sign-pos {Γ} {s} ss = 0≤-half (≤-resp-≈ F refl e₊ (0≤-sq _)) , 0≤-half (≤-resp-≈ F refl e₋ (0≤-sq _))
    where
    open RS Γ
    e₊ : (1# + s) · (1# + s) ≈ (1# + s) + (1# + s)
    e₊ = solve 1 (λ s → (con (+ 1) :+ s) :* (con (+ 1) :+ s)
                        := (con (+ 1) :+ s) :+ (con (+ 1) :+ s) :+ (s :* s :- con (+ 1))) refl s
       ○ H.+-congˡ Γ (H.+-congʳ Γ ss ○ H.-‿inverseʳ Γ 1#) ○ H.+-identityʳ Γ _
    e₋ : (1# - s) · (1# - s) ≈ (1# - s) + (1# - s)
    e₋ = solve 1 (λ s → (con (+ 1) :- s) :* (con (+ 1) :- s)
                        := (con (+ 1) :- s) :+ (con (+ 1) :- s) :+ (s :* s :- con (+ 1))) refl s
       ○ H.+-congˡ Γ (H.+-congʳ Γ ss ○ H.-‿inverseʳ Γ 1#) ○ H.+-identityʳ Γ _

------------------------------------------------------------------------
-- The sign (−1)ⁿ

module _ {Γ : Obj} where

  sgn : Γ ×ᶜ N ⇒ C
  sgn = pow (- 1#)

  sgn-zero : ∀ {Δ} (g : Δ ⇒ Γ) → sgn ∘ ⟨ g , ℕ.zero ⟩ ≈ 1#
  sgn-zero = pow-zero (- 1#)

  sgn-suc : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → sgn ∘ ⟨ g , ℕ.suc n ⟩ ≈ - (sgn ∘ ⟨ g , n ⟩)
  sgn-suc {Δ} g n = pow-suc (- 1#) g n ○ H.*-congˡ Δ (∘-- 1# g ○ H.-‿cong Δ (∘-1 g))
    ○ solve 1 (λ s → s :* :- con (+ 1) := :- s) refl _
    where open RS Δ

  sgn-sq : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → sgn ∘ ⟨ g , n ⟩ · sgn ∘ ⟨ g , n ⟩ ≈ 1#
  sgn-sq g n = ⟺ (∘-· sgn sgn _) ○ ≈-ind (sgn · sgn) 1# base step g n ○ ∘-1 _
    where
    base : ∀ {Δ} (a : Δ ⇒ Γ) → (sgn · sgn) ∘ ⟨ a , ℕ.zero ⟩ ≈ 1# ∘ ⟨ a , ℕ.zero ⟩
    base {Δ} a = ∘-· _ _ _ ○ H.*-cong Δ (sgn-zero a) (sgn-zero a) ○ H.*-identityˡ Δ 1# ○ ⟺ (∘-1 _)
    step : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) → (sgn · sgn) ∘ ⟨ a , n ⟩ ≈ 1# ∘ ⟨ a , n ⟩ →
           (sgn · sgn) ∘ ⟨ a , ℕ.suc n ⟩ ≈ 1# ∘ ⟨ a , ℕ.suc n ⟩
    step {Δ} a n h = ∘-· _ _ _ ○ H.*-cong Δ (sgn-suc a n) (sgn-suc a n)
      ○ solve 1 (λ s → :- s :* :- s := s :* s) refl _ ○ ⟺ (∘-· _ _ _) ○ h ○ ∘-1 _ ○ ⟺ (∘-1 _)
      where open RS Δ

  sgn-sq′ : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) → sgn ∘ p · sgn ∘ p ≈ 1#
  sgn-sq′ {Δ} p = H.*-cong Δ η η ○ sgn-sq (π₁ ∘ p) (π₂ ∘ p)
    where
    η : sgn ∘ p ≈ sgn ∘ ⟨ π₁ ∘ p , π₂ ∘ p ⟩
    η = refl⟩∘⟨ ⟺ g-η

  -- over A = Γ × N: τ = (−1)ᵐ, ρ = (−1)ⁱ, and (−1)ᵐ⁺ⁱ = τ ρ
  private
    τ ρ : (Γ ×ᶜ N) ×ᶜ N ⇒ C
    τ = sgn ∘ π₁
    ρ = sgn ∘ ⟨ π₁ ∘ π₁ , π₂ ⟩

  τ-at : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) (i : Δ ⇒ N) → τ ∘ ⟨ p , i ⟩ ≈ sgn ∘ p
  τ-at p i = pullʳ project₁

  ρ-at : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) (i : Δ ⇒ N) → ρ ∘ ⟨ p , i ⟩ ≈ sgn ∘ ⟨ π₁ ∘ p , i ⟩
  ρ-at p i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂)

  sgn-+ : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) (i : Δ ⇒ N) → sh sgn ∘ ⟨ p , i ⟩ ≈ sgn ∘ p · sgn ∘ ⟨ π₁ ∘ p , i ⟩
  sgn-+ p i = ≈-ind (sh sgn) (τ · ρ) base step p i ○ ev p i
    where
    ev : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) (i : Δ ⇒ N) → (τ · ρ) ∘ ⟨ p , i ⟩ ≈ sgn ∘ p · sgn ∘ ⟨ π₁ ∘ p , i ⟩
    ev {Δ} p i = ∘-· _ _ _ ○ H.*-cong Δ (τ-at p i) (ρ-at p i)
    base : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) → sh sgn ∘ ⟨ p , ℕ.zero ⟩ ≈ (τ · ρ) ∘ ⟨ p , ℕ.zero ⟩
    base {Δ} p = sh-at sgn p ℕ.zero ○ (refl⟩∘⟨ (⟨⟩-cong₂ refl (ℕ.+-zeroʳ _) ○ g-η))
      ○ ⟺ (H.*-identityʳ Δ _) ○ H.*-congˡ Δ (⟺ (sgn-zero (π₁ ∘ p))) ○ ⟺ (ev p ℕ.zero)
    step : ∀ {Δ} (p : Δ ⇒ Γ ×ᶜ N) (i : Δ ⇒ N) → sh sgn ∘ ⟨ p , i ⟩ ≈ (τ · ρ) ∘ ⟨ p , i ⟩ →
           sh sgn ∘ ⟨ p , ℕ.suc i ⟩ ≈ (τ · ρ) ∘ ⟨ p , ℕ.suc i ⟩
    step {Δ} p i h = sh-at sgn p (ℕ.suc i) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _))
      ○ sgn-suc (π₁ ∘ p) _ ○ H.-‿cong Δ (⟺ (sh-at sgn p i) ○ h ○ ev p i)
      ○ solve 2 (λ t r → :- (t :* r) := t :* :- r) refl _ _
      ○ H.*-congˡ Δ (⟺ (sgn-suc (π₁ ∘ p) i)) ○ ⟺ (ev p (ℕ.suc i))
      where open RS Δ

------------------------------------------------------------------------
-- The block bound

module _ {Γ} {a : Γ ×ᶜ N ⇒ C}
         (a≥0 : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → 0# ≤ a ∘ ⟨ g , n ⟩)
         (a↓ : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → a ∘ ⟨ g , ℕ.suc n ⟩ ≤ a ∘ ⟨ g , n ⟩) where

  -- (−1)ⁿ aₙ
  alt : Γ ×ᶜ N ⇒ C
  alt = sgn · a

  private
    A = Γ ×ᶜ N

    τ ρ b c : A ×ᶜ N ⇒ C
    τ = sgn ∘ π₁
    ρ = sgn ∘ ⟨ π₁ ∘ π₁ , π₂ ⟩
    b = sh a
    c = τ · blk alt

    -- at a block start p and an offset i
    module At {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) where
      T R Bb Bv Cv : Δ ⇒ C
      T = sgn ∘ p
      R = ρ ∘ ⟨ p , i ⟩
      Bb = b ∘ ⟨ p , i ⟩
      Bv = blk alt ∘ ⟨ p , i ⟩
      Cv = c ∘ ⟨ p , i ⟩

      c-at : Cv ≈ T · Bv
      c-at = ∘-· _ _ _ ○ H.*-congʳ Δ (τ-at p i)

      R-sq : R · R ≈ 1#
      R-sq = H.*-cong Δ (ρ-at p i) (ρ-at p i) ○ sgn-sq (π₁ ∘ p) i

      Bb≥0 : 0# ≤ Bb
      Bb≥0 = ≤-resp-≈ F refl (⟺ (sh-at a p i)) (a≥0 _ _)

      Bb↓ : b ∘ ⟨ p , ℕ.suc i ⟩ ≤ Bb
      Bb↓ = ≤-resp-≈ F (⟺ (sh-at a p (ℕ.suc i) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _))))
                       (⟺ (sh-at a p i)) (a↓ _ _)

    open At

    R-zero : ∀ {Δ} (p : Δ ⇒ A) → R p ℕ.zero ≈ 1#
    R-zero p = ρ-at p ℕ.zero ○ sgn-zero (π₁ ∘ p)

    R-suc : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → R p (ℕ.suc i) ≈ - R p i
    R-suc {Δ} p i = ρ-at p (ℕ.suc i) ○ sgn-suc (π₁ ∘ p) i ○ H.-‿cong Δ (⟺ (ρ-at p i))

    Bb-zero : ∀ {Δ} (p : Δ ⇒ A) → Bb p ℕ.zero ≈ a ∘ p
    Bb-zero p = sh-at a p ℕ.zero ○ (refl⟩∘⟨ (⟨⟩-cong₂ refl (ℕ.+-zeroʳ _) ○ g-η))

    C-zero : ∀ {Δ} (p : Δ ⇒ A) → Cv p ℕ.zero ≈ 0#
    C-zero {Δ} p = c-at p ℕ.zero ○ H.*-congˡ Δ (blk-zero alt p) ○ H.zeroʳ Δ _

    -- c grows by ρ b
    C-suc : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → Cv p (ℕ.suc i) ≈ Cv p i + R p i · Bb p i
    C-suc {Δ} p i = c-at p (ℕ.suc i) ○ H.*-congˡ Δ (blk-suc alt p i ○ H.+-congˡ Δ sh-alt)
      ○ solve 4 (λ t B r b → t :* (B :+ (t :* r) :* b) := t :* B :+ ((t :* t) :* r) :* b) refl _ _ _ _
      ○ H.+-cong Δ (⟺ (c-at p i)) (H.*-congʳ Δ (H.*-congʳ Δ (sgn-sq′ p) ○ H.*-identityˡ Δ _))
      where
      open RS Δ
      sh-alt : sh alt ∘ ⟨ p , i ⟩ ≈ (T p i · R p i) · Bb p i
      sh-alt = assoc ○ ∘-· _ _ _ ○ H.*-cong Δ (sym-assoc ○ sgn-+ p i ○ H.*-congˡ Δ (⟺ (ρ-at p i))) sym-assoc

    -- (1 − ρ) b ≤ 2c
    lower : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → (1# - R p i) · Bb p i ≤ Cv p i + Cv p i
    lower p i = ≤-resp-≈ F (u-at p i) (v-at p i) (≤-ind u v base step p i)
      where
      u v : A ×ᶜ N ⇒ C
      u = (1# - ρ) · b
      v = c + c
      u-at : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → u ∘ ⟨ p , i ⟩ ≈ (1# - R p i) · Bb p i
      u-at {Δ} p i = ∘-· _ _ _ ○ H.*-congʳ Δ (∘-− _ _ _ ○ H.+-congʳ Δ (∘-1 _))
      v-at : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → v ∘ ⟨ p , i ⟩ ≈ Cv p i + Cv p i
      v-at p i = ∘-+ _ _ _
      base : ∀ {Δ} (p : Δ ⇒ A) → u ∘ ⟨ p , ℕ.zero ⟩ ≤ v ∘ ⟨ p , ℕ.zero ⟩
      base {Δ} p = ≤-reflexive (u-at p ℕ.zero ○ H.*-congʳ Δ (H.+-congˡ Δ (H.-‿cong Δ (R-zero p)))
        ○ solve 1 (λ x → (con (+ 1) :- con (+ 1)) :* x := con (+ 0) :+ con (+ 0)) refl _
        ○ ⟺ (H.+-cong Δ (C-zero p) (C-zero p)) ○ ⟺ (v-at p ℕ.zero))
        where open RS Δ
      step : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → u ∘ ⟨ p , i ⟩ ≤ v ∘ ⟨ p , i ⟩ →
             u ∘ ⟨ p , ℕ.suc i ⟩ ≤ v ∘ ⟨ p , ℕ.suc i ⟩
      step {Δ} p i h = ≤-resp-≈ F (⟺ (u-at p (ℕ.suc i) ○ H.*-congʳ Δ (H.+-congˡ Δ (H.-‿cong Δ (R-suc p i)))))
                                  (⟺ (v-at p (ℕ.suc i) ○ H.+-cong Δ (C-suc p i) (C-suc p i)))
        (≤-trans (≤-resp-≈ F e₁ refl (·-monoˡ-≤ (proj₁ (sign-pos (R-sq p i))) (Bb↓ p i)))
                 (≤-resp-≈ F e₂ e₃ (+-monoʳ-≤ F (Rb + Rb) (≤-resp-≈ F (u-at p i) (v-at p i) h))))
        where
        open RS Δ
        Rb : Δ ⇒ C
        Rb = R p i · Bb p i
        e₁ : (1# + R p i) · b ∘ ⟨ p , ℕ.suc i ⟩ ≈ (1# - - R p i) · b ∘ ⟨ p , ℕ.suc i ⟩
        e₁ = solve 2 (λ r x → (con (+ 1) :+ r) :* x := (con (+ 1) :- :- r) :* x) refl _ _
        e₂ : (1# - R p i) · Bb p i + (Rb + Rb) ≈ (1# + R p i) · Bb p i
        e₂ = solve 2 (λ r x → (con (+ 1) :- r) :* x :+ (r :* x :+ r :* x) := (con (+ 1) :+ r) :* x) refl _ _
        e₃ : (Cv p i + Cv p i) + (Rb + Rb) ≈ (Cv p i + Rb) + (Cv p i + Rb)
        e₃ = solve 2 (λ c y → (c :+ c) :+ (y :+ y) := (c :+ y) :+ (c :+ y)) refl _ _

    -- 2c ≤ 2 a m − (1 + ρ) b
    upper : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) →
            Cv p i + Cv p i ≤ (a ∘ p + a ∘ p) - (1# + R p i) · Bb p i
    upper p i = ≤-resp-≈ F (u-at p i) (v-at p i) (≤-ind u v base step p i)
      where
      u v : A ×ᶜ N ⇒ C
      u = c + c
      v = (a ∘ π₁ + a ∘ π₁) - (1# + ρ) · b
      u-at : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → u ∘ ⟨ p , i ⟩ ≈ Cv p i + Cv p i
      u-at p i = ∘-+ _ _ _
      v-at : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → v ∘ ⟨ p , i ⟩ ≈ (a ∘ p + a ∘ p) - (1# + R p i) · Bb p i
      v-at {Δ} p i = ∘-− _ _ _ ○ H.+-cong Δ (∘-+ _ _ _ ○ H.+-cong Δ (pullʳ project₁) (pullʳ project₁))
        (H.-‿cong Δ (∘-· _ _ _ ○ H.*-congʳ Δ (∘-+ _ _ _ ○ H.+-congʳ Δ (∘-1 _))))
      base : ∀ {Δ} (p : Δ ⇒ A) → u ∘ ⟨ p , ℕ.zero ⟩ ≤ v ∘ ⟨ p , ℕ.zero ⟩
      base {Δ} p = ≤-reflexive (u-at p ℕ.zero ○ H.+-cong Δ (C-zero p) (C-zero p)
        ○ solve 1 (λ x → con (+ 0) :+ con (+ 0) := (x :+ x) :- (con (+ 1) :+ con (+ 1)) :* x) refl _
        ○ H.+-congˡ Δ (H.-‿cong Δ (H.*-cong Δ (H.+-congˡ Δ (⟺ (R-zero p))) (⟺ (Bb-zero p))))
        ○ ⟺ (v-at p ℕ.zero))
        where open RS Δ
      step : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → u ∘ ⟨ p , i ⟩ ≤ v ∘ ⟨ p , i ⟩ →
             u ∘ ⟨ p , ℕ.suc i ⟩ ≤ v ∘ ⟨ p , ℕ.suc i ⟩
      step {Δ} p i h = ≤-resp-≈ F (⟺ (u-at p (ℕ.suc i) ○ H.+-cong Δ (C-suc p i) (C-suc p i)))
                                  (e₁ ○ ⟺ (v-at p (ℕ.suc i) ○ H.+-congˡ Δ (H.-‿cong Δ (H.*-congʳ Δ (H.+-congˡ Δ (R-suc p i))))))
        (≤-trans (≤-resp-≈ F e₃ e₂ (+-monoʳ-≤ F (Rb + Rb) (≤-resp-≈ F (u-at p i) (v-at p i) h)))
                 (+-monoˡ-≤ F (a ∘ p + a ∘ p)
                   (neg-≤ F (·-monoˡ-≤ (proj₂ (sign-pos (R-sq p i))) (Bb↓ p i)))))
        where
        open RS Δ
        Rb : Δ ⇒ C
        Rb = R p i · Bb p i
        e₁ : (a ∘ p + a ∘ p) + - ((1# - R p i) · b ∘ ⟨ p , ℕ.suc i ⟩)
           ≈ (a ∘ p + a ∘ p) - (1# + - R p i) · b ∘ ⟨ p , ℕ.suc i ⟩
        e₁ = solve 3 (λ A r x → (A :+ A) :+ :- ((con (+ 1) :- r) :* x) := (A :+ A) :- (con (+ 1) :+ :- r) :* x) refl _ _ _
        e₂ : ((a ∘ p + a ∘ p) - (1# + R p i) · Bb p i) + (Rb + Rb) ≈ (a ∘ p + a ∘ p) + - ((1# - R p i) · Bb p i)
        e₂ = solve 3 (λ A r x → ((A :+ A) :- (con (+ 1) :+ r) :* x) :+ (r :* x :+ r :* x)
                              := (A :+ A) :+ :- ((con (+ 1) :- r) :* x)) refl _ _ _
        e₃ : (Cv p i + Cv p i) + (Rb + Rb) ≈ (Cv p i + Rb) + (Cv p i + Rb)
        e₃ = solve 2 (λ c y → (c :+ c) :+ (y :+ y) := (c :+ y) :+ (c :+ y)) refl _ _

    -- |block| ≤ a m, at a general block start
    block : ∀ {Δ} (p : Δ ⇒ A) (i : Δ ⇒ N) → W (a ∘ p) (Bv p i) 0#
    block {Δ} p i = mkWithin (0≤-⇒≤ F (≤-resp-≈ F refl q₁ (0≤-+ AC (0≤-· (proj₂ T±) C≥0))))
                             (0≤-⇒≤ F (≤-resp-≈ F refl q₂ (0≤-+ AC (0≤-· (proj₁ T±) C≥0))))
      where
      open RS Δ
      Am Tv Bx Cx : Δ ⇒ C
      Am = a ∘ p
      Tv = T p i
      Bx = Bv p i
      Cx = Cv p i
      0≤-+ : ∀ {x y : Δ ⇒ C} → 0# ≤ x → 0# ≤ y → 0# ≤ x + y
      0≤-+ px py = ≤-resp-≈ F (H.+-identityʳ Δ 0#) refl (+-mono-≤ F px py)
      T± = sign-pos (sgn-sq′ p)
      C≥0 : 0# ≤ Cx
      C≥0 = 0≤-half (≤-trans (0≤-· (proj₂ (sign-pos (R-sq p i))) (Bb≥0 p i)) (lower p i))
      AC : 0# ≤ Am - Cx
      AC = 0≤-half (≤-resp-≈ F refl
             (solve 3 (λ A c y → ((A :+ A) :- y) :- (c :+ c) :+ y := (A :- c) :+ (A :- c)) refl Am Cx _)
             (0≤-+ (≤⇒0≤-′ (upper p i)) (0≤-· (proj₁ (sign-pos (R-sq p i))) (Bb≥0 p i))))
        where
        ≤⇒0≤-′ : ∀ {x y : Δ ⇒ C} → x ≤ y → 0# ≤ y - x
        ≤⇒0≤-′ {x} {y} le = ≤-resp-≈ F (H.-‿inverseʳ Δ x) refl (+-monoʳ-≤ F (- x) le)
      TTB : (Tv · Tv) · Bx ≈ Bx
      TTB = H.*-congʳ Δ (sgn-sq′ p) ○ H.*-identityˡ Δ Bx
      q₁ : (Am - Cx) + (1# - Tv) · Cx ≈ Am - (Bx - 0#)
      q₁ = H.+-cong Δ (H.+-congˡ Δ (H.-‿cong Δ (c-at p i))) (H.*-congˡ Δ (c-at p i))
         ○ solve 3 (λ A t B → (A :- t :* B) :+ (con (+ 1) :- t) :* (t :* B) := A :- (t :* t) :* B) refl Am Tv Bx
         ○ H.+-congˡ Δ (H.-‿cong Δ TTB)
         ○ solve 2 (λ A B → A :- B := A :- (B :- con (+ 0))) refl Am Bx
      q₂ : (Am - Cx) + (1# + Tv) · Cx ≈ Am - (0# - Bx)
      q₂ = H.+-cong Δ (H.+-congˡ Δ (H.-‿cong Δ (c-at p i))) (H.*-congˡ Δ (c-at p i))
         ○ solve 3 (λ A t B → (A :- t :* B) :+ (con (+ 1) :+ t) :* (t :* B) := A :+ (t :* t) :* B) refl Am Tv Bx
         ○ H.+-congˡ Δ TTB
         ○ solve 2 (λ A B → A :+ B := A :- (con (+ 0) :- B)) refl Am Bx

  -- |a m − a (m+1) + … ± a (m+i−1)| ≤ a m
  alt-block : ∀ {Δ} (g : Δ ⇒ Γ) (m i : Δ ⇒ N) →
              W (a ∘ ⟨ g , m ⟩) (psum alt ∘ ⟨ g , m ℕ.+ i ⟩ - psum alt ∘ ⟨ g , m ⟩) 0#
  alt-block g m i = within-resp refl (blk-pt alt g m i) refl (block ⟨ g , m ⟩ i)

------------------------------------------------------------------------
-- The alternating series test

  alternating : ∀ {ν : Γ ×ᶜ N ⇒ N} →
                (∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) → a ∘ ⟨ g , ν ∘ ⟨ g , k ⟩ ⟩ ≤ 1/[1+ k ]) →
                CauchyModulus (psum alt) (ν ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩)
  alternating {ν} small = mkCauchy λ g k i j →
    within-resp (H.+-cong _ refl refl ○ r-odd k) (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (ν′-at g k)) refl))
                (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (ν′-at g k)) refl))
      (within-trans (half g k i) (within-sym (half g k j)))
    where
    k′ : ∀ {Δ} → Δ ⇒ N → Δ ⇒ N
    k′ k = ℕ.suc (k ℕ.+ k)
    ν′-at : ∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) → (ν ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩) ∘ ⟨ g , k ⟩ ≈ ν ∘ ⟨ g , k′ k ⟩
    ν′-at g k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (assoc ○ (refl⟩∘⟨ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ project₂))))
    half : ∀ {Δ} (g : Δ ⇒ Γ) (k i : Δ ⇒ N) →
           W 1/[1+ k′ k ] (psum alt ∘ ⟨ g , ν ∘ ⟨ g , k′ k ⟩ ℕ.+ i ⟩) (psum alt ∘ ⟨ g , ν ∘ ⟨ g , k′ k ⟩ ⟩)
    half g k i = from within-0 (within-mono (small g (k′ k)) (alt-block g _ i))
