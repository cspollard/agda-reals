{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Estimates on powers, for the continuity of power series (M10).
--
-- From xⁿ⁺¹ − yⁿ⁺¹ = x (xⁿ − yⁿ) + yⁿ (x − y), by induction,
-- |xⁿ⁺¹ − yⁿ⁺¹| ≤ (n + 1) sⁿ |x − y| for |x|, |y| ≤ s (pow-diff).
--
-- (1 − q)² Σ_{i<n} (i + 1) qⁱ ≤ 1 for 0 ≤ q < 1 (dgeo-bound), from the
-- identity (1 − q)² Σ_{i<n} (i + 1) qⁱ + qⁿ (1 + n (1 − q)) = 1.
--
-- Split from PowerSeriesContinuity, which re-exports both, to keep each
-- module within the typecheck budget.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerBounds
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0<1′; +-mono-≤; <⇒0<-)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ-zero)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin)
open import Reals.Analysis.Within regular extensive pnno F
  using (ι; within-resp; within-+; within-0; within-stable; within⇔dist)
open import Reals.Analysis.Estimates regular extensive F
  using (bound-·; 0≤-·)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-suc; ι-nonneg; ≈-ind)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-zero; psum-suc; pow; pow-zero; pow-suc; ≤-ind; pow-nonneg)
open import Reals.Analysis.PowerSeries regular extensive pnno F M using (_^_; pow-at; pow-within)
open Lattice.Lattice regular extensive F M using (∣_∣; ∘-∣∣; ∣∣-cong)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂)
  renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

------------------------------------------------------------------------
-- Small facts

private
  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  0≤-+ : ∀ {x y : Γ ⇒ C} → 0# ≤ x → 0# ≤ y → 0# ≤ x + y
  0≤-+ {Γ} px py = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F px py)

  le-+ : ∀ {x y : Γ ⇒ C} → 0# ≤ y → x ≤ x + y
  le-+ {Γ} {x} p = ≤-resp-≈ F (H.+-identityʳ Γ x) refl (+-mono-≤ F (≤-refl {x = x}) p)

  W∘ : ∀ {K x : Γ ⇒ C} (g : Δ ⇒ Γ) → W K x 0# → W (K ∘ g) (x ∘ g) 0#
  W∘ g w = within-resp refl refl (∘-0 g) (within-stable g w)

  W-abs : ∀ {ε u : Γ ⇒ C} → W ε u 0# ⇔ ∣ u ∣ ≤ ε
  W-abs {u = u} = mk⇔ (λ w → ≤-resp-≈ F (∣∣-cong (minus0 u)) refl (to (within⇔dist M) w))
                      (λ p → from (within⇔dist M) (≤-resp-≈ F (∣∣-cong (⟺ (minus0 u))) refl p))

  -- Induction on N for |u n| ≤ ε n.
  within-ind : ∀ {A} (ε u : A ×ᶜ N ⇒ C) →
    (∀ {Δ} (a : Δ ⇒ A) → W (ε ∘ ⟨ a , ℕ.zero ⟩) (u ∘ ⟨ a , ℕ.zero ⟩) 0#) →
    (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → W (ε ∘ ⟨ a , n ⟩) (u ∘ ⟨ a , n ⟩) 0# →
       W (ε ∘ ⟨ a , ℕ.suc n ⟩) (u ∘ ⟨ a , ℕ.suc n ⟩) 0#) →
    ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → W (ε ∘ ⟨ a , n ⟩) (u ∘ ⟨ a , n ⟩) 0#
  within-ind ε u base step a n =
    from W-abs (≤-resp-≈ F (∘-∣∣ u _) refl (≤-ind ∣ u ∣ ε
      (λ b → ≤-resp-≈ F (⟺ (∘-∣∣ u _)) refl (to W-abs (base b)))
      (λ b m p → ≤-resp-≈ F (⟺ (∘-∣∣ u _)) refl
                   (to W-abs (step b m (from W-abs (≤-resp-≈ F (∘-∣∣ u _) refl p)))))
      a n))

  -- |pow x| ≤ pow s at any point, for |x| ≤ s
  pow-bound : ∀ {s x : Δ ⇒ C} → W s x 0# → ∀ {D} (a : D ⇒ Δ) (n : D ⇒ N) →
              W (pow s ∘ ⟨ a , n ⟩) (pow x ∘ ⟨ a , n ⟩) 0#
  pow-bound {s = s} {x} hx a n =
    within-resp (⟺ (pow-at s a n)) (⟺ (pow-at x a n)) refl (pow-within (W∘ a hx) n)

------------------------------------------------------------------------
-- Powers

-- |xⁿ⁺¹ − yⁿ⁺¹| ≤ (n + 1) sⁿ δ for |x|, |y| ≤ s and |x − y| ≤ δ
pow-diff : ∀ {s δ x y : Δ ⇒ C} → W s x 0# → W s y 0# → W δ x y → (n : Δ ⇒ N) →
           W (ι ∘ ℕ.suc n · s ^ n · δ) (x ^ ℕ.suc n) (y ^ ℕ.suc n)
pow-diff {Δ} {s} {δ} {x} {y} hx hy hxy n =
  from within-0 (within-resp (ε-pt id n ○ H.*-congˡ Δ identityʳ) (u-pt id n) refl (within-ind ε u base step id n))
  where
  ε u : Δ ×ᶜ N ⇒ C
  ε = (ι ∘ ℕ.suc π₂) · pow s · (δ ∘ π₁)
  u = pow x ∘ ⟨ π₁ , ℕ.suc π₂ ⟩ - pow y ∘ ⟨ π₁ , ℕ.suc π₂ ⟩
  ε-pt : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → ε ∘ ⟨ a , m ⟩ ≈ ι ∘ ℕ.suc m · pow s ∘ ⟨ a , m ⟩ · δ ∘ a
  ε-pt {D} a m = ∘-· _ _ _ ○ H.*-cong D (∘-· _ _ _ ○ H.*-congʳ D (pullʳ (pullʳ project₂))) (pullʳ project₁)
  sc-pt : ∀ {D} (f : Δ ×ᶜ N ⇒ C) (a : D ⇒ Δ) (m : D ⇒ N) →
          (f ∘ ⟨ π₁ , ℕ.suc π₂ ⟩) ∘ ⟨ a , m ⟩ ≈ f ∘ ⟨ a , ℕ.suc m ⟩
  sc-pt f a m = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂))
  u-pt : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) →
         u ∘ ⟨ a , m ⟩ ≈ pow x ∘ ⟨ a , ℕ.suc m ⟩ - pow y ∘ ⟨ a , ℕ.suc m ⟩
  u-pt {D} a m = ∘-− _ _ _ ○ H.+-cong D (sc-pt (pow x) a m) (H.-‿cong D (sc-pt (pow y) a m))
  hxy∘ : ∀ {D} (a : D ⇒ Δ) → W (δ ∘ a) (x ∘ a - y ∘ a) 0#
  hxy∘ a = to within-0 (within-stable a hxy)
  base : ∀ {D} (a : D ⇒ Δ) → W (ε ∘ ⟨ a , ℕ.zero ⟩) (u ∘ ⟨ a , ℕ.zero ⟩) 0#
  base {D} a = within-resp eε eu refl (hxy∘ a)
    where
    open RS D
    one₁ : ∀ (z : Δ ⇒ C) → pow z ∘ ⟨ a , ℕ.suc ℕ.zero ⟩ ≈ z ∘ a
    one₁ z = pow-suc z a ℕ.zero ○ H.*-congʳ D (pow-zero z a) ○ H.*-identityˡ D _
    eε : δ ∘ a ≈ ε ∘ ⟨ a , ℕ.zero ⟩
    eε = ⟺ (ε-pt a ℕ.zero
           ○ H.*-congʳ D (H.*-cong D (ι-suc ℕ.zero ○ H.+-congʳ D (fromℕᴿ-zero {commutativeRing}))
                                      (pow-zero s a))
           ○ solve 1 (λ d → ((con (+ 0) :+ con (+ 1)) :* con (+ 1)) :* d := d) refl (δ ∘ a))
    eu : x ∘ a - y ∘ a ≈ u ∘ ⟨ a , ℕ.zero ⟩
    eu = ⟺ (u-pt a ℕ.zero ○ H.+-cong D (one₁ x) (H.-‿cong D (one₁ y)))
  step : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → W (ε ∘ ⟨ a , m ⟩) (u ∘ ⟨ a , m ⟩) 0# →
         W (ε ∘ ⟨ a , ℕ.suc m ⟩) (u ∘ ⟨ a , ℕ.suc m ⟩) 0#
  step {D} a m ih = within-resp eε eu (H.+-identityʳ D 0#)
    (within-+ (bound-· (within-resp (ε-pt a m) (u-pt a m) refl ih) (W∘ a hx))
              (bound-· (hxy∘ a) (pow-bound hy a (ℕ.suc m))))
    where
    open RS D
    X Y P : D ⇒ C
    X = pow x ∘ ⟨ a , ℕ.suc m ⟩
    Y = pow y ∘ ⟨ a , ℕ.suc m ⟩
    P = pow s ∘ ⟨ a , m ⟩
    eu : x ∘ a · (X - Y) + Y · (x ∘ a - y ∘ a) ≈ u ∘ ⟨ a , ℕ.suc m ⟩
    eu = solve 4 (λ X Y x y → x :* (X :- Y) :+ Y :* (x :- y) := X :* x :- Y :* y) refl X Y (x ∘ a) (y ∘ a)
       ○ ⟺ (u-pt a (ℕ.suc m) ○ H.+-cong D (pow-suc x a (ℕ.suc m)) (H.-‿cong D (pow-suc y a (ℕ.suc m))))
    eε : s ∘ a · (ι ∘ ℕ.suc m · P · δ ∘ a) + pow s ∘ ⟨ a , ℕ.suc m ⟩ · δ ∘ a ≈ ε ∘ ⟨ a , ℕ.suc m ⟩
    eε = H.+-congˡ D (H.*-congʳ D (pow-suc s a m))
       ○ solve 4 (λ I P s d → s :* ((I :* P) :* d) :+ (P :* s) :* d := ((I :+ con (+ 1)) :* (P :* s)) :* d)
           refl (ι ∘ ℕ.suc m) P (s ∘ a) (δ ∘ a)
       ○ H.*-congʳ D (H.*-cong D (⟺ (ι-suc (ℕ.suc m))) (⟺ (pow-suc s a m)))
       ○ ⟺ (ε-pt a (ℕ.suc m))

-- (1 − q)² Σ_{i<n} (i + 1) qⁱ ≤ 1 for 0 ≤ q < 1
--
-- By induction, (1 − q)² Σ_{i<n} (i + 1) qⁱ + qⁿ (1 + n (1 − q)) = 1.
dgeo-bound : ∀ {q : Δ ⇒ C} → 0# ≤ q → q < 1# → (n : Δ ⇒ N) →
             (1# - q) · (1# - q) · psum (ι ∘ ℕ.suc π₂ · pow q) ∘ ⟨ id , n ⟩ ≤ 1#
dgeo-bound {Δ} {q} 0≤q q<1 n = ≤-resp-≈ F (H.*-congʳ Δ (H.*-cong Δ T-id T-id)) refl (le id n)
  where
  t u : Δ ×ᶜ N ⇒ C
  t = ι ∘ ℕ.suc π₂ · pow q
  u = (1# - q ∘ π₁) · (1# - q ∘ π₁) · psum t + pow q · (1# + ι ∘ π₂ · (1# - q ∘ π₁))
  T-id : 1# - q ∘ id ≈ 1# - q
  T-id = H.+-congˡ Δ (H.-‿cong Δ identityʳ)
  tq : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → (1# - q ∘ π₁) ∘ ⟨ a , m ⟩ ≈ 1# - q ∘ a
  tq {D} a m = ∘-− _ _ _ ○ H.+-cong D (∘-1 _) (H.-‿cong D (pullʳ project₁))
  t-pt : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → t ∘ ⟨ a , m ⟩ ≈ ι ∘ ℕ.suc m · pow q ∘ ⟨ a , m ⟩
  t-pt {D} a m = ∘-· _ _ _ ○ H.*-congʳ D (pullʳ (pullʳ project₂))
  u-pt : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈
         (1# - q ∘ a) · (1# - q ∘ a) · psum t ∘ ⟨ a , m ⟩ + pow q ∘ ⟨ a , m ⟩ · (1# + ι ∘ m · (1# - q ∘ a))
  u-pt {D} a m = ∘-+ _ _ _ ○ H.+-cong D
    (∘-· _ _ _ ○ H.*-congʳ D (∘-· _ _ _ ○ H.*-cong D (tq a m) (tq a m)))
    (∘-· _ _ _ ○ H.*-congˡ D (∘-+ _ _ _ ○ H.+-cong D (∘-1 _) (∘-· _ _ _ ○ H.*-cong D (pullʳ project₂) (tq a m))))
  base : ∀ {D} (a : D ⇒ Δ) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ 1# ∘ ⟨ a , ℕ.zero ⟩
  base {D} a = u-pt a ℕ.zero
    ○ H.+-cong D (H.*-congˡ D (psum-zero t a))
                 (H.*-cong D (pow-zero q a) (H.+-congˡ D (H.*-congʳ D (fromℕᴿ-zero {commutativeRing}))))
    ○ solve 1 (λ Q → ((con (+ 1) :- Q) :* (con (+ 1) :- Q)) :* con (+ 0)
                     :+ con (+ 1) :* (con (+ 1) :+ con (+ 0) :* (con (+ 1) :- Q)) := con (+ 1)) refl (q ∘ a)
    ○ ⟺ (∘-1 _)
    where open RS D
  step : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ 1# ∘ ⟨ a , m ⟩ →
         u ∘ ⟨ a , ℕ.suc m ⟩ ≈ 1# ∘ ⟨ a , ℕ.suc m ⟩
  step {D} a m ih = u-pt a (ℕ.suc m)
    ○ H.+-cong D (H.*-congˡ D (psum-suc t a m ○ H.+-congˡ D (t-pt a m ○ H.*-congʳ D (ι-suc m))))
                 (H.*-cong D (pow-suc q a m) (H.+-congˡ D (H.*-congʳ D (ι-suc m))))
    ○ solve 4 (λ Q S P K →
        ((con (+ 1) :- Q) :* (con (+ 1) :- Q)) :* (S :+ (K :+ con (+ 1)) :* P)
          :+ (P :* Q) :* (con (+ 1) :+ (K :+ con (+ 1)) :* (con (+ 1) :- Q))
        := ((con (+ 1) :- Q) :* (con (+ 1) :- Q)) :* S :+ P :* (con (+ 1) :+ K :* (con (+ 1) :- Q)))
        refl (q ∘ a) (psum t ∘ ⟨ a , m ⟩) (pow q ∘ ⟨ a , m ⟩) (ι ∘ m)
    ○ ⟺ (u-pt a m) ○ ih ○ ∘-1 _ ○ ⟺ (∘-1 _)
    where open RS D
  le : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → (1# - q ∘ a) · (1# - q ∘ a) · psum t ∘ ⟨ a , m ⟩ ≤ 1#
  le {D} a m = ≤-trans (le-+ nn)
    (≤-resp-≈ F (u-pt a m) (∘-1 _) (≤-resp-≈ F refl (≈-ind u 1# base step a m) (≤-refl {x = u ∘ ⟨ a , m ⟩})))
    where
    T≥0 : 0# ≤ 1# - q ∘ a
    T≥0 = <⇒≤ (<⇒0<- F (<-resp-≈ refl (∘-1 a) (<-stable a q<1)))
    nn : 0# ≤ pow q ∘ ⟨ a , m ⟩ · (1# + ι ∘ m · (1# - q ∘ a))
    nn = 0≤-· (pow-nonneg q 0≤q q<1 a m) (0≤-+ (<⇒≤ (0<1′ F)) (0≤-· (ι-nonneg m) T≥0))
