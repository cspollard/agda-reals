{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The ratio test, with ratio ½.
--
-- If |a 0| ≤ 1 and |a (n+1)| ≤ ½ |a n| (ratio-test's hypotheses, the
-- second as "within ε gives within ε/2"), then |a n| ≤ 2⁻ⁿ (ratio-dom)
-- and the partial sums of a have an explicit Cauchy modulus, by the
-- comparison test against Σ 2⁻ⁿ.
--
-- That series has the modulus k ↦ 4k + 2 (geo½-cauchy): its partial
-- sums are 2 (1 − 2⁻ⁿ) (geo-closed), so two of them past n differ by at
-- most 2 · 2⁻ⁿ, and Bernoulli's inequality 2⁻ⁿ (1 + n/2) ≤ 1 makes that
-- at most 1/(k+1) at n = 4k + 2. The modulus is a morphism: no
-- countable choice. A general ratio q < 1 reduces to this one by
-- grouping terms; exp only needs ½.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Ratio
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; inv-pos; 0<1′; +-mono-<-<)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (0≤-·)
open import Reals.Analysis.Cauchy regular extensive pnno F using (CauchyModulus; mkCauchy)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-nonneg; ι-suc; ι-+; inv-at; r-pos)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; pow; pow-zero; pow-suc; pow-nonneg; bernoulli; geo-closed; ≤-ind; comparison)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Lattice.Lattice regular extensive F M using (∣_∣; ∣∣-∘; ∣∣-cong)

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  ι : N ⇒ C
  ι = fromℕᴿ commutativeRing

  r : N ⇒ C
  r = proj₁ (Spec.positivesInvertible F)

  1/[1+_] : Γ ⇒ N → Γ ⇒ C
  1/[1+ n ] = r ∘ n

  ≤-reflexive : ∀ {x y : Γ ⇒ C} → x ≈ y → x ≤ y
  ≤-reflexive p = ≤-resp-≈ F refl p ≤-refl

  -- x ≤ y and 0 ≤ z give x z ≤ y z
  ≤-·-nonneg : ∀ {x y z : Γ ⇒ C} → x ≤ y → 0# ≤ z → x · z ≤ y · z
  ≤-·-nonneg {Γ} {x} {y} {z} p q = 0≤-⇒≤ F (≤-resp-≈ F refl
    (solve 3 (λ x y z → (y :- x) :* z := y :* z :- x :* z) refl x y z) (0≤-· (≤⇒0≤- F p) q))
    where open RS Γ

  -- y − x ≤ y when 0 ≤ x
  sub-≤ : ∀ {x y : Γ ⇒ C} → 0# ≤ x → y - x ≤ y
  sub-≤ {Γ} {x} {y} p = 0≤-⇒≤ F (≤-resp-≈ F refl (solve 2 (λ x y → x := y :- (y :- x)) refl x y) p)
    where open RS Γ

------------------------------------------------------------------------
-- One half

0<2 : ∀ {X} → 0# {X} < 1# + 1#
0<2 {X} = <-resp-≈ (H.+-identityʳ X 0#) refl (+-mono-<-< F (0<1′ F) (0<1′ F))

half : ∀ {X} → X ⇒ C
half = proj₁ (inverse (#-inr 0<2))

two-half : ∀ {X} → (1# + 1#) · half {X} ≈ 1#
two-half = proj₂ (inverse (#-inr 0<2))

half-pos : ∀ {X} → 0# {X} < half
half-pos = inv-pos F 0<2 two-half

halves : ∀ {X} (ε : X ⇒ C) → ε · half + ε · half ≈ ε
halves {X} ε = solve 2 (λ ε h → ε :* h :+ ε :* h := ε :* ((con (+ 1) :+ con (+ 1)) :* h)) refl ε half
             ○ H.*-congˡ X two-half ○ H.*-identityʳ X ε
  where open RS X

half-∘ : ∀ {X Y} (g : Y ⇒ X) → half ∘ g ≈ half
half-∘ {X} {Y} g =
  ⟺ (H.*-congˡ Y two-half ○ H.*-identityʳ Y (half ∘ g))
  ○ solve 2 (λ u h → u :* ((con (+ 1) :+ con (+ 1)) :* h) := ((con (+ 1) :+ con (+ 1)) :* u) :* h) refl (half ∘ g) half
  ○ H.*-congʳ Y two-u ○ H.*-identityˡ Y half
  where
  open RS Y
  two-u : (1# + 1#) · (half ∘ g) ≈ 1#
  two-u = H.*-congʳ Y (⟺ (∘-+ 1# 1# g ○ H.+-cong Y (∘-1 g) (∘-1 g))) ○ ⟺ (∘-· _ _ g)
        ○ (two-half ⟩∘⟨refl) ○ ∘-1 g

half<1 : ∀ {X} → half {X} < 1#
half<1 {X} = <-resp-≈ (H.+-identityˡ X half) (H.+-cong X (⟺ (H.*-identityˡ X half)) (⟺ (H.*-identityˡ X half)) ○ halves 1#)
               (+-mono-< half half-pos)

0≤half : ∀ {X} → 0# {X} ≤ half
0≤half = <⇒≤ half-pos

------------------------------------------------------------------------
-- The series Σ 2⁻ⁿ

module _ {Γ : Obj} where

  P : Γ ×ᶜ N ⇒ C
  P = pow half

  S : Γ ×ᶜ N ⇒ C
  S = psum P

  -- k ↦ 4k + 2
  μ½ : Γ ×ᶜ N ⇒ N
  μ½ = ℕ.suc (ℕ.suc ((π₂ ℕ.+ π₂) ℕ.+ (π₂ ℕ.+ π₂)))

  P-nonneg : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → 0# ≤ P ∘ ⟨ g , n ⟩
  P-nonneg = pow-nonneg half 0≤half half<1

  P-suc : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → P ∘ ⟨ g , ℕ.suc n ⟩ ≈ P ∘ ⟨ g , n ⟩ · half
  P-suc {Δ} g n = pow-suc half g n ○ H.*-congˡ Δ (half-∘ g)

  private
    shrink : ∀ {Δ} {x : Δ ⇒ C} → 0# ≤ x → x · half ≤ x
    shrink {Δ} p = ≤-resp-≈ F (H.*-comm Δ _ _) (H.*-identityˡ Δ _) (≤-·-nonneg (<⇒≤ half<1) p)

    -- P (m + i) ≤ P m
    P-anti : ∀ {Δ} (g : Δ ⇒ Γ) (m i : Δ ⇒ N) → P ∘ ⟨ g , m ℕ.+ i ⟩ ≤ P ∘ ⟨ g , m ⟩
    P-anti g m i = ≤-resp-≈ F (u-at ⟨ g , m ⟩ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.+-cong project₂ refl)))
                              (pullʳ project₁)
                     (≤-ind u (P ∘ π₁) base step ⟨ g , m ⟩ i)
      where
      u : (Γ ×ᶜ N) ×ᶜ N ⇒ C
      u = P ∘ ⟨ π₁ ∘ π₁ , (π₂ ∘ π₁) ℕ.+ π₂ ⟩
      u-at : ∀ {Δ} (a : Δ ⇒ Γ ×ᶜ N) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ P ∘ ⟨ π₁ ∘ a , (π₂ ∘ a) ℕ.+ n ⟩
      u-at a n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
      v-at : ∀ {Δ} (a : Δ ⇒ Γ ×ᶜ N) (n : Δ ⇒ N) → (P ∘ π₁) ∘ ⟨ a , n ⟩ ≈ P ∘ ⟨ π₁ ∘ a , π₂ ∘ a ⟩
      v-at a n = pullʳ project₁ ○ (refl⟩∘⟨ ⟺ g-η)
      base : ∀ {Δ} (a : Δ ⇒ Γ ×ᶜ N) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ (P ∘ π₁) ∘ ⟨ a , ℕ.zero ⟩
      base a = ≤-reflexive (u-at a ℕ.zero ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-zeroʳ _)) ○ ⟺ (v-at a ℕ.zero))
      step : ∀ {Δ} (a : Δ ⇒ Γ ×ᶜ N) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≤ (P ∘ π₁) ∘ ⟨ a , n ⟩ →
             u ∘ ⟨ a , ℕ.suc n ⟩ ≤ (P ∘ π₁) ∘ ⟨ a , ℕ.suc n ⟩
      step a n p =
        ≤-resp-≈ F (⟺ (u-at a (ℕ.suc n) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _)) ○ P-suc (π₁ ∘ a) _))
                   (v-at a n ○ ⟺ (v-at a (ℕ.suc n)))
          (≤-trans (shrink (P-nonneg (π₁ ∘ a) _)) (≤-resp-≈ F (u-at a n) refl p))

    -- S n = 2 (1 − P n)
    S-closed : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → S ∘ ⟨ g , n ⟩ ≈ (1# + 1#) · (1# - P ∘ ⟨ g , n ⟩)
    S-closed {Δ} g n =
      solve 2 (λ s h → s := (con (+ 1) :+ con (+ 1)) :* ((con (+ 1) :- h) :* s)
                           :+ ((con (+ 1) :+ con (+ 1)) :* h :- con (+ 1)) :* s) refl Sn half
      ○ H.+-cong Δ (H.*-congˡ Δ (H.*-congʳ Δ (H.+-congˡ Δ (H.-‿cong Δ (⟺ (half-∘ g)))) ○ geo-closed half g n))
                   (H.*-congʳ Δ (H.+-congʳ Δ two-half ○ H.-‿inverseʳ Δ 1#) ○ H.zeroˡ Δ Sn)
      ○ H.+-identityʳ Δ _
      where
      open RS Δ
      Sn = S ∘ ⟨ g , n ⟩

    -- two partial sums past m differ by at most 2 P m
    S-close : ∀ {Δ} (g : Δ ⇒ Γ) (m i j : Δ ⇒ N) →
              W (P ∘ ⟨ g , m ⟩ + P ∘ ⟨ g , m ⟩) (S ∘ ⟨ g , m ℕ.+ i ⟩) (S ∘ ⟨ g , m ℕ.+ j ⟩)
    S-close {Δ} g m i j =
      mkWithin (≤-resp-≈ F (H.+-cong Δ (⟺ (S-closed g _)) (H.-‿cong Δ (⟺ (S-closed g _)))) refl
                 (bound (P-nonneg g _) (P-anti g m j)))
               (≤-resp-≈ F (H.+-cong Δ (⟺ (S-closed g _)) (H.-‿cong Δ (⟺ (S-closed g _)))) refl
                 (bound (P-nonneg g _) (P-anti g m i)))
      where
      open RS Δ
      Pm : Δ ⇒ C
      Pm = P ∘ ⟨ g , m ⟩
      bound : ∀ {A B : Δ ⇒ C} → 0# ≤ A → B ≤ Pm →
              (1# + 1#) · (1# - A) - (1# + 1#) · (1# - B) ≤ Pm + Pm
      bound {A} {B} 0≤A B≤Pm = ≤-resp-≈ F (⟺ eq) refl (+-mono-≤ F d d)
        where
        d : B - A ≤ Pm
        d = ≤-trans (sub-≤ 0≤A) B≤Pm
        eq : (1# + 1#) · (1# - A) - (1# + 1#) · (1# - B) ≈ (B - A) + (B - A)
        eq = solve 2 (λ A B → (con (+ 1) :+ con (+ 1)) :* (con (+ 1) :- A) :- (con (+ 1) :+ con (+ 1)) :* (con (+ 1) :- B)
                              := (B :- A) :+ (B :- A)) refl A B

    -- 2 P (4k + 2) ≤ 1/(k+1), by Bernoulli
    two-P : ∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) →
            P ∘ ⟨ g , ℕ.suc (ℕ.suc ((k ℕ.+ k) ℕ.+ (k ℕ.+ k))) ⟩ + P ∘ ⟨ g , ℕ.suc (ℕ.suc ((k ℕ.+ k) ℕ.+ (k ℕ.+ k))) ⟩
              ≤ 1/[1+ k ]
    two-P {Δ} g k =
      ≤-resp-≈ F eqL (H.*-identityˡ Δ _)
        (≤-·-nonneg (≤-resp-≈ F (H.*-congˡ Δ E) refl (bernoulli half 0≤half half<1 g n)) (<⇒≤ (r-pos k)))
      where
      open RS Δ
      n : Δ ⇒ N
      n = ℕ.suc (ℕ.suc ((k ℕ.+ k) ℕ.+ (k ℕ.+ k)))
      K Pn : Δ ⇒ C
      K = ι ∘ k
      Pn = P ∘ ⟨ g , n ⟩
      ιn : ι ∘ n ≈ (((K + K) + (K + K)) + 1#) + 1#
      ιn = ι-suc _ ○ H.+-congʳ Δ (ι-suc _ ○ H.+-congʳ Δ (ι-+ _ _ ○ H.+-cong Δ (ι-+ k k) (ι-+ k k)))
      E : 1# + ι ∘ n · (1# - half ∘ g) ≈ (1# + 1#) · (K + 1#)
      E = H.+-congˡ Δ (H.*-cong Δ ιn (H.+-congˡ Δ (H.-‿cong Δ (half-∘ g))))
        ○ solve 2 (λ K h → con (+ 1) :+ ((((K :+ K) :+ (K :+ K)) :+ con (+ 1)) :+ con (+ 1)) :* (con (+ 1) :- h)
                   := (con (+ 1) :+ con (+ 1)) :* (K :+ con (+ 1))
                      :+ ((K :+ K) :+ con (+ 1)) :* (con (+ 1) :- (con (+ 1) :+ con (+ 1)) :* h)) refl K half
        ○ H.+-congˡ Δ (H.*-congˡ Δ (H.+-congˡ Δ (H.-‿cong Δ two-half) ○ H.-‿inverseʳ Δ 1#) ○ H.zeroʳ Δ _)
        ○ H.+-identityʳ Δ _
      eqL : (Pn · ((1# + 1#) · (K + 1#))) · 1/[1+ k ] ≈ Pn + Pn
      eqL = solve 3 (λ P K R → (P :* ((con (+ 1) :+ con (+ 1)) :* (K :+ con (+ 1)))) :* R
                               := (P :+ P) :* ((K :+ con (+ 1)) :* R)) refl Pn K 1/[1+ k ]
          ○ H.*-congˡ Δ (H.*-congʳ Δ (⟺ (ι-suc k)) ○ inv-at k) ○ H.*-identityʳ Δ _

  -- Σ 2⁻ⁿ has the Cauchy modulus k ↦ 4k + 2
  geo½-cauchy : CauchyModulus S μ½
  geo½-cauchy = mkCauchy λ g k i j →
    within-mono (two-P g k)
      (within-resp refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (μ-at g k)) refl))
                        (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (μ-at g k)) refl))
        (S-close g _ i j))
    where
    μ-at : ∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) → μ½ ∘ ⟨ g , k ⟩ ≈ ℕ.suc (ℕ.suc ((k ℕ.+ k) ℕ.+ (k ℕ.+ k)))
    μ-at g k = assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ project₂)
                                                                          (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ project₂)))))

------------------------------------------------------------------------
-- The ratio test

module _ {Γ} {a : Γ ×ᶜ N ⇒ C}
  (start : ∀ {Δ} (g : Δ ⇒ Γ) → W 1# (a ∘ ⟨ g , ℕ.zero ⟩) 0#)
  (step : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) {ε : Δ ⇒ C} →
          W ε (a ∘ ⟨ g , n ⟩) 0# → W (ε · half) (a ∘ ⟨ g , ℕ.suc n ⟩) 0#) where

  -- |a n| ≤ 2⁻ⁿ
  ratio-dom : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (P ∘ ⟨ g , n ⟩) (a ∘ ⟨ g , n ⟩) 0#
  ratio-dom g n = from (within⇔dist M) (≤-resp-≈ F (u-at g n) refl (≤-ind u P base stp g n))
    where
    u : Γ ×ᶜ N ⇒ C
    u = ∣ a - 0# ∣
    u-at : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u ∘ ⟨ g , n ⟩ ≈ ∣ a ∘ ⟨ g , n ⟩ - 0# ∣
    u-at {Δ} g n = ∣∣-∘ _ _ ○ ∣∣-cong (∘-+ a (- 0#) _ ○ H.+-congˡ Δ (∘-- 0# _ ○ H.-‿cong Δ (∘-0 _)))
    base : ∀ {Δ} (g : Δ ⇒ Γ) → u ∘ ⟨ g , ℕ.zero ⟩ ≤ P ∘ ⟨ g , ℕ.zero ⟩
    base g = ≤-resp-≈ F (⟺ (u-at g ℕ.zero)) (⟺ (pow-zero half g)) (to (within⇔dist M) (start g))
    stp : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u ∘ ⟨ g , n ⟩ ≤ P ∘ ⟨ g , n ⟩ →
          u ∘ ⟨ g , ℕ.suc n ⟩ ≤ P ∘ ⟨ g , ℕ.suc n ⟩
    stp g n p = ≤-resp-≈ F (⟺ (u-at g (ℕ.suc n))) (⟺ (P-suc g n))
      (to (within⇔dist M) (step g n (from (within⇔dist M) (≤-resp-≈ F (u-at g n) refl p))))

  -- the partial sums of a have the Cauchy modulus k ↦ 4 (2k + 1) + 2
  ratio-test : CauchyModulus (psum a) (μ½ ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩)
  ratio-test = comparison ratio-dom geo½-cauchy
