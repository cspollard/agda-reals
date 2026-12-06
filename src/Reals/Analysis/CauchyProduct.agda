{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Cauchy product of sequences u, v : A × N ⇒ C (for power series:
-- PowerSeriesAlgebra), with the estimates behind its convergence. The
-- definitions and exact identities are in CauchyProductCore, re-exported
-- here; the estimates (Geo, Dominated, npow-vanish) are proved here.
--
--   conv u v ((a, n), i) = uᵢ v_{n−i}
--   cprod u v (a, n)     = Σ_{i<n+1} uᵢ v_{n−i}
--
--   cprod-comm     cprod u v = cprod v u, reindexing i ↦ n − i
--                  (psum-rev) and summing below the bound (psum-upto)
--   cprod-gap      Σ_{i<n} uᵢ · Σ_{j<n} vⱼ − Σ_{k<n} (u ⋆ v)ₖ
--                    = Σ_{i<n} uᵢ (V_n − V_{n−i}),   V = psum v
--   cprod-bound    |uᵢ| ≤ K qⁱ, |vⱼ| ≤ L  ⇒  |(u ⋆ v)ₙ| ≤ L K ρ
--   gap-bound      |uᵢ| ≤ K qⁱ, |vⱼ| ≤ L qʲ ⇒ |gap n| ≤ K L ρ n qⁿ
--   npow-vanish    n qⁿ → 0
--
-- with 0 ≤ q < 1 and (1 − q) ρ = 1 throughout. The dominations are
-- stated at a parameter P : D ⇒ A, for sequences that are only
-- dominated on part of A (power series on a disc).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.CauchyProduct
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; <⇒0<-; inv-pos; 0<1′; neg-≤)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ-zero)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; module Within; IsArchimedean)
open import Reals.Analysis.Within regular extensive pnno F
  using (within-resp; within-mono; within-stable; ≤-stable; ι)
open import Reals.Analysis.Estimates regular extensive F
  using (bound-·; within-nonneg; 0≤-·; ·-monoˡ-≤; ·-monoʳ-≤; half; halves; half-pos; half-∘)
open import Reals.Analysis.Bridge regular extensive pnno F using (≈-ind; ι-suc; ι-+; ι-nonneg)
open import Reals.Analysis.Limits regular extensive pnno F using (Converges; Tail; mkTail; tail)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-zero; psum-suc; ≤-ind; pow; pow-zero; pow-suc; pow-nonneg; geo-closed; bernoulli; geometric)
open import Reals.Analysis.SeriesLimits regular extensive pnno F M using (series-vanish)
open import Reals.Analysis.Sums regular extensive pnno F M
  using (psum-cong; psum-+; psum-scale; psum-shift; psum-split; psum-dominate; psum-bounded)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open import Reals.Analysis.CauchyProductCore regular extensive pnno F M public

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; η; g-η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    A D Γ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  -- a morphism out of A × N is determined by its values at generalised elements
  ext : ∀ {u v : A ×ᶜ N ⇒ C} →
        (∀ {E} (b : E ⇒ A) (n : E ⇒ N) → u ∘ ⟨ b , n ⟩ ≈ v ∘ ⟨ b , n ⟩) → u ≈ v
  ext {u = u} {v} f = ⟺ ((refl⟩∘⟨ η) ○ identityʳ) ○ f π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ

  -- (k + i) ∸ i = k and (k + i) ∸ k = i
  ki∸i : ∀ (k i : Γ ⇒ N) → (k ℕ.+ i) ℕ.∸ i ≈ k
  ki∸i k i = ℕ.+-∸ k i

  ki∸k : ∀ (k i : Γ ⇒ N) → (k ℕ.+ i) ℕ.∸ k ≈ i
  ki∸k k i = ℕ.∸-cong (ℕ.+-comm k i) refl ○ ℕ.+-∸ i k

  -- n = (n ∸ i) + (n ∸ (n ∸ i))
  ∸-split : ∀ (n i : Γ ⇒ N) → n ≈ (n ℕ.∸ i) ℕ.+ (n ℕ.∸ (n ℕ.∸ i))
  ∸-split n i = ⟺ (ℕ.max-sym (n ℕ.∸ i) n ○ ℕ.+-cong refl (ℕ.∸-+-comm n i n ○ ℕ.∸-+ˡ-zero n i) ○ ℕ.+-zeroʳ n)

  0≤∘ : ∀ {Δ} {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ h
  0≤∘ h p = ≤-resp-≈ F (∘-0 h) refl (≤-stable h p)

------------------------------------------------------------------------
-- Geometric estimates, for 0 ≤ q < 1 and (1 − q) ρ = 1

module Geo {q ρ : D ⇒ C} (0≤q : 0# ≤ q) (q<1 : q < 1#) (inv : (1# - q) · ρ ≈ 1#) where

  0≤ρ : 0# ≤ ρ
  0≤ρ = <⇒≤ (inv-pos F (<⇒0<- F q<1) inv)

  inv-at : ∀ {E} (e : E ⇒ D) → (1# - q ∘ e) · ρ ∘ e ≈ 1#
  inv-at {E} e = H.*-congʳ E (⟺ (∘-− _ _ _ ○ H.+-congʳ E (∘-1 e))) ○ ⟺ (∘-· _ _ _) ○ (inv ⟩∘⟨refl) ○ ∘-1 e

  pow≥0 : ∀ {E} (e : E ⇒ D) (n : E ⇒ N) → 0# ≤ pow q ∘ ⟨ e , n ⟩
  pow≥0 = pow-nonneg q 0≤q q<1

  -- qⁿ ≤ 1
  pow≤1 : ∀ {E} (e : E ⇒ D) (n : E ⇒ N) → pow q ∘ ⟨ e , n ⟩ ≤ 1#
  pow≤1 e n = ≤-resp-≈ F refl (∘-1 _) (≤-ind (pow q) 1# base step e n)
    where
    base : ∀ {E} (a : E ⇒ D) → pow q ∘ ⟨ a , ℕ.zero ⟩ ≤ 1# ∘ ⟨ a , ℕ.zero ⟩
    base a = ≤-resp-≈ F (⟺ (pow-zero q a)) (⟺ (∘-1 _)) ≤-refl
    step : ∀ {E} (a : E ⇒ D) (k : E ⇒ N) → pow q ∘ ⟨ a , k ⟩ ≤ 1# ∘ ⟨ a , k ⟩ →
           pow q ∘ ⟨ a , ℕ.suc k ⟩ ≤ 1# ∘ ⟨ a , ℕ.suc k ⟩
    step {E} a k ih = ≤-resp-≈ F (⟺ (pow-suc q a k)) (⟺ (∘-1 _))
      (≤-trans (≤-resp-≈ F refl (H.*-identityʳ E _) (·-monoˡ-≤ (pow≥0 a k) q≤1))
               (≤-resp-≈ F refl (∘-1 _) ih))
      where
      q≤1 : q ∘ a ≤ 1#
      q≤1 = ≤-resp-≈ F refl (∘-1 a) (≤-stable a (<⇒≤ q<1))

  -- Σ_{i<m} qⁱ ≤ ρ
  geo-sum≤ : ∀ {E} (e : E ⇒ D) (m : E ⇒ N) → psum (pow q) ∘ ⟨ e , m ⟩ ≤ ρ ∘ e
  geo-sum≤ {E} e m = 0≤-⇒≤ F (≤-resp-≈ F refl (⟺ eq) (0≤-· (0≤∘ e 0≤ρ) (pow≥0 e m)))
    where
    open RS E
    eq : ρ ∘ e - psum (pow q) ∘ ⟨ e , m ⟩ ≈ ρ ∘ e · pow q ∘ ⟨ e , m ⟩
    eq = solve 4 (λ R S P Q → R :- S := R :* P :+ S :* ((con (+ 1) :- Q) :* R :- con (+ 1))
                                 :- R :* ((con (+ 1) :- Q) :* S :- (con (+ 1) :- P)))
           refl (ρ ∘ e) (psum (pow q) ∘ ⟨ e , m ⟩) (pow q ∘ ⟨ e , m ⟩) (q ∘ e)
      ○ H.+-cong E (H.+-congˡ E (H.*-congˡ E (H.+-congʳ E (inv-at e) ○ H.-‿inverseʳ E 1#)))
                   (H.-‿cong E (H.*-congˡ E (H.+-congʳ E (geo-closed q e m) ○ H.-‿inverseʳ E _)))
      ○ solve 3 (λ R P S → R :* P :+ S :* con (+ 0) :- R :* con (+ 0) := R :* P) refl _ _ _

  -- n qⁿ ≤ ρ, from Bernoulli
  npow≤ : ∀ {E} (e : E ⇒ D) (n : E ⇒ N) → ι ∘ n · pow q ∘ ⟨ e , n ⟩ ≤ ρ ∘ e
  npow≤ {E} e n =
    ≤-trans (≤-resp-≈ F (⟺ eqB) refl (sub-≤ (0≤-· (0≤∘ e 0≤ρ) (pow≥0 e n))))
            (≤-resp-≈ F refl (H.*-identityʳ E _) (·-monoˡ-≤ (0≤∘ e 0≤ρ) (bernoulli q 0≤q q<1 e n)))
    where
    open RS E
    R P I T : E ⇒ C
    R = ρ ∘ e
    P = pow q ∘ ⟨ e , n ⟩
    I = ι ∘ n
    T = 1# - q ∘ e
    sub-≤ : ∀ {x y : E ⇒ C} → 0# ≤ y → x - y ≤ x
    sub-≤ {x} {y} p = 0≤-⇒≤ F (≤-resp-≈ F refl (solve 2 (λ x y → y := x :- (x :- y)) refl x y) p)
    eqB : I · P ≈ R · (P · (1# + I · T)) - R · P
    eqB = ⟺ (solve 4 (λ R P I T → R :* (P :* (con (+ 1) :+ I :* T)) :- R :* P
                         := I :* P :+ (I :* P) :* (T :* R :- con (+ 1))) refl R P I T
           ○ H.+-congˡ E (H.*-congˡ E (H.+-congʳ E (inv-at e) ○ H.-‿inverseʳ E 1#) ○ H.zeroʳ E _)
           ○ H.+-identityʳ E _)

------------------------------------------------------------------------
-- Dominated tails, products and gaps

module Dominated {P : D ⇒ A} {q ρ : D ⇒ C} (0≤q : 0# ≤ q) (q<1 : q < 1#) (inv : (1# - q) · ρ ≈ 1#) where

  open Geo 0≤q q<1 inv

  -- |w (P e, i)| ≤ K e qⁱ
  Dom : (w : A ×ᶜ N ⇒ C) (K : D ⇒ C) → Set _
  Dom w K = ∀ {E} (e : E ⇒ D) (i : E ⇒ N) → W (K ∘ e · pow q ∘ ⟨ e , i ⟩) (w ∘ ⟨ P ∘ e , i ⟩) 0#

  dom≥0 : ∀ {w K} → Dom w K → ∀ {E} (e : E ⇒ D) → 0# ≤ K ∘ e
  dom≥0 d {E} e = ≤-resp-≈ F refl (H.*-congˡ E (pow-zero q e) ○ H.*-identityʳ E _) (within-nonneg (d e ℕ.zero))

  -- |Σ_{m≤i<m+j} vᵢ| ≤ K qᵐ ρ
  tail-dom : ∀ {v : A ×ᶜ N ⇒ C} {K : D ⇒ C} → Dom v K →
             ∀ {E} (e : E ⇒ D) (m j : E ⇒ N) →
             W (K ∘ e · pow q ∘ ⟨ e , m ⟩ · ρ ∘ e) (psum v ∘ ⟨ P ∘ e , m ℕ.+ j ⟩ - psum v ∘ ⟨ P ∘ e , m ⟩) 0#
  tail-dom {v} {K} dv {E} e m j =
    within-resp refl (⟺ diff) refl (within-mono le (psum-dominate v″ Bnd ⟨ P ∘ e , m ⟩ ⟨ e , m ⟩ dom j))
    where
    v″ : (A ×ᶜ N) ×ᶜ N ⇒ C
    v″ = v ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩
    c : D ×ᶜ N ⇒ C
    c = K ∘ π₁ · pow q
    w : (D ×ᶜ N) ×ᶜ N ⇒ C
    w = pow q ∘ (π₁ ⁂ id)
    Bnd : (D ×ᶜ N) ×ᶜ N ⇒ C
    Bnd = (c ∘ π₁) · w
    diff : psum v ∘ ⟨ P ∘ e , m ℕ.+ j ⟩ - psum v ∘ ⟨ P ∘ e , m ⟩ ≈ psum v″ ∘ ⟨ ⟨ P ∘ e , m ⟩ , j ⟩
    diff = H.+-congʳ E (psum-split v (P ∘ e) m j)
      ○ solve 2 (λ x y → (x :+ y) :- x := y) refl _ _
      where open RS E
    dom : ∀ {D′} (h : D′ ⇒ E) (i : D′ ⇒ N) →
          W (Bnd ∘ ⟨ ⟨ e , m ⟩ ∘ h , i ⟩) (v″ ∘ ⟨ ⟨ P ∘ e , m ⟩ ∘ h , i ⟩) 0#
    dom {D′} h i = within-resp
      (H.*-congˡ D′ (pow-+ q (e ∘ h) (m ∘ h) i) ○ ⟺ (H.*-assoc D′ _ _ _)
       ○ ⟺ (∘-· _ _ _ ○ H.*-cong D′ (pullʳ project₁ ○ ∘-· _ _ _ ○ H.*-cong D′ (pullʳ (pullˡ project₁)) (refl⟩∘⟨ ⟨⟩∘))
                                    (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ (pullˡ project₁) identityˡ))))
      (⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
          ○ (refl⟩∘⟨ ⟨⟩-cong₂ (pullˡ project₁ ○ assoc) (ℕ.+-cong (pullˡ project₂) refl))))
      refl (dv (e ∘ h) (m ∘ h ℕ.+ i))
    le : psum Bnd ∘ ⟨ ⟨ e , m ⟩ , j ⟩ ≤ K ∘ e · pow q ∘ ⟨ e , m ⟩ · ρ ∘ e
    le = ≤-resp-≈ F
      (⟺ (psum-scale c w ⟨ e , m ⟩ j
          ○ H.*-cong E (∘-· _ _ _ ○ H.*-congʳ E (pullʳ project₁))
              (psum-cong w (pow q) ⟨ e , m ⟩ e (λ h i → pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ (pullˡ project₁) identityˡ)) j)))
      refl
      (·-monoˡ-≤ (0≤-· (dom≥0 dv e) (pow≥0 e m)) (geo-sum≤ e j))

  -- |(u ⋆ v)ₙ| ≤ L K ρ for |uᵢ| ≤ K qⁱ, |vⱼ| ≤ L
  cprod-bound : ∀ {u v : A ×ᶜ N ⇒ C} {K L : D ⇒ C} → Dom u K →
                (∀ {E} (e : E ⇒ D) (i : E ⇒ N) → W (L ∘ e) (v ∘ ⟨ P ∘ e , i ⟩) 0#) →
                ∀ {E} (e : E ⇒ D) (n : E ⇒ N) → W ((L · K · ρ) ∘ e) (cprod u v ∘ ⟨ P ∘ e , n ⟩) 0#
  cprod-bound {u} {v} {K} {L} du dv {E} e n =
    within-resp refl (⟺ (cprod-at u v (P ∘ e) n)) refl
      (within-mono le (psum-dominate (conv u v) Bd ⟨ P ∘ e , n ⟩ e dom (ℕ.suc n)))
    where
    Bd : D ×ᶜ N ⇒ C
    Bd = (L · K) ∘ π₁ · pow q
    dom : ∀ {D′} (h : D′ ⇒ E) (i : D′ ⇒ N) → W (Bd ∘ ⟨ e ∘ h , i ⟩) (conv u v ∘ ⟨ ⟨ P ∘ e , n ⟩ ∘ h , i ⟩) 0#
    dom {D′} h i = within-resp
      (⟺ (∘-· _ _ _ ○ H.*-congʳ D′ (pullʳ project₁ ○ ∘-· _ _ _) ○ H.*-assoc D′ _ _ _))
      (H.*-comm D′ _ _ ○ ⟺ (conv-pt u v _ i
         ○ H.*-cong D′ (refl⟩∘⟨ ⟨⟩-cong₂ (pullˡ project₁ ○ assoc) refl)
                       (refl⟩∘⟨ ⟨⟩-cong₂ (pullˡ project₁ ○ assoc) (ℕ.∸-cong (pullˡ project₂) refl))))
      refl
      (bound-· (du (e ∘ h) i) (dv (e ∘ h) (n ∘ h ℕ.∸ i)))
    0≤LK : 0# ≤ (L · K) ∘ e
    0≤LK = ≤-resp-≈ F refl (⟺ (∘-· _ _ _))
             (0≤-· (within-nonneg (dv e ℕ.zero)) (dom≥0 du e))
    le : psum Bd ∘ ⟨ e , ℕ.suc n ⟩ ≤ (L · K · ρ) ∘ e
    le = ≤-resp-≈ F (⟺ (psum-scale (L · K) (pow q) e (ℕ.suc n))) (⟺ (∘-· _ _ _))
           (·-monoˡ-≤ 0≤LK (geo-sum≤ e (ℕ.suc n)))

  -- |Σ_{i<n} uᵢ (V_n − V_{n−i})| ≤ K L ρ n qⁿ for |uᵢ| ≤ K qⁱ, |vⱼ| ≤ L qʲ
  gap-bound : ∀ {u v : A ×ᶜ N ⇒ C} {K L : D ⇒ C} → Dom u K → Dom v L →
              ∀ {E} (e : E ⇒ D) (n : E ⇒ N) →
              W ((K · L · ρ) ∘ e · (ι ∘ n · pow q ∘ ⟨ e , n ⟩)) (psum (gap-term u v) ∘ ⟨ ⟨ P ∘ e , n ⟩ , n ⟩) 0#
  gap-bound {u} {v} {K} {L} du dv {E} e n =
    within-resp sumD refl refl (psum-dominate (gap-term u v) Dm ⟨ P ∘ e , n ⟩ ⟨ e , n ⟩ dom n)
    where
    Kρ : D ⇒ C
    Kρ = K · L · ρ
    Dm : (D ×ᶜ N) ×ᶜ N ⇒ C
    Dm = Kρ ∘ π₁ ∘ π₁ · conv (pow q) (pow q)
    Dm-at : ∀ {D′} (a : D′ ⇒ D) (m i : D′ ⇒ N) →
            Dm ∘ ⟨ ⟨ a , m ⟩ , i ⟩ ≈ Kρ ∘ a · (pow q ∘ ⟨ a , i ⟩ · pow q ∘ ⟨ a , m ℕ.∸ i ⟩)
    Dm-at {D′} a m i = ∘-· _ _ _ ○ H.*-cong D′ (pullʳ (pullʳ project₁ ○ project₁)) (conv-at (pow q) (pow q) a m i)
    dom : ∀ {D′} (h : D′ ⇒ E) (i : D′ ⇒ N) →
          W (Dm ∘ ⟨ ⟨ e , n ⟩ ∘ h , i ⟩) (gap-term u v ∘ ⟨ ⟨ P ∘ e , n ⟩ ∘ h , i ⟩) 0#
    dom {D′} h i = within-resp bnd val refl (bound-· (du e′ i) tailb)
      where
      open RS D′
      e′ = e ∘ h
      n′ = n ∘ h
      m = n′ ℕ.∸ i
      tailb : W (L ∘ e′ · pow q ∘ ⟨ e′ , m ⟩ · ρ ∘ e′)
                (psum v ∘ ⟨ P ∘ e′ , n′ ⟩ - psum v ∘ ⟨ P ∘ e′ , m ⟩) 0#
      tailb = within-resp refl (H.+-congʳ D′ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (∸-split n′ i)))) refl
                (tail-dom dv e′ m (n′ ℕ.∸ m))
      bnd : (L ∘ e′ · pow q ∘ ⟨ e′ , m ⟩ · ρ ∘ e′) · (K ∘ e′ · pow q ∘ ⟨ e′ , i ⟩) ≈ Dm ∘ ⟨ ⟨ e , n ⟩ ∘ h , i ⟩
      bnd = solve 5 (λ l pm r k pi → (l :* pm :* r) :* (k :* pi) := (k :* l :* r) :* (pi :* pm))
              refl _ _ _ _ _
          ○ H.*-congʳ D′ (⟺ (∘-· _ _ _ ○ H.*-congʳ D′ (∘-· _ _ _)))
          ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ Dm-at e′ n′ i)
      val : (psum v ∘ ⟨ P ∘ e′ , n′ ⟩ - psum v ∘ ⟨ P ∘ e′ , m ⟩) · u ∘ ⟨ P ∘ e′ , i ⟩ ≈
            gap-term u v ∘ ⟨ ⟨ P ∘ e , n ⟩ ∘ h , i ⟩
      val = H.*-comm D′ _ _ ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ assoc refl) refl) ○ gap-at u v _ _ i)
    c : D ×ᶜ N ⇒ C
    c = Kρ ∘ π₁ · pow q
    c-at : ∀ {D′} (a : D′ ⇒ D) (m : D′ ⇒ N) → c ∘ ⟨ a , m ⟩ ≈ Kρ ∘ a · pow q ∘ ⟨ a , m ⟩
    c-at {D′} a m = ∘-· _ _ _ ○ H.*-congʳ D′ (pullʳ project₁)
    deq : ∀ {D′} (a : D′ ⇒ D) (i k : D′ ⇒ N) →
          Dm ∘ ⟨ ⟨ a , ℕ.suc k ℕ.+ i ⟩ , i ⟩ ≈ (c ∘ π₁) ∘ ⟨ ⟨ a , ℕ.suc k ℕ.+ i ⟩ , i ⟩
    deq {D′} a i k = Dm-at a _ i
      ○ H.*-congˡ D′ (H.*-congˡ D′ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ki∸i (ℕ.suc k) i)) ○ H.*-comm D′ _ _
                     ○ ⟺ (pow-+ q a (ℕ.suc k) i))
      ○ ⟺ (pullʳ project₁ ○ c-at a _)
    sumD : psum Dm ∘ ⟨ ⟨ e , n ⟩ , n ⟩ ≈ Kρ ∘ e · (ι ∘ n · pow q ∘ ⟨ e , n ⟩)
    sumD = psum-bounded Dm (c ∘ π₁) deq e n ○ psum-const c ⟨ e , n ⟩ n ○ H.*-congˡ E (c-at e n)
      ○ solve 3 (λ I k p → I :* (k :* p) := k :* (I :* p)) refl _ _ _
      where open RS E

------------------------------------------------------------------------
-- n qⁿ → 0

npow-vanish : IsArchimedean F → ∀ {q ρ : D ⇒ C} → 0# ≤ q → q < 1# → (1# - q) · ρ ≈ 1# →
              Converges (ι ∘ π₂ · pow q) 0#
npow-vanish arch {q} {ρ} 0≤q q<1 inv {Δ} g ε 0<ε =
  mapᴸ (λ k (M , t) → M ℕ.+ M , mkTail λ h j → bnd k M t h j) (cv g ηg 0<ηg)
  where
  open Geo 0≤q q<1 inv
  cv : Converges (pow q) 0#
  cv = series-vanish (geometric q 0≤q q<1 inv arch)
  ηg : Δ ⇒ C
  ηg = (ε · half) · (1# - q) ∘ g
  0<ηg : 0# < ηg
  0<ηg = ·-pos (·-pos 0<ε half-pos) (<-resp-≈ (∘-0 g) refl (<-stable g (<⇒0<- F q<1)))
  bnd : ∀ {E} (k : E ⇒ Δ) (M : E ⇒ N) → Tail (pow q) 0# (g ∘ k) (ηg ∘ k) M →
        ∀ {D′} (h : D′ ⇒ E) (j : D′ ⇒ N) →
        W ((ε ∘ k) ∘ h) ((ι ∘ π₂ · pow q) ∘ ⟨ (g ∘ k) ∘ h , (M ℕ.+ M) ∘ h ℕ.+ j ⟩) (0# ∘ (g ∘ k) ∘ h)
  bnd {E} k M t {D′} h j = within-resp refl (⟺ valeq) refl (mkWithin up′ lo′)
    where
    open RS D′
    G = (g ∘ k) ∘ h
    m = M ∘ h
    ε′ = (ε ∘ k) ∘ h
    R = ρ ∘ G
    T = 1# - q ∘ G
    Eta = (ε′ · half) · T
    Pm = pow q ∘ ⟨ G , m ⟩
    Pj = pow q ∘ ⟨ G , m ℕ.+ j ⟩
    V = ι ∘ (m ℕ.+ (m ℕ.+ j)) · pow q ∘ ⟨ G , m ℕ.+ (m ℕ.+ j) ⟩
    idx : (M ℕ.+ M) ∘ h ℕ.+ j ≈ m ℕ.+ (m ℕ.+ j)
    idx = ℕ.+-cong (ℕ.∘-+ M M h) refl ○ ℕ.+-assoc _ _ _
    valeq : (ι ∘ π₂ · pow q) ∘ ⟨ G , (M ℕ.+ M) ∘ h ℕ.+ j ⟩ ≈ V
    valeq = ∘-· _ _ _ ○ H.*-cong D′ (pullʳ project₂ ○ (refl⟩∘⟨ idx)) (refl⟩∘⟨ ⟨⟩-cong₂ refl idx)
    ηat : (ηg ∘ k) ∘ h ≈ Eta
    ηat = assoc ○ ∘-· _ _ _
      ○ H.*-cong D′ (∘-· _ _ _ ○ H.*-cong D′ sym-assoc (half-∘ _))
                    (assoc ○ (refl⟩∘⟨ sym-assoc) ○ ∘-− _ _ _ ○ H.+-congʳ D′ (∘-1 _))
    minus0 : ∀ (x : D′ ⇒ C) → x - 0# ≈ x
    minus0 x = solve 1 (λ x → x :- con (+ 0) := x) refl x
    tailP : ∀ (i : D′ ⇒ N) → pow q ∘ ⟨ G , m ℕ.+ i ⟩ ≤ Eta
    tailP i = ≤-resp-≈ F (H.+-congˡ D′ (H.-‿cong D′ (∘-0 _)) ○ minus0 _) ηat (Within.upper (tail t h i))
    Pm≤ : Pm ≤ Eta
    Pm≤ = ≤-resp-≈ F (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-zeroʳ m)) refl (tailP ℕ.zero)
    e1 : V ≈ (ι ∘ m · Pm) · Pj + (ι ∘ (m ℕ.+ j) · Pj) · Pm
    e1 = H.*-cong D′ (ι-+ m (m ℕ.+ j)) (pow-+ q G m (m ℕ.+ j))
      ○ solve 4 (λ a b x y → (a :+ b) :* (x :* y) := (a :* x) :* y :+ (b :* y) :* x) refl _ _ _ _
    Reta : R · Eta ≈ ε′ · half
    Reta = solve 4 (λ R e hh T → R :* ((e :* hh) :* T) := (e :* hh) :* (T :* R)) refl R ε′ half T
         ○ H.*-congˡ D′ (inv-at G) ○ H.*-identityʳ D′ _
    0≤R : 0# ≤ R
    0≤R = 0≤∘ G 0≤ρ
    up : V ≤ ε′
    up = ≤-resp-≈ F (⟺ e1) (H.+-cong D′ Reta Reta ○ halves ε′)
      (+-mono-≤ F (≤-trans (·-monoʳ-≤ (pow≥0 G _) (npow≤ G m)) (·-monoˡ-≤ 0≤R (tailP j)))
                  (≤-trans (·-monoʳ-≤ (pow≥0 G m) (npow≤ G (m ℕ.+ j))) (·-monoˡ-≤ 0≤R Pm≤)))
    nn : 0# ≤ V
    nn = 0≤-· (ι-nonneg _) (pow≥0 G _)
    up′ : V - 0# ∘ G ≤ ε′
    up′ = ≤-resp-≈ F (⟺ (H.+-congˡ D′ (H.-‿cong D′ (∘-0 _)) ○ minus0 V)) refl up
    lo′ : 0# ∘ G - V ≤ ε′
    lo′ = ≤-trans (≤-resp-≈ F (⟺ (H.+-congʳ D′ (∘-0 _) ○ H.+-identityˡ D′ _))
                               (solve 0 (:- con (+ 0) := con (+ 0)) refl) (neg-≤ F nn))
                  (0≤∘ h (0≤∘ k (<⇒≤ 0<ε)))
