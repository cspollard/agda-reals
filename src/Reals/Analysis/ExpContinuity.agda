{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- exp is continuous: it is bounded and Lipschitz on bounded sets.
--
-- Write t (x, n) = xⁿ/n! (Exp.term) and E (x, n) = Σ_{i<n} t (x, i).
-- For |x|, |y| ≤ K and |x − y| ≤ δ:
--
--   |t (x, n)| ≤ t (K, n)                      (term-bound, induction)
--   |E (x, n)| ≤ E (K, n)                      (expS-bound, Series.dominate)
--   |t (x, n) − t (y, n)| ≤ δ U (K, n)         (term-diff)
--   |E (x, n) − E (y, n)| ≤ δ E (K, n)         (expS-diff)
--
-- where U (K, 0) = 0 and U (K, n+1) = t (K, n), so that K U (K, n) =
-- n t (K, n) (KU) and Σ_{i<n+1} U (K, i) = E (K, n). The induction step
-- for term-diff is
--
--   t (x, n+1) − t (y, n+1) = (x (t (x, n) − t (y, n)) + t (y, n) (x − y)) / (n+1)
--
-- bounded by δ (K U (K, n) + t (K, n)) / (n+1) = δ t (K, n) = δ U (K, n+1).
--
-- Partial sums of t (K, −) increase, so E (K, n) ≤ exp K (expS≤exp,
-- Limits.limit-≤), and the bounds pass to the limits (Limits.limit-within):
--
--   |exp x| ≤ exp K                              (exp-bound)
--   |exp x − exp y| ≤ δ exp K                    (exp-lipschitz)
--
-- So exp is continuous (exp-continuous, by Continuity.lipschitz-cont).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.ExpContinuity
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; ≤⇒0≤-; 0≤-⇒≤; 0<1′; +-mono-≤)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-zero)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (bound-·; 0≤-·; within-nonneg)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-resp; limit-const; limit-stable; limit-shift; limit-≤; limit-within)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-suc; inv-at; r-pos)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; psum-zero; psum-suc; ≤-ind; ≈-ind; dominate)
open import Reals.Analysis.Continuity regular extensive pnno F M using (Continuous; lipschitz-cont)
open import Reals.Analysis.Exp regular extensive pnno F M using (term; term-zero; term-suc; expS; exp; exp-converges)
open Lattice.Lattice regular extensive F M using (∣_∣; ∣∣-∘; ∣∣-cong)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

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

  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  diff∘ : ∀ (a b : Γ ⇒ C) (h : Δ ⇒ Γ) → (a - b) ∘ h ≈ a ∘ h - b ∘ h
  diff∘ {Δ = Δ} a b h = ∘-+ a (- b) h ○ H.+-congˡ Δ (∘-- b h)

  ≤-·-nonneg : ∀ {x y z : Γ ⇒ C} → x ≤ y → 0# ≤ z → z · x ≤ z · y
  ≤-·-nonneg {Γ} {x} {y} {z} p q = 0≤-⇒≤ F (≤-resp-≈ F refl
    (solve 3 (λ x y z → z :* (y :- x) := z :* y :- z :* x) refl x y z) (0≤-· q (≤⇒0≤- F p)))
    where open RS Γ

  -- |y| ≤ y for 0 ≤ y
  within-self : ∀ {y : Γ ⇒ C} → 0# ≤ y → W y y 0#
  within-self {Γ} {y} p = mkWithin (≤-resp-≈ F (⟺ (minus0 y)) refl (≤-refl {x = y}))
    (0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Γ 0#) y+y (+-mono-≤ F p p)))
    where
    open RS Γ
    y+y : y + y ≈ y - (0# - y)
    y+y = solve 1 (λ y → y :+ y := y :- (con (+ 0) :- y)) refl y

  -- scaling a bound by c ≥ 0
  within-scale : ∀ {ε a c : Γ ⇒ C} → W ε a 0# → 0# ≤ c → W (c · ε) (c · a) 0#
  within-scale w q = bound-· w (within-self q)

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
    from W-abs (≤-resp-≈ F (∣∣-∘ u _) refl (≤-ind ∣ u ∣ ε
      (λ b → ≤-resp-≈ F (⟺ (∣∣-∘ u _)) refl (to W-abs (base b)))
      (λ b m p → ≤-resp-≈ F (⟺ (∣∣-∘ u _)) refl
                   (to W-abs (step b m (from W-abs (≤-resp-≈ F (∣∣-∘ u _) refl p)))))
      a n))

  -- a sequence in n at a point x of stage Δ
  at : ∀ {Y} (f : C ×ᶜ N ⇒ Y) (x : Δ ⇒ C) → Δ ×ᶜ N ⇒ Y
  at f x = f ∘ ⟨ x ∘ π₁ , π₂ ⟩

  at-pt : ∀ {Y} (f : C ×ᶜ N ⇒ Y) (x : Δ ⇒ C) {E} (a : E ⇒ Δ) (n : E ⇒ N) →
          at f x ∘ ⟨ a , n ⟩ ≈ f ∘ ⟨ x ∘ a , n ⟩
  at-pt f x a n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂)

  -- x ≤ K from |x| ≤ K
  bnd-nonneg : ∀ {K x : Γ ⇒ C} → W K x 0# → 0# ≤ K
  bnd-nonneg = within-nonneg

  W∘ : ∀ {K x : Γ ⇒ C} (g : Δ ⇒ Γ) → W K x 0# → W (K ∘ g) (x ∘ g) 0#
  W∘ g w = within-resp refl refl (∘-0 g) (within-stable g w)

------------------------------------------------------------------------
-- Terms

term-bound : ∀ {K x : Δ ⇒ C} → W K x 0# →
             ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) → W (term ∘ ⟨ K ∘ g , n ⟩) (term ∘ ⟨ x ∘ g , n ⟩) 0#
term-bound {Δ} {K} {x} hx g n =
  within-resp (at-pt term K g n) (at-pt term x g n) refl (within-ind (at term K) (at term x) base step g n)
  where
  base : ∀ {E} (a : E ⇒ Δ) → W (at term K ∘ ⟨ a , ℕ.zero ⟩) (at term x ∘ ⟨ a , ℕ.zero ⟩) 0#
  base a = within-resp (⟺ (at-pt term K a ℕ.zero ○ term-zero _)) (⟺ (at-pt term x a ℕ.zero ○ term-zero _)) refl
             (within-self (<⇒≤ (0<1′ F)))
  step : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → W (at term K ∘ ⟨ a , m ⟩) (at term x ∘ ⟨ a , m ⟩) 0# →
         W (at term K ∘ ⟨ a , ℕ.suc m ⟩) (at term x ∘ ⟨ a , ℕ.suc m ⟩) 0#
  step {E} a m ih = within-resp (eq (K ∘ a) ○ ⟺ (at-pt term K a (ℕ.suc m))) (eq (x ∘ a) ○ ⟺ (at-pt term x a (ℕ.suc m))) refl
    (within-scale (bound-· (within-resp (at-pt term K a m) (at-pt term x a m) refl ih) (W∘ a hx)) (<⇒≤ (r-pos m)))
    where
    open RS E
    eq : ∀ (z : E ⇒ C) → 1/[1+ m ] · (z · term ∘ ⟨ z , m ⟩) ≈ term ∘ ⟨ z , ℕ.suc m ⟩
    eq z = solve 3 (λ R z t → R :* (z :* t) := (t :* z) :* R) refl 1/[1+ m ] z (term ∘ ⟨ z , m ⟩)
         ○ ⟺ (term-suc z m)

term-nonneg : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ (n : Δ ⇒ N) → 0# ≤ term ∘ ⟨ K , n ⟩
term-nonneg {K = K} p n = within-nonneg (within-resp (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl) refl refl
                            (term-bound (within-self p) id n))

------------------------------------------------------------------------
-- Partial sums

expS-bound : ∀ {K x : Δ ⇒ C} → W K x 0# →
             ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) → W (expS ∘ ⟨ K ∘ g , n ⟩) (expS ∘ ⟨ x ∘ g , n ⟩) 0#
expS-bound {Δ} {K} {x} hx g n =
  within-resp (at-pt expS K g n) (at-pt expS x g n) refl
    (dominate (at expS x) (at expS K) (at term x) (at term K) (s0 x) (s0 K) (ss x) (ss K)
       (λ a m → within-resp (⟺ (at-pt term K a m)) (⟺ (at-pt term x a m)) refl (term-bound hx a m)) g n)
  where
  s0 : ∀ (z : Δ ⇒ C) {E} (a : E ⇒ Δ) → at expS z ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#
  s0 z a = at-pt expS z a ℕ.zero ○ psum-zero term (z ∘ a)
  ss : ∀ (z : Δ ⇒ C) {E} (a : E ⇒ Δ) (m : E ⇒ N) →
       at expS z ∘ ⟨ a , ℕ.suc m ⟩ ≈ at expS z ∘ ⟨ a , m ⟩ + at term z ∘ ⟨ a , m ⟩
  ss z {E} a m = at-pt expS z a (ℕ.suc m) ○ psum-suc term (z ∘ a) m
               ○ ⟺ (H.+-cong E (at-pt expS z a m) (at-pt term z a m))

-- E (K, n) ≤ E (K, n + j) for 0 ≤ K
expS-mono : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ {E} (g : E ⇒ Δ) (n j : E ⇒ N) →
            expS ∘ ⟨ K ∘ g , n ⟩ ≤ expS ∘ ⟨ K ∘ g , n ℕ.+ j ⟩
expS-mono {Δ} {K} p {E} g n j =
  ≤-resp-≈ F (u-pt id j ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ identityʳ)) (v-pt id j ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ (ℕ.+-cong identityʳ refl)))
    (≤-ind u v base step id j)
  where
  u v : E ×ᶜ N ⇒ C
  u = (expS ∘ ⟨ K ∘ g , n ⟩) ∘ π₁
  v = expS ∘ ⟨ (K ∘ g) ∘ π₁ , (n ∘ π₁) ℕ.+ π₂ ⟩
  u-pt : ∀ {D} (a : D ⇒ E) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ expS ∘ ⟨ (K ∘ g) ∘ a , n ∘ a ⟩
  u-pt a m = pullʳ project₁ ○ pullʳ ⟨⟩∘
  v-pt : ∀ {D} (a : D ⇒ E) (m : D ⇒ N) → v ∘ ⟨ a , m ⟩ ≈ expS ∘ ⟨ (K ∘ g) ∘ a , n ∘ a ℕ.+ m ⟩
  v-pt a m = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
  base : ∀ {D} (a : D ⇒ E) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ v ∘ ⟨ a , ℕ.zero ⟩
  base a = ≤-resp-≈ F (⟺ (u-pt a ℕ.zero)) (⟺ (v-pt a ℕ.zero ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-zeroʳ _)))) ≤-refl
  step : ∀ {D} (a : D ⇒ E) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≤ v ∘ ⟨ a , m ⟩ → u ∘ ⟨ a , ℕ.suc m ⟩ ≤ v ∘ ⟨ a , ℕ.suc m ⟩
  step {D} a m q = ≤-trans (≤-resp-≈ F (u-pt a m ○ ⟺ (u-pt a (ℕ.suc m))) (v-pt a m) q)
    (≤-resp-≈ F (H.+-identityʳ D _) (⟺ (v-pt a (ℕ.suc m) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _)) ○ psum-suc term _ _))
      (+-mono-≤ F (≤-refl {x = expS ∘ ⟨ (K ∘ g) ∘ a , n ∘ a ℕ.+ m ⟩})
        (term-nonneg (≤-resp-≈ F (∘-0 _) refl (≤-stable ((g ∘ a)) p) ′) _)))
    where
    _′ : 0# ≤ K ∘ (g ∘ a) → 0# ≤ (K ∘ g) ∘ a
    q′ ′ = ≤-resp-≈ F refl sym-assoc q′

------------------------------------------------------------------------
-- Differences

private
  -- U (K, 0) = 0, U (K, n + 1) = t (K, n)
  U : C ×ᶜ N ⇒ C
  U = ℕ.primrec 0# (term ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩)

  U-zero : ∀ (x : Δ ⇒ C) → U ∘ ⟨ x , ℕ.zero ⟩ ≈ 0#
  U-zero x = ℕ.primrec-zero x ○ ∘-0 x

  U-suc : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) → U ∘ ⟨ x , ℕ.suc n ⟩ ≈ term ∘ ⟨ x , n ⟩
  U-suc x n = ℕ.primrec-suc x n ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂ ○ project₁))

  -- K U (K, n) = n t (K, n)
  KU : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) → x · U ∘ ⟨ x , n ⟩ ≈ ι ∘ n · term ∘ ⟨ x , n ⟩
  KU x n = ⟺ (u-pt x n) ○ ≈-ind u v base step x n ○ v-pt x n
    where
    u v : C ×ᶜ N ⇒ C
    u = π₁ · U
    v = (ι ∘ π₂) · term
    u-pt : ∀ {D} (a : D ⇒ C) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ a · U ∘ ⟨ a , m ⟩
    u-pt {D} a m = ∘-· _ _ _ ○ H.*-congʳ D project₁
    v-pt : ∀ {D} (a : D ⇒ C) (m : D ⇒ N) → v ∘ ⟨ a , m ⟩ ≈ ι ∘ m · term ∘ ⟨ a , m ⟩
    v-pt {D} a m = ∘-· _ _ _ ○ H.*-congʳ D (pullʳ project₂)
    base : ∀ {D} (a : D ⇒ C) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩
    base {D} a = u-pt a ℕ.zero ○ H.*-congˡ D (U-zero a) ○ H.zeroʳ D a
      ○ ⟺ (v-pt a ℕ.zero ○ H.*-congʳ D (fromℕᴿ-zero {commutativeRing}) ○ H.zeroˡ D _)
    step : ∀ {D} (a : D ⇒ C) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ v ∘ ⟨ a , m ⟩ →
           u ∘ ⟨ a , ℕ.suc m ⟩ ≈ v ∘ ⟨ a , ℕ.suc m ⟩
    step {D} a m _ = u-pt a (ℕ.suc m) ○ H.*-congˡ D (U-suc a m)
      ○ solve 3 (λ a t q → a :* t := (t :* a) :* q :+ (a :* t) :* (con (+ 1) :- q)) refl a (term ∘ ⟨ a , m ⟩) Q
      ○ H.+-congˡ D (H.*-congˡ D (H.+-congˡ D (H.-‿cong D (inv-at m)) ○ H.-‿inverseʳ D 1#) ○ H.zeroʳ D _)
      ○ H.+-identityʳ D _
      ○ solve 4 (λ I R t a → (t :* a) :* (I :* R) := I :* ((t :* a) :* R)) refl (ι ∘ ℕ.suc m) 1/[1+ m ] (term ∘ ⟨ a , m ⟩) a
      ○ H.*-congˡ D (⟺ (term-suc a m))
      ○ ⟺ (v-pt a (ℕ.suc m))
      where
      open RS D
      Q : D ⇒ C
      Q = ι ∘ ℕ.suc m · 1/[1+ m ]

  -- the identity t (x, n+1) − t (y, n+1) = (x (tx − ty) + ty (x − y)) / (n+1)
  diff-step : ∀ (x y : Δ ⇒ C) (n : Δ ⇒ N) →
              1/[1+ n ] · (x · (term ∘ ⟨ x , n ⟩ - term ∘ ⟨ y , n ⟩) + term ∘ ⟨ y , n ⟩ · (x - y)) ≈
              term ∘ ⟨ x , ℕ.suc n ⟩ - term ∘ ⟨ y , ℕ.suc n ⟩
  diff-step {Δ} x y n =
    solve 5 (λ R x y tx ty → R :* (x :* (tx :- ty) :+ ty :* (x :- y)) := (tx :* x) :* R :- (ty :* y) :* R)
      refl 1/[1+ n ] x y (term ∘ ⟨ x , n ⟩) (term ∘ ⟨ y , n ⟩)
    ○ ⟺ (H.+-cong Δ (term-suc x n) (H.-‿cong Δ (term-suc y n)))
    where open RS Δ

term-diff : ∀ {K δ x y : Δ ⇒ C} → W K x 0# → W K y 0# → W δ x y →
            ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) →
            W ((δ ∘ g) · U ∘ ⟨ K ∘ g , n ⟩) (term ∘ ⟨ x ∘ g , n ⟩ - term ∘ ⟨ y ∘ g , n ⟩) 0#
term-diff {Δ} {K} {δ} {x} {y} hx hy hxy g n =
  within-resp (ε-pt g n) (u-pt g n) refl (within-ind ε u base step g n)
  where
  ε u : Δ ×ᶜ N ⇒ C
  ε = (δ ∘ π₁) · at U K
  u = at term x - at term y
  ε-pt : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → ε ∘ ⟨ a , m ⟩ ≈ (δ ∘ a) · U ∘ ⟨ K ∘ a , m ⟩
  ε-pt {E} a m = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₁) (at-pt U K a m)
  u-pt : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ term ∘ ⟨ x ∘ a , m ⟩ - term ∘ ⟨ y ∘ a , m ⟩
  u-pt {E} a m = diff∘ _ _ _ ○ H.+-cong E (at-pt term x a m) (H.-‿cong E (at-pt term y a m))
  base : ∀ {E} (a : E ⇒ Δ) → W (ε ∘ ⟨ a , ℕ.zero ⟩) (u ∘ ⟨ a , ℕ.zero ⟩) 0#
  base {E} a = within-resp (⟺ (ε-pt a ℕ.zero ○ H.*-congˡ E (U-zero _) ○ H.zeroʳ E _))
    (⟺ (u-pt a ℕ.zero ○ H.+-cong E (term-zero _) (H.-‿cong E (term-zero _)) ○ H.-‿inverseʳ E 1#)) refl
    (within-refl ≤-refl)
  step : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → W (ε ∘ ⟨ a , m ⟩) (u ∘ ⟨ a , m ⟩) 0# →
         W (ε ∘ ⟨ a , ℕ.suc m ⟩) (u ∘ ⟨ a , ℕ.suc m ⟩) 0#
  step {E} a m ih = within-resp eqε (diff-step (x ∘ a) (y ∘ a) m ○ ⟺ (u-pt a (ℕ.suc m))) refl
    (within-scale
      (within-resp refl refl (H.+-identityʳ E 0#)
        (within-+ (bound-· (within-resp (ε-pt a m) (u-pt a m) refl ih) (W∘ a hx))
                  (bound-· (to within-0 (within-stable a hxy)) (term-bound hy a m))))
      (<⇒≤ (r-pos m)))
    where
    open RS E
    Ka = K ∘ a
    δa = δ ∘ a
    tK = term ∘ ⟨ Ka , m ⟩
    eqε : 1/[1+ m ] · (Ka · (δa · U ∘ ⟨ Ka , m ⟩) + tK · δa) ≈ ε ∘ ⟨ a , ℕ.suc m ⟩
    eqε = solve 5 (λ R K δ u t → R :* (K :* (δ :* u) :+ t :* δ) := δ :* (R :* (K :* u) :+ R :* t))
            refl 1/[1+ m ] Ka δa (U ∘ ⟨ Ka , m ⟩) tK
        ○ H.*-congˡ E (H.+-congʳ E (H.*-congˡ E (KU Ka m)))
        ○ H.*-congˡ E (solve 3 (λ R I t → R :* (I :* t) :+ R :* t := t :* ((I :+ con (+ 1)) :* R)) refl 1/[1+ m ] (ι ∘ m) tK
                       ○ H.*-congˡ E (H.*-congʳ E (⟺ (ι-suc m)) ○ inv-at m) ○ H.*-identityʳ E tK)
        ○ ⟺ (ε-pt a (ℕ.suc m) ○ H.*-congˡ E (U-suc Ka m))

private
  nonneg∘ : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ {E} (a : E ⇒ Δ) → 0# ≤ K ∘ a
  nonneg∘ p a = ≤-resp-≈ F (∘-0 a) refl (≤-stable a p)

  δ-nonneg : ∀ {δ x y : Δ ⇒ C} → W δ x y → 0# ≤ δ
  δ-nonneg w = within-nonneg (to within-0 w)

  at-psum0 : ∀ (f : C ×ᶜ N ⇒ C) (z : Δ ⇒ C) {E} (a : E ⇒ Δ) → at (psum f) z ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#
  at-psum0 f z a = at-pt (psum f) z a ℕ.zero ○ psum-zero f (z ∘ a)

  at-psumS : ∀ (f : C ×ᶜ N ⇒ C) (z : Δ ⇒ C) {E} (a : E ⇒ Δ) (m : E ⇒ N) →
             at (psum f) z ∘ ⟨ a , ℕ.suc m ⟩ ≈ psum f ∘ ⟨ z ∘ a , m ⟩ + f ∘ ⟨ z ∘ a , m ⟩
  at-psumS f z a m = at-pt (psum f) z a (ℕ.suc m) ○ psum-suc f (z ∘ a) m

  U-nonneg : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) → 0# ≤ U ∘ ⟨ K ∘ g , n ⟩
  U-nonneg {Δ} {K} p g n = ≤-resp-≈ F (∘-0 _) (at-pt U K g n) (≤-ind 0# (at U K) base step g n)
    where
    base : ∀ {E} (a : E ⇒ Δ) → 0# ∘ ⟨ a , ℕ.zero ⟩ ≤ at U K ∘ ⟨ a , ℕ.zero ⟩
    base a = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (at-pt U K a ℕ.zero ○ U-zero _)) ≤-refl
    step : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → 0# ∘ ⟨ a , m ⟩ ≤ at U K ∘ ⟨ a , m ⟩ →
           0# ∘ ⟨ a , ℕ.suc m ⟩ ≤ at U K ∘ ⟨ a , ℕ.suc m ⟩
    step a m _ = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (at-pt U K a (ℕ.suc m) ○ U-suc _ m)) (term-nonneg (nonneg∘ p a) m)

  -- Σ_{i < n+1} U (K, i) = E (K, n)
  psumU : ∀ (K : Δ ⇒ C) (n : Δ ⇒ N) → psum U ∘ ⟨ K , ℕ.suc n ⟩ ≈ expS ∘ ⟨ K , n ⟩
  psumU K n = ⟺ (u-pt K n) ○ ≈-ind u expS base step K n
    where
    u : C ×ᶜ N ⇒ C
    u = psum U ∘ ⟨ π₁ , ℕ.suc π₂ ⟩
    u-pt : ∀ {D} (a : D ⇒ C) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ psum U ∘ ⟨ a , ℕ.suc m ⟩
    u-pt a m = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂))
    base : ∀ {D} (a : D ⇒ C) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ expS ∘ ⟨ a , ℕ.zero ⟩
    base {D} a = u-pt a ℕ.zero ○ psum-suc U a ℕ.zero ○ H.+-cong D (psum-zero U a) (U-zero a)
      ○ H.+-identityʳ D 0# ○ ⟺ (psum-zero term a)
    step : ∀ {D} (a : D ⇒ C) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ expS ∘ ⟨ a , m ⟩ →
           u ∘ ⟨ a , ℕ.suc m ⟩ ≈ expS ∘ ⟨ a , ℕ.suc m ⟩
    step {D} a m ih = u-pt a (ℕ.suc m) ○ psum-suc U a (ℕ.suc m)
      ○ H.+-cong D (⟺ (u-pt a m) ○ ih) (U-suc a m) ○ ⟺ (psum-suc term a m)

  psumU≤ : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) →
           psum U ∘ ⟨ K ∘ g , n ⟩ ≤ expS ∘ ⟨ K ∘ g , n ⟩
  psumU≤ {K = K} p {E} g n = ≤-resp-≈ F (H.+-identityʳ E _) (⟺ (psum-suc U (K ∘ g) n) ○ psumU (K ∘ g) n)
    (+-mono-≤ F (≤-refl {x = psum U ∘ ⟨ K ∘ g , n ⟩}) (U-nonneg p g n))

-- |E (x, n) − E (y, n)| ≤ δ E (K, n)
expS-diff : ∀ {K δ x y : Δ ⇒ C} → W K x 0# → W K y 0# → W δ x y →
            ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) →
            W ((δ ∘ g) · expS ∘ ⟨ K ∘ g , n ⟩) (expS ∘ ⟨ x ∘ g , n ⟩) (expS ∘ ⟨ y ∘ g , n ⟩)
expS-diff {Δ} {K} {δ} {x} {y} hx hy hxy {E} g n =
  from within-0 (within-mono (≤-·-nonneg (psumU≤ (within-nonneg hx) g n) (nonneg∘ (δ-nonneg hxy) g))
    (within-resp (sc-pt (psum U) g n) (d-pt expS g n) refl (dominate xs ys cs ds x0 y0 xS yS cd g n)))
  where
  d-pt : ∀ (f : C ×ᶜ N ⇒ C) {D} (a : D ⇒ Δ) (m : D ⇒ N) →
         (at f x - at f y) ∘ ⟨ a , m ⟩ ≈ f ∘ ⟨ x ∘ a , m ⟩ - f ∘ ⟨ y ∘ a , m ⟩
  d-pt f {D} a m = diff∘ _ _ _ ○ H.+-cong D (at-pt f x a m) (H.-‿cong D (at-pt f y a m))
  sc-pt : ∀ (f : C ×ᶜ N ⇒ C) {D} (a : D ⇒ Δ) (m : D ⇒ N) →
          ((δ ∘ π₁) · at f K) ∘ ⟨ a , m ⟩ ≈ (δ ∘ a) · f ∘ ⟨ K ∘ a , m ⟩
  sc-pt f {D} a m = ∘-· _ _ _ ○ H.*-cong D (pullʳ project₁) (at-pt f K a m)
  xs ys cs ds : Δ ×ᶜ N ⇒ C
  xs = at expS x - at expS y
  ys = (δ ∘ π₁) · at (psum U) K
  cs = at term x - at term y
  ds = (δ ∘ π₁) · at U K
  x0 : ∀ {D} (a : D ⇒ Δ) → xs ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#
  x0 {D} a = diff∘ _ _ _ ○ H.+-cong D (at-psum0 term x a) (H.-‿cong D (at-psum0 term y a)) ○ H.-‿inverseʳ D 0#
  y0 : ∀ {D} (a : D ⇒ Δ) → ys ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#
  y0 {D} a = ∘-· _ _ _ ○ H.*-congˡ D (at-psum0 U K a) ○ H.zeroʳ D _
  xS : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → xs ∘ ⟨ a , ℕ.suc m ⟩ ≈ xs ∘ ⟨ a , m ⟩ + cs ∘ ⟨ a , m ⟩
  xS {D} a m = diff∘ _ _ _ ○ H.+-cong D (at-psumS term x a m) (H.-‿cong D (at-psumS term y a m))
    ○ solve 4 (λ Sx tx Sy ty → (Sx :+ tx) :- (Sy :+ ty) := (Sx :- Sy) :+ (tx :- ty)) refl _ _ _ _
    ○ ⟺ (H.+-cong D (d-pt expS a m) (d-pt term a m))
    where open RS D
  yS : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → ys ∘ ⟨ a , ℕ.suc m ⟩ ≈ ys ∘ ⟨ a , m ⟩ + ds ∘ ⟨ a , m ⟩
  yS {D} a m = ∘-· _ _ _ ○ H.*-cong D (pullʳ project₁) (at-psumS U K a m) ○ H.distribˡ D _ _ _
    ○ ⟺ (H.+-cong D (sc-pt (psum U) a m) (sc-pt U a m))
  cd : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → W (ds ∘ ⟨ a , m ⟩) (cs ∘ ⟨ a , m ⟩) 0#
  cd a m = within-resp (⟺ (sc-pt U a m)) (⟺ (d-pt term a m)) refl (term-diff hx hy hxy a m)

------------------------------------------------------------------------
-- Passing to the limit

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  private
    ex : C ⇒ C
    ex = exp cc arch

    conv : Converges expS ex
    conv = exp-converges cc arch

    conv-at : ∀ (x : Δ ⇒ C) → Converges (expS ∘ (x ⁂ id)) (ex ∘ x)
    conv-at x = limit-stable x conv

    at⁂ : ∀ (x : Δ ⇒ C) {E} (g : E ⇒ Δ) (n : E ⇒ N) → (expS ∘ (x ⁂ id)) ∘ ⟨ g , n ⟩ ≈ expS ∘ ⟨ x ∘ g , n ⟩
    at⁂ x g n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

  -- partial sums at K ≥ 0 are below exp K
  expS≤exp : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ (n : Δ ⇒ N) → expS ∘ ⟨ K , n ⟩ ≤ ex ∘ K
  expS≤exp {Δ} {K} p n = limit-≤ (limit-const (expS ∘ ⟨ K , n ⟩)) (limit-shift n (conv-at K)) le
    where
    le : ∀ {E} (g : E ⇒ Δ) (j : E ⇒ N) →
         ((expS ∘ ⟨ K , n ⟩) ∘ π₁) ∘ ⟨ g , j ⟩ ≤ ((expS ∘ (K ⁂ id)) ∘ ⟨ π₁ , (n ∘ π₁) ℕ.+ π₂ ⟩) ∘ ⟨ g , j ⟩
    le g j = ≤-resp-≈ F (⟺ (pullʳ project₁ ○ pullʳ ⟨⟩∘))
      (⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂)) ○ at⁂ K g _))
      (expS-mono p g (n ∘ g) j)

  -- |exp x| ≤ exp K
  exp-bound : ∀ {K x : Δ ⇒ C} → W K x 0# → W (ex ∘ K) (ex ∘ x) 0#
  exp-bound {Δ} {K} {x} hx = limit-within (conv-at x) (limit-const 0#) λ g n →
    within-resp sym-assoc (⟺ (at⁂ x g n)) (⟺ (pullʳ project₁ ○ ∘-0 g))
      (within-mono (expS≤exp (nonneg∘ (within-nonneg hx) g) n) (expS-bound hx g n))

  -- |exp x − exp y| ≤ δ exp K
  exp-lipschitz : ∀ {K δ x y : Δ ⇒ C} → W K x 0# → W K y 0# → W δ x y → W (δ · ex ∘ K) (ex ∘ x) (ex ∘ y)
  exp-lipschitz {Δ} {K} {δ} {x} {y} hx hy hxy = limit-within (conv-at x) (conv-at y) λ {E} g n →
    within-resp (H.*-congˡ E sym-assoc ○ ⟺ (∘-· _ _ _)) (⟺ (at⁂ x g n)) (⟺ (at⁂ y g n))
      (within-mono (≤-·-nonneg (expS≤exp (nonneg∘ (within-nonneg hx) g) n) (nonneg∘ (δ-nonneg hxy) g))
        (expS-diff hx hy hxy g n))

  exp-continuous : Continuous {Γ} (ex ∘ π₂)
  exp-continuous = lipschitz-cont (ex ∘ π₂) (ex ∘ π₂)
    (λ g hx → within-resp (⟺ (pullʳ project₂)) (⟺ (pullʳ project₂)) refl (exp-bound hx))
    (λ {Δ} g hx hy hxy → within-resp (H.*-congˡ Δ (⟺ (pullʳ project₂))) (⟺ (pullʳ project₂)) (⟺ (pullʳ project₂))
      (exp-lipschitz hx hy hxy))
