{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The lower bound 1 + x ≤ exp x for every x (M14a).
--
-- ExpOrder has it for 0 ≤ x (the partial sum E (x, 2)). For y ≥ 0 write
-- t = t (y, n) = yⁿ/n! and E = E (y, n). Then
--
--   (1 − y) E (y, n) + t (y, n) ≤ 1                       (geo-J)
--
-- by induction on n: it is 1 ≤ 1 at n = 0, and since
--
--   ((1 − y) E (y, n+1) + t (y, n+1)) + t y
--       = ((1 − y) E (y, n) + t (y, n)) + t (y, n+1),
--
-- the step needs only t (y, n+1) = (t y) / (n+1) ≤ t y. Hence
-- (1 − y) E (y, n) ≤ 1 (t ≥ 0), and in the limit (Limits.limit-≤)
--
--   (1 − y) exp y ≤ 1                                      (geo-exp)
--
-- With exp y · exp (− y) = 1 and exp y > 0 this is 1 − y ≤ exp (− y)
-- (1-y≤exp-neg). This is the plan's "exp y ≤ 1/(1 − y)" in a form
-- that needs no division and no hypothesis y < 1: for y ≥ 1 it is
-- trivial and for 0 ≤ y < 1 it is the geometric bound. No bound by the
-- geometric series Σ yⁿ is needed.
--
-- 1+≤exp-all: a refutation of  ex x < 1 + x  splits (cotransitivity,
-- legitimate because ≤ is a negation) at 1: either ex x < 1, so x < 0
-- (exp-reflects-<) and 1-y≤exp-neg at y = − x applies; or 1 < 1 + x,
-- so 0 < x and ExpOrder.1+≤exp applies.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.ExpLower
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0<1′; +-mono-≤; +-cancelʳ-≤; +-cancelˡ-<; neg-pos; ·-monoʳ-<)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (IsArchimedean; IsCauchyComplete)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F using (1/[1+_]; inv-at; r-pos; ≤-stable)
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (0≤-·; ·-monoˡ-≤)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-const; limit-stable; limit-≤)
open import Categories.Object.Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (ι-suc; ι-nonneg)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (psum-zero; psum-suc; ≤-ind)
open import Categories.Object.Reals.Analysis.Exp regular extensive pnno F M
  using (term; term-zero; term-suc; expS; exp; exp-converges)
open import Categories.Object.Reals.Analysis.ExpContinuity regular extensive pnno F M using (term-nonneg)
import Categories.Object.Reals.Analysis.ExpOrder regular extensive pnno F M as EO
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module HP (Γ : Obj) = RingProperties (CommutativeRingᴬ.ring (homRing Γ))
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  -- the sequence n ↦ f (x, n) at a point x of stage Δ
  at : ∀ (f : C ×ᶜ N ⇒ C) (x : Δ ⇒ C) → Δ ×ᶜ N ⇒ C
  at f x = f ∘ ⟨ x ∘ π₁ , π₂ ⟩

  at-pt : ∀ (f : C ×ᶜ N ⇒ C) (x : Δ ⇒ C) {E} (a : E ⇒ Δ) (n : E ⇒ N) →
          at f x ∘ ⟨ a , n ⟩ ≈ f ∘ ⟨ x ∘ a , n ⟩
  at-pt f x a n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂)

  nonneg∘ : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ {E} (a : E ⇒ Δ) → 0# ≤ K ∘ a
  nonneg∘ p a = ≤-resp-≈ F (∘-0 a) refl (≤-stable a p)

  -- a restriction of a refutation: ≤ is ¬ >, at the identity
  refute : ∀ {a b : Γ ⇒ C} → a ≤ b → b < a → IsInitial Γ
  refute {a = a} {b} (mk≤ f) p = f id (<-resp-≈ (⟺ identityʳ) (⟺ identityʳ) p)

  -- 1/(n+1) ≤ 1
  r≤1 : ∀ (n : Γ ⇒ N) → 1/[1+ n ] ≤ 1#
  r≤1 {Γ} n = ≤-resp-≈ F (H.*-identityʳ Γ _) (H.*-comm Γ _ _ ○ inv-at n)
    (·-monoˡ-≤ (<⇒≤ (r-pos n)) (≤-resp-≈ F (H.+-identityˡ Γ 1#) (⟺ (ι-suc n)) (+-mono-≤ F (ι-nonneg n) ≤-refl)))

------------------------------------------------------------------------
-- (1 − y) E (y, n) + t (y, n) ≤ 1

private
  geo-J : ∀ {y : Δ ⇒ C} → 0# ≤ y → ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) →
          (1# - y ∘ g) · expS ∘ ⟨ y ∘ g , n ⟩ + term ∘ ⟨ y ∘ g , n ⟩ ≤ 1#
  geo-J {Δ} {y} p g n =
    ≤-resp-≈ F (u-pt g n) (pullʳ project₁ ○ ∘-1 g) (≤-ind u v base step g n)
    where
    u v : Δ ×ᶜ N ⇒ C
    u = ((1# - y) ∘ π₁) · at expS y + at term y
    v = 1# ∘ π₁

    u-pt : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) →
           u ∘ ⟨ a , m ⟩ ≈ (1# - y ∘ a) · expS ∘ ⟨ y ∘ a , m ⟩ + term ∘ ⟨ y ∘ a , m ⟩
    u-pt {D} a m = ∘-+ _ _ _ ○ H.+-cong D
      (∘-· _ _ _ ○ H.*-cong D (pullʳ project₁ ○ ∘-− _ _ _ ○ H.+-congʳ D (∘-1 a)) (at-pt expS y a m))
      (at-pt term y a m)

    v-pt : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → v ∘ ⟨ a , m ⟩ ≈ 1#
    v-pt a m = pullʳ project₁ ○ ∘-1 a

    base : ∀ {D} (a : D ⇒ Δ) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ v ∘ ⟨ a , ℕ.zero ⟩
    base {D} a = ≤-resp-≈ F
      (⟺ (u-pt a ℕ.zero ○ H.+-cong D (H.*-congˡ D (psum-zero term _) ○ H.zeroʳ D _) (term-zero _)
          ○ H.+-identityˡ D 1#))
      (⟺ (v-pt a ℕ.zero)) ≤-refl

    step : ∀ {D} (a : D ⇒ Δ) (m : D ⇒ N) → u ∘ ⟨ a , m ⟩ ≤ v ∘ ⟨ a , m ⟩ →
           u ∘ ⟨ a , ℕ.suc m ⟩ ≤ v ∘ ⟨ a , ℕ.suc m ⟩
    step {D} a m ih = ≤-resp-≈ F (⟺ (u-pt a (ℕ.suc m))) (⟺ (v-pt a (ℕ.suc m)))
      (+-cancelʳ-≤ F K (≤-resp-≈ F ring refl (+-mono-≤ F ih′ t≤K)))
      where
      open RS D
      Ya S T T′ K : D ⇒ C
      Ya = y ∘ a
      S = expS ∘ ⟨ Ya , m ⟩
      T = term ∘ ⟨ Ya , m ⟩
      T′ = term ∘ ⟨ Ya , ℕ.suc m ⟩
      K = T · Ya

      ih′ : (1# - Ya) · S + T ≤ 1#
      ih′ = ≤-resp-≈ F (u-pt a m) (v-pt a m) ih

      t≤K : T′ ≤ K
      t≤K = ≤-resp-≈ F (⟺ (term-suc Ya m)) (H.*-identityʳ D K)
              (·-monoˡ-≤ (0≤-· (term-nonneg (nonneg∘ p a) m) (nonneg∘ p a)) (r≤1 m))

      ring : (1# - Ya) · S + T + T′ ≈ (1# - Ya) · expS ∘ ⟨ Ya , ℕ.suc m ⟩ + T′ + K
      ring = solve 4 (λ Y S T T′ → ((con (+ 1) :- Y) :* S :+ T) :+ T′
                                  := (((con (+ 1) :- Y) :* (S :+ T) :+ T′) :+ T :* Y))
               refl Ya S T T′
           ○ H.+-congʳ D (H.+-congʳ D (H.*-congˡ D (⟺ (psum-suc term Ya m))))

------------------------------------------------------------------------
-- (1 − y) E (y, n) ≤ 1

  geo-ineq : ∀ {y : Δ ⇒ C} → 0# ≤ y → ∀ {E} (g : E ⇒ Δ) (n : E ⇒ N) →
             (1# - y ∘ g) · expS ∘ ⟨ y ∘ g , n ⟩ ≤ 1#
  geo-ineq {y = y} p {E} g n =
    ≤-trans (≤-resp-≈ F (H.+-identityʳ E _) refl
               (+-mono-≤ F (≤-refl {x = (1# - y ∘ g) · expS ∘ ⟨ y ∘ g , n ⟩}) (term-nonneg (nonneg∘ p g) n)))
            (geo-J p g n)

------------------------------------------------------------------------
-- In the limit

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  private
    ex : C ⇒ C
    ex = exp cc arch

    exp-0 : ∀ {Γ} → ex ∘ 0# {Γ} ≈ 1#
    exp-0 = EO.exp-0 cc arch

    conv-at : ∀ (x : Δ ⇒ C) → Converges (expS ∘ (x ⁂ id)) (ex ∘ x)
    conv-at x = limit-stable x (exp-converges cc arch)

    at⁂ : ∀ (x : Δ ⇒ C) {E} (g : E ⇒ Δ) (n : E ⇒ N) → (expS ∘ (x ⁂ id)) ∘ ⟨ g , n ⟩ ≈ expS ∘ ⟨ x ∘ g , n ⟩
    at⁂ x g n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

  -- (1 − y) exp y ≤ 1
  geo-exp : ∀ {y : Δ ⇒ C} → 0# ≤ y → (1# - y) · ex ∘ y ≤ 1#
  geo-exp {Δ} {y} p = limit-≤ (limit-· (limit-const (1# - y)) (conv-at y)) (limit-const 1#) le
    where
    le : ∀ {E} (g : E ⇒ Δ) (j : E ⇒ N) →
         (((1# - y) ∘ π₁) · (expS ∘ (y ⁂ id))) ∘ ⟨ g , j ⟩ ≤ (1# ∘ π₁) ∘ ⟨ g , j ⟩
    le {E} g j = ≤-resp-≈ F
      (⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ ∘-− _ _ _ ○ H.+-congʳ E (∘-1 g)) (at⁂ y g j)))
      (⟺ (pullʳ project₁ ○ ∘-1 g))
      (geo-ineq p g j)

  -- 1 − y ≤ exp (− y), for 0 ≤ y
  1-y≤exp-neg : ∀ {y : Δ ⇒ C} → 0# ≤ y → 1# - y ≤ ex ∘ (- y)
  1-y≤exp-neg {Δ} {y} p = mk≤ λ {D} g q →
    let Y = y ∘ g
        q₁ : ex ∘ (- Y) < 1# - Y
        q₁ = <-resp-≈ (assoc ○ (refl⟩∘⟨ ∘-- y g)) (∘-− _ _ _ ○ H.+-congʳ D (∘-1 g)) q
        q₂ : ex ∘ (- Y) · ex ∘ Y < (1# - Y) · ex ∘ Y
        q₂ = ·-monoʳ-< F (EO.0<exp cc arch Y) q₁
        1<w : 1# < (1# - Y) · ex ∘ Y
        1<w = <-resp-≈ (H.*-comm D _ _ ○ EO.exp-inv cc arch Y) refl q₂
    in <-irrefl (<-≤-trans 1<w (geo-exp (nonneg∘ p g)))

  -- 1 + x ≤ exp x, for every x
  1+≤exp-all : ∀ (x : Γ ⇒ C) → 1# + x ≤ ex ∘ x
  1+≤exp-all {Γ} x = mk≤ λ {Δ} g r →
    let (c , l , r′) = <-cotrans r 1#
    in initial-glue c (neg-case g c r l) (pos-case g c r′ r)
    where
    -- ex x₁ < 1 + x₁ is refuted as soon as 1 + x₁ ≤ ex x₁
    at-pt′ : ∀ {Δ D} (g : Δ ⇒ Γ) (k : D ⇒ Δ) →
             ((ex ∘ x) ∘ g) ∘ k < ((1# + x) ∘ g) ∘ k →
             ex ∘ (x ∘ (g ∘ k)) < 1# + x ∘ (g ∘ k)
    at-pt′ {D = D} g k = <-resp-≈ (assoc ○ assoc)
      (assoc ○ ∘-+ _ _ _ ○ H.+-congʳ D (∘-1 _))

    neg-case : ∀ {Δ} (g : Δ ⇒ Γ) (c : BinaryCover Δ) →
               (ex ∘ x) ∘ g < (1# + x) ∘ g →
               ((ex ∘ x) ∘ g) ∘ e₁ c < 1# ∘ e₁ c → IsInitial (BinaryCover.Γ₁ c)
    neg-case {Δ} g c r l = refute lo′ (at-pt′ g (e₁ c) (<-stable (e₁ c) r))
      where
      D = BinaryCover.Γ₁ c
      x₁ : D ⇒ C
      x₁ = x ∘ (g ∘ e₁ c)

      x₁<0 : x₁ < 0#
      x₁<0 = EO.exp-reflects-< cc arch (<-resp-≈ refl (⟺ exp-0) (<-resp-≈ (assoc ○ assoc) (∘-1 _) l))

      lo′ : 1# + x₁ ≤ ex ∘ x₁
      lo′ = ≤-resp-≈ F (H.+-congˡ D (HP.-‿involutive D x₁)) (EO.exp-cong cc arch (HP.-‿involutive D x₁))
              (1-y≤exp-neg (<⇒≤ (neg-pos F x₁<0)))

    pos-case : ∀ {Δ} (g : Δ ⇒ Γ) (c : BinaryCover Δ) →
               1# ∘ e₂ c < ((1# + x) ∘ g) ∘ e₂ c →
               (ex ∘ x) ∘ g < (1# + x) ∘ g → IsInitial (BinaryCover.Γ₂ c)
    pos-case {Δ} g c r′ r = refute (EO.1+≤exp cc arch (<⇒≤ 0<x₂)) (at-pt′ g (e₂ c) (<-stable (e₂ c) r))
      where
      D = BinaryCover.Γ₂ c
      x₂ : D ⇒ C
      x₂ = x ∘ (g ∘ e₂ c)

      0<x₂ : 0# < x₂
      0<x₂ = +-cancelˡ-< F 1# (<-resp-≈ (⟺ (H.+-identityʳ D 1#)) refl
               (<-resp-≈ (∘-1 _) (assoc ○ ∘-+ _ _ _ ○ H.+-congʳ D (∘-1 _)) r′))
