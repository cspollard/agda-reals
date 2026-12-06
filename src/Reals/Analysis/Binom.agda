{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Binomial coefficients B (n, k) = (n + k)! / (n! k!) and the estimates
-- behind re-centring a power series (Recentre).
--
--   binom-zeroˡ/ʳ, binom-pascal   B (0, k) = B (n, 0) = 1 and Pascal
--   binom-dom      B (n, k) sⁿ σᵏ ≤ (s + σ)^{n+k} for 0 ≤ s, σ: one term
--                  of the binomial theorem (Binomial.Conv.binomial)
--   dom-core       |c r^{n+k}| ≤ K, |x| ≤ s, |y| ≤ σ, s + σ ≤ q r
--                    ⇒ |B (n, k) c xⁿ yᵏ| ≤ K q^{n+k}
--
-- with small facts about n!, 1/n!, isz and partial sums.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Binom
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0≤-⇒≤; 0<1′; +-mono-≤)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin)
open import Reals.Analysis.Within regular extensive pnno F
  using (ι; 1/[1+_]; inv-at; within-resp; within-mono; ≤-stable)
open import Reals.Analysis.Estimates regular extensive F
  using (bound-·; within-nonneg; 0≤-·; ·-monoʳ-≤; ·-monoˡ-≤)
open import Reals.Analysis.Bridge regular extensive pnno F using (≈-ind; ι-+; ι-nonneg)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-zero; psum-suc; ≤-ind; pow; pow-zero; pow-suc)
open import Reals.Analysis.Sums regular extensive pnno F M
  using (psum-extend; isz; isz-zero; isz-suc)
open import Reals.Analysis.Exp regular extensive pnno F M using (term; term-zero; term-suc)
open import Reals.Analysis.ExpContinuity regular extensive pnno F M using (term-nonneg)
open import Reals.Analysis.Binomial regular extensive pnno F M using (tm; module Conv)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
  using (_^_; fact; ifact; fact-ifact; pow-at; ^-zero; ^-suc; ^-cong; ^-·; ^-one; pow-within)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open OF.OrderedField F

private
  variable
    A Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  0≤1 : 0# {Γ} ≤ 1#
  0≤1 = <⇒≤ (0<1′ F)

  within-self : ∀ {y : Γ ⇒ C} → 0# ≤ y → W y y 0#
  within-self {Γ} {y} p = mkWithin (≤-resp-≈ F (⟺ (minus0 y)) refl (≤-refl {x = y}))
    (0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Γ 0#) y+y (+-mono-≤ F p p)))
    where
    open RS Γ
    y+y : y + y ≈ y - (0# - y)
    y+y = solve 1 (λ y → y :+ y := y :- (con (+ 0) :- y)) refl y

  W-hi : ∀ {s x : Γ ⇒ C} → W s x 0# → x ≤ s
  W-hi {x = x} w = ≤-resp-≈ F (minus0 x) refl (Within.upper w)

------------------------------------------------------------------------
-- n!, 1/n! and xⁿ/n!

private
  fact-at : ∀ (n : Δ ⇒ N) → fact ∘ n ≈ ℕ.primrec {A = ⊤} 1# (π₂ ∘ π₂ · ι ∘ ℕ.suc (π₁ ∘ π₂)) ∘ ⟨ ! , n ⟩
  fact-at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ)

  ifact-at : ∀ (n : Δ ⇒ N) → ifact ∘ n ≈ term ∘ ⟨ 1# , n ⟩
  ifact-at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (∘-1 n) identityˡ)

fact-zero : fact ∘ ℕ.zero {Δ} ≈ 1#
fact-zero = fact-at _ ○ ℕ.primrec-zero ! ○ ∘-1 !

fact-suc : ∀ (n : Δ ⇒ N) → fact ∘ ℕ.suc n ≈ fact ∘ n · ι ∘ ℕ.suc n
fact-suc {Δ} n = fact-at _ ○ ℕ.primrec-suc ! n ○ ∘-· _ _ _
  ○ H.*-cong Δ (pullʳ project₂ ○ project₂ ○ ⟺ (fact-at n))
               (pullʳ (pullʳ (pullʳ project₂ ○ project₁)))

fact-nonneg : ∀ (n : Δ ⇒ N) → 0# ≤ fact ∘ n
fact-nonneg {Δ} n = ≤-resp-≈ F (∘-0 _) (pullʳ project₂) (≤-ind 0# (fact ∘ π₂) base step id n)
  where
  base : ∀ {E} (b : E ⇒ Δ) → 0# ∘ ⟨ b , ℕ.zero ⟩ ≤ (fact ∘ π₂) ∘ ⟨ b , ℕ.zero ⟩
  base b = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (pullʳ project₂ ○ fact-zero)) 0≤1
  step : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → 0# ∘ ⟨ b , m ⟩ ≤ (fact ∘ π₂) ∘ ⟨ b , m ⟩ →
         0# ∘ ⟨ b , ℕ.suc m ⟩ ≤ (fact ∘ π₂) ∘ ⟨ b , ℕ.suc m ⟩
  step b m ih = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (pullʳ project₂ ○ fact-suc m))
    (0≤-· (≤-resp-≈ F (∘-0 _) (pullʳ project₂) ih) (ι-nonneg _))

ifact-zero : ifact ∘ ℕ.zero {Δ} ≈ 1#
ifact-zero = ifact-at _ ○ term-zero 1#

ifact-suc : ∀ (n : Δ ⇒ N) → ifact ∘ ℕ.suc n ≈ ifact ∘ n · 1/[1+ n ]
ifact-suc {Δ} n = ifact-at _ ○ term-suc 1# n ○ H.*-congʳ Δ (H.*-identityʳ Δ _ ○ ⟺ (ifact-at n))

term-pow : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) → term ∘ ⟨ x , n ⟩ ≈ ifact ∘ n · x ^ n
term-pow {Δ} x n = ⟺ (U-at id n ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl))
  ○ ≈-ind U V base step id n ○ V-at id n ○ H.*-congˡ Δ (^-cong n identityʳ)
  where
  U V : Δ ×ᶜ N ⇒ C
  U = term ∘ ⟨ x ∘ π₁ , π₂ ⟩
  V = ifact ∘ π₂ · pow x
  U-at : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → U ∘ ⟨ b , m ⟩ ≈ term ∘ ⟨ x ∘ b , m ⟩
  U-at b m = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂)
  V-at : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → V ∘ ⟨ b , m ⟩ ≈ ifact ∘ m · (x ∘ b) ^ m
  V-at {E} b m = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (pow-at x b m)
  base : ∀ {E} (b : E ⇒ Δ) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = U-at b _ ○ term-zero _ ○ ⟺ (V-at b _ ○ H.*-cong E ifact-zero (^-zero _) ○ H.*-identityʳ E 1#)
  step : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → U ∘ ⟨ b , m ⟩ ≈ V ∘ ⟨ b , m ⟩ →
         U ∘ ⟨ b , ℕ.suc m ⟩ ≈ V ∘ ⟨ b , ℕ.suc m ⟩
  step {E} b m ih = U-at b _ ○ term-suc _ m
    ○ H.*-congʳ E (H.*-congʳ E (⟺ (U-at b m) ○ ih ○ V-at b m))
    ○ solve 4 (λ I P y R → ((I :* P) :* y) :* R := (I :* R) :* (P :* y)) refl _ _ _ _
    ○ ⟺ (V-at b _ ○ H.*-cong E (ifact-suc m) (^-suc _ m))
    where open RS E

-- xⁿ = n! · xⁿ/n!
pow-term : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) → x ^ n ≈ fact ∘ n · term ∘ ⟨ x , n ⟩
pow-term {Δ} x n = ⟺ (H.*-identityˡ Δ _) ○ H.*-congʳ Δ (⟺ (fact-ifact n))
  ○ H.*-assoc Δ _ _ _ ○ H.*-congˡ Δ (⟺ (term-pow x n))

------------------------------------------------------------------------
-- Powers, isz and partial sums

pow-nonneg : ∀ {u : Δ ⇒ C} → 0# ≤ u → (n : Δ ⇒ N) → 0# ≤ u ^ n
pow-nonneg p n = within-nonneg (pow-within (within-self p) n)

pow-mono : ∀ {u v : Δ ⇒ C} → 0# ≤ u → u ≤ v → (n : Δ ⇒ N) → u ^ n ≤ v ^ n
pow-mono 0≤u u≤v n = W-hi (pow-within (within-mono u≤v (within-self 0≤u)) n)

isz-nonneg : ∀ (n : Δ ⇒ N) → 0# ≤ isz ∘ n
isz-nonneg {Δ} n = ≤-resp-≈ F (∘-0 _) (pullʳ project₂) (≤-ind 0# (isz ∘ π₂) base step id n)
  where
  base : ∀ {E} (b : E ⇒ Δ) → 0# ∘ ⟨ b , ℕ.zero ⟩ ≤ (isz ∘ π₂) ∘ ⟨ b , ℕ.zero ⟩
  base b = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (pullʳ project₂ ○ isz-zero)) 0≤1
  step : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → 0# ∘ ⟨ b , m ⟩ ≤ (isz ∘ π₂) ∘ ⟨ b , m ⟩ →
         0# ∘ ⟨ b , ℕ.suc m ⟩ ≤ (isz ∘ π₂) ∘ ⟨ b , ℕ.suc m ⟩
  step b m _ = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (pullʳ project₂ ○ isz-suc m)) ≤-refl

-- isz j · f (j + m) = isz j · f m
isz-collapse : ∀ (f : A ×ᶜ N ⇒ C) (p : Δ ⇒ A) (j m : Δ ⇒ N) →
               isz ∘ j · f ∘ ⟨ p , j ℕ.+ m ⟩ ≈ isz ∘ j · f ∘ ⟨ p , m ⟩
isz-collapse {A} {Δ} f p j m =
  ⟺ (U-at ⟨ p , m ⟩ j ○ H.*-congˡ Δ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.+-cong refl project₂))) ○ ≈-ind U V base step ⟨ p , m ⟩ j ○ V-at ⟨ p , m ⟩ j
  where
  U V : (A ×ᶜ N) ×ᶜ N ⇒ C
  U = isz ∘ π₂ · f ∘ ⟨ π₁ ∘ π₁ , π₂ ℕ.+ π₂ ∘ π₁ ⟩
  V = isz ∘ π₂ · f ∘ π₁
  U-at : ∀ {E} (b : E ⇒ A ×ᶜ N) (i : E ⇒ N) → U ∘ ⟨ b , i ⟩ ≈ isz ∘ i · f ∘ ⟨ π₁ ∘ b , i ℕ.+ π₂ ∘ b ⟩
  U-at {E} b i = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₂)
    (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ (pullʳ project₁))))
  V-at : ∀ {E} (b : E ⇒ A ×ᶜ N) (i : E ⇒ N) → V ∘ ⟨ b , i ⟩ ≈ isz ∘ i · f ∘ b
  V-at {E} b i = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (pullʳ project₁)
  base : ∀ {E} (b : E ⇒ A ×ᶜ N) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = U-at b _ ○ H.*-congˡ E (refl⟩∘⟨ (⟨⟩-cong₂ refl (ℕ.+-identityˡ _) ○ g-η)) ○ ⟺ (V-at b _)
  step : ∀ {E} (b : E ⇒ A ×ᶜ N) (i : E ⇒ N) → U ∘ ⟨ b , i ⟩ ≈ V ∘ ⟨ b , i ⟩ →
         U ∘ ⟨ b , ℕ.suc i ⟩ ≈ V ∘ ⟨ b , ℕ.suc i ⟩
  step {E} b i _ = U-at b _ ○ H.*-congʳ E (isz-suc i) ○ H.zeroˡ E _
    ○ ⟺ (V-at b _ ○ H.*-congʳ E (isz-suc i) ○ H.zeroˡ E _)

-- one term of a nonnegative sum is at most the sum
term≤psum : ∀ (u : A ×ᶜ N ⇒ C) → (∀ {E} (b : E ⇒ A) (i : E ⇒ N) → 0# ≤ u ∘ ⟨ b , i ⟩) →
            ∀ (p : Δ ⇒ A) (i j : Δ ⇒ N) → u ∘ ⟨ p , i ⟩ ≤ psum u ∘ ⟨ p , ℕ.suc i ℕ.+ j ⟩
term≤psum {Δ = Δ} u nn p i j = ≤-trans le (psum-extend u nn p (ℕ.suc i) j)
  where
  z≤ : 0# ≤ psum u ∘ ⟨ p , i ⟩
  z≤ = ≤-resp-≈ F (psum-zero u p) (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-identityˡ i))
         (psum-extend u nn p ℕ.zero i)
  le : u ∘ ⟨ p , i ⟩ ≤ psum u ∘ ⟨ p , ℕ.suc i ⟩
  le = ≤-resp-≈ F (H.+-identityˡ Δ _) (⟺ (psum-suc u p i)) (+-mono-≤ F z≤ ≤-refl)

ifact-nonneg : ∀ (n : Δ ⇒ N) → 0# ≤ ifact ∘ n
ifact-nonneg n = ≤-resp-≈ F refl (⟺ (ifact-at n)) (term-nonneg 0≤1 n)

private
  0≤∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ h
  0≤∘ h p = ≤-resp-≈ F (∘-0 h) refl (≤-stable h p)

  0≤+ : ∀ {x y : Γ ⇒ C} → 0# ≤ x → 0# ≤ y → 0# ≤ x + y
  0≤+ {Γ} p q = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F p q)

-- Σ_{n < M+1−k} = Σ_{n < M−k} + [k ≤ M] f (M − k)
psum-step∸ : ∀ (f : A ×ᶜ N ⇒ C) (p : Δ ⇒ A) (m k : Δ ⇒ N) →
             psum f ∘ ⟨ p , ℕ.suc m ℕ.∸ k ⟩ ≈ psum f ∘ ⟨ p , m ℕ.∸ k ⟩ + isz ∘ (k ℕ.∸ m) · f ∘ ⟨ p , m ℕ.∸ k ⟩
psum-step∸ {A} f = ℕ.by-diag {A = A}
  (λ a x y → psum f ∘ ⟨ a , ℕ.suc x ℕ.∸ y ⟩)
  (λ a x y → psum f ∘ ⟨ a , x ℕ.∸ y ⟩ + isz ∘ (y ℕ.∸ x) · f ∘ ⟨ a , x ℕ.∸ y ⟩)
  (λ a x y → pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (ℕ.∘-suc _ _ ○ ℕ.suc-cong n₁) n₂)))
  (λ {E} a x y → ∘-+ _ _ _ ○ H.+-cong E (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong n₁ n₂)))
     (∘-· _ _ _ ○ H.*-cong E (pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong n₂ n₁))
                             (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong n₁ n₂)))))
  (λ {E} a n d → (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong (⟺ (ℕ.+-sucˡ d n)) refl ○ ℕ.+-∸ (ℕ.suc d) n))
     ○ psum-suc f a d
     ○ ⟺ (H.+-cong E (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-∸ d n))
            (H.*-cong E ((refl⟩∘⟨ ℕ.∸-+ˡ-zero n d) ○ isz-zero) (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-∸ d n))
             ○ H.*-identityˡ E _)))
  (λ {E} a n d → (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong refl (ℕ.+-sucˡ d n) ○ ℕ.suc-∸ n (d ℕ.+ n) ○ ℕ.∸-+ˡ-zero n d))
     ○ ⟺ (H.+-cong E (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-+ˡ-zero n (ℕ.suc d)))
            (H.*-congʳ E ((refl⟩∘⟨ ℕ.+-∸ (ℕ.suc d) n) ○ isz-suc d) ○ H.zeroˡ E _)
          ○ H.+-identityʳ E _))
  where
  n₁ : ∀ {E} {a : E ⇒ A} {x y : E ⇒ N} → (π₁ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ x
  n₁ = pullʳ project₂ ○ project₁
  n₂ : ∀ {E} {a : E ⇒ A} {x y : E ⇒ N} → (π₂ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ y
  n₂ = pullʳ project₂ ○ project₂

------------------------------------------------------------------------
-- Binomial coefficients

-- binom (n, k) = (n + k)! / (n! k!)
binom : N ×ᶜ N ⇒ C
binom = fact ∘ (π₁ ℕ.+ π₂) · ifact ∘ π₁ · ifact ∘ π₂

binom-at : ∀ (n k : Δ ⇒ N) → binom ∘ ⟨ n , k ⟩ ≈ fact ∘ (n ℕ.+ k) · ifact ∘ n · ifact ∘ k
binom-at {Δ} n k = ∘-· _ _ _ ○ H.*-cong Δ (∘-· _ _ _ ○ H.*-cong Δ
  (pullʳ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₁ project₂)) (pullʳ project₁)) (pullʳ project₂)

binom-nonneg : ∀ (n k : Δ ⇒ N) → 0# ≤ binom ∘ ⟨ n , k ⟩
binom-nonneg n k = ≤-resp-≈ F refl (⟺ (binom-at n k))
  (0≤-· (0≤-· (fact-nonneg _) (ifact-nonneg n)) (ifact-nonneg k))

binom-zeroˡ : ∀ (k : Δ ⇒ N) → binom ∘ ⟨ ℕ.zero , k ⟩ ≈ 1#
binom-zeroˡ {Δ} k = binom-at _ k
  ○ H.*-congʳ Δ (H.*-cong Δ (refl⟩∘⟨ ℕ.+-identityˡ k) ifact-zero ○ H.*-identityʳ Δ _)
  ○ fact-ifact k

binom-zeroʳ : ∀ (n : Δ ⇒ N) → binom ∘ ⟨ n , ℕ.zero ⟩ ≈ 1#
binom-zeroʳ {Δ} n = binom-at n _
  ○ H.*-cong Δ (H.*-congʳ Δ (refl⟩∘⟨ ℕ.+-zeroʳ n)) ifact-zero ○ H.*-identityʳ Δ _
  ○ fact-ifact n

binom-pascal : ∀ (n k : Δ ⇒ N) →
  binom ∘ ⟨ ℕ.suc n , ℕ.suc k ⟩ ≈ binom ∘ ⟨ n , ℕ.suc k ⟩ + binom ∘ ⟨ ℕ.suc n , k ⟩
binom-pascal {Δ} n k = binom-at _ _
  ○ H.*-cong Δ (H.*-cong Δ fsum (ifact-suc n)) (ifact-suc k)
  ○ solve 7 (λ Fa I J a u b v → ((Fa :* (I :+ J)) :* (a :* u)) :* (b :* v)
               := ((Fa :* a) :* (b :* v)) :* (I :* u) :+ ((Fa :* (a :* u)) :* b) :* (J :* v))
            refl _ _ _ _ _ _ _
  ○ H.+-cong Δ (H.*-congˡ Δ (inv-at n) ○ H.*-identityʳ Δ _ ○ H.*-congˡ Δ (⟺ (ifact-suc k))
                ○ ⟺ (binom-at n (ℕ.suc k)))
               (H.*-congˡ Δ (inv-at k) ○ H.*-identityʳ Δ _
                ○ H.*-congʳ Δ (H.*-cong Δ (refl⟩∘⟨ snk) (⟺ (ifact-suc n)))
                ○ ⟺ (binom-at (ℕ.suc n) k))
  where
  open RS Δ
  snk : n ℕ.+ ℕ.suc k ≈ ℕ.suc n ℕ.+ k
  snk = ℕ.+-sucʳ n k ○ ⟺ (ℕ.+-sucˡ n k)
  fsum : fact ∘ (ℕ.suc n ℕ.+ ℕ.suc k) ≈ fact ∘ (n ℕ.+ ℕ.suc k) · (ι ∘ ℕ.suc n + ι ∘ ℕ.suc k)
  fsum = (refl⟩∘⟨ ℕ.+-sucˡ n (ℕ.suc k)) ○ fact-suc _
    ○ H.*-congˡ Δ ((refl⟩∘⟨ ⟺ (ℕ.+-sucˡ n (ℕ.suc k))) ○ ι-+ _ _)

-- B (n, k) sⁿ σᵏ ≤ (s + σ)^{n+k}: the term i = k of the binomial theorem
binom-dom : ∀ {s σ : Δ ⇒ C} → 0# ≤ s → 0# ≤ σ → ∀ (n k : Δ ⇒ N) →
            binom ∘ ⟨ n , k ⟩ · s ^ n · σ ^ k ≤ (s + σ) ^ (n ℕ.+ k)
binom-dom {Δ} {s} {σ} 0≤s 0≤σ n k =
  ≤-resp-≈ F (⟺ lhs) (⟺ rhs) (·-monoˡ-≤ (fact-nonneg m) (≤-resp-≈ F cs-val sum-val one-term))
  where
  open Conv σ s
  open RS Δ
  m : Δ ⇒ N
  m = n ℕ.+ k
  nn : ∀ {E} (b : E ⇒ Δ ×ᶜ N) (i : E ⇒ N) → 0# ≤ cs ∘ ⟨ b , i ⟩
  nn b i = ≤-resp-≈ F refl (⟺ (cs-pt b i))
    (0≤-· (term-nonneg (0≤∘ _ 0≤σ) i) (0≤-· (isz-nonneg _) (term-nonneg (0≤∘ _ 0≤s) _)))
  one-term : cs ∘ ⟨ ⟨ id , m ⟩ , k ⟩ ≤ psum cs ∘ ⟨ ⟨ id , m ⟩ , ℕ.suc k ℕ.+ n ⟩
  one-term = term≤psum cs nn ⟨ id , m ⟩ k n
  at-id : ∀ (z : Δ ⇒ C) → z ∘ π₁ ∘ ⟨ id , m ⟩ ≈ z
  at-id z = (refl⟩∘⟨ project₁) ○ identityʳ
  cs-val : cs ∘ ⟨ ⟨ id , m ⟩ , k ⟩ ≈ tm σ k · tm s n
  cs-val = cs-pt _ k ○ H.*-cong Δ (refl⟩∘⟨ ⟨⟩-cong₂ (at-id σ) refl)
    (H.*-cong Δ (refl⟩∘⟨ (ℕ.∸-cong refl project₂ ○ ℕ.∸-+ˡ-zero k n))
                (refl⟩∘⟨ ⟨⟩-cong₂ (at-id s) (ℕ.∸-cong project₂ refl ○ ℕ.+-∸ n k))
     ○ H.*-congʳ Δ isz-zero ○ H.*-identityˡ Δ _)
  sum-val : psum cs ∘ ⟨ ⟨ id , m ⟩ , ℕ.suc k ℕ.+ n ⟩ ≈ tm (σ ∘ id + s ∘ id) m
  sum-val = (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucˡ k n ○ ℕ.suc-cong (ℕ.+-comm k n))) ○ binomial id m
  lhs : binom ∘ ⟨ n , k ⟩ · s ^ n · σ ^ k ≈ fact ∘ m · (tm σ k · tm s n)
  lhs = H.*-congʳ Δ (H.*-congʳ Δ (binom-at n k))
    ○ solve 5 (λ Fm a b S T → (((Fm :* a) :* b) :* S) :* T := Fm :* ((b :* T) :* (a :* S))) refl _ _ _ _ _
    ○ H.*-congˡ Δ (⟺ (H.*-cong Δ (term-pow σ k) (term-pow s n)))
  rhs : (s + σ) ^ m ≈ fact ∘ m · tm (σ ∘ id + s ∘ id) m
  rhs = pow-term (s + σ) m
    ○ H.*-congˡ Δ (refl⟩∘⟨ ⟨⟩-cong₂ (H.+-comm Δ s σ ○ ⟺ (H.+-cong Δ identityʳ identityʳ)) refl)

-- |c r^{n+k}| ≤ K, |x| ≤ s, |y| ≤ σ, s + σ ≤ q r ⇒ |B (n, k) c xⁿ yᵏ| ≤ K q^{n+k}
dom-core : ∀ {K cm r ρ s x σ y q : Δ ⇒ C} (n k : Δ ⇒ N) →
           W K (cm · r ^ (n ℕ.+ k)) 0# → r · ρ ≈ 1# → 0# ≤ ρ → W s x 0# → W σ y 0# → 0# ≤ q →
           s + σ ≤ q · r →
           W (K · q ^ (n ℕ.+ k)) (binom ∘ ⟨ n , k ⟩ · cm · x ^ n · y ^ k) 0#
dom-core {Δ} {K} {cm} {r} {ρ} {s} {x} {σ} {y} {q} n k wK rρ 0≤ρ wx wy 0≤q le =
  within-resp refl eq refl (bound-· wy′ wK)
  where
  open RS Δ
  m : Δ ⇒ N
  m = n ℕ.+ k
  Bn X Z : Δ ⇒ C
  Bn = binom ∘ ⟨ n , k ⟩
  X = Bn · s ^ n · σ ^ k
  Z = Bn · x ^ n · y ^ k
  wZ : W X Z 0#
  wZ = bound-· (pow-within wy k) (bound-· (pow-within wx n) (within-self (binom-nonneg n k)))
  X≤ : X ≤ q ^ m · r ^ m
  X≤ = ≤-trans (binom-dom (within-nonneg wx) (within-nonneg wy) n k)
    (≤-resp-≈ F refl (^-· q r m) (pow-mono (0≤+ (within-nonneg wx) (within-nonneg wy)) le m))
  0≤ρm : 0# ≤ ρ ^ m
  0≤ρm = pow-nonneg 0≤ρ m
  rρm : r ^ m · ρ ^ m ≈ 1#
  rρm = ⟺ (^-· r ρ m) ○ ^-cong m rρ ○ ^-one m
  wy′ : W (q ^ m) (Z · ρ ^ m) 0#
  wy′ = within-mono (≤-resp-≈ F refl (H.*-assoc Δ _ _ _ ○ H.*-congˡ Δ rρm ○ H.*-identityʳ Δ _)
                                   (·-monoʳ-≤ 0≤ρm X≤))
    (bound-· (within-self 0≤ρm) wZ)
  eq : (cm · r ^ m) · (Z · ρ ^ m) ≈ Bn · cm · x ^ n · y ^ k
  eq = solve 6 (λ c R B X Y P → (c :* R) :* (((B :* X) :* Y) :* P) := (((B :* c) :* X) :* Y) :* (R :* P))
         refl cm (r ^ m) Bn (x ^ n) (y ^ k) (ρ ^ m)
     ○ H.*-congˡ Δ rρm ○ H.*-identityʳ Δ _
