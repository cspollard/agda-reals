{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Power series (M10): data, partial sums, convergence on |x| ≤ s < r.
--
-- A power series is a coefficient sequence c : Γ × N ⇒ F. A radius of
-- c is an r > 0 with a bound K such that |cₙ| rⁿ ≤ K for all n
-- (IsRadius): Cauchy–Hadamard in bounded form, with no lim sup.
--
-- The partial sums psumP c ((γ, x), n) = Σ_{i<n} cᵢ xⁱ are Series.psum
-- of pterm c ((γ, x), i) = cᵢ xⁱ, with xⁱ = Series.pow.
--
-- For |x| ≤ s < r the terms are dominated by K qⁿ, q = s/r < 1
-- (ps-dominated), so the comparison test against the geometric series
-- (Series.comparison, geo-cauchy) gives a Cauchy modulus, locally
-- (ps-cauchy), and Cauchy completeness a limit, locally (ps-local).
--
-- The sum is a morphism only on a closed disc: for 0 ≤ s < r, sumOn s
-- is the limit of the partial sums at the clamped point
-- clamp (−s) s x (as Continuity.ContinuousOn). The local limits are
-- unique, so they descend (Descent.limit-descend). At |x| ≤ s it is the
-- sum at x (sumOn-at), and it does not depend on s (sumOn-indep).
--
-- A series is entire (IsEntire) when every r > 0, at every stage, is a
-- radius; then the sum converges everywhere and is a morphism
-- entireSum : Γ × F ⇒ F, with no clamp.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerSeries
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0≤-⇒≤; 0<1′; +-mono-≤; <⇒0<-; inv-pos; ·-monoʳ-<; neg-≤; <+1)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
  using (ι; 1/[1+_]; inv-at; r-pos; ≤-stable; within-resp; within-stable; within-mono; within-0; within⇔dist)
open import Reals.Analysis.Estimates regular extensive F using (bound-·; within-nonneg; sq-bound; 0≤-·; ·-monoʳ-≤)
open import Reals.Analysis.Limits regular extensive pnno F using (Converges; limit-resp; limit-stable; limit-unique)
open import Reals.Analysis.Cauchy regular extensive pnno F using (CauchyModulus; mkCauchy; cauchy; cauchy-converges)
open import Reals.Analysis.Bridge regular extensive pnno F using (≈-ind; ι-suc; r-scale)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-zero; psum-suc; ≤-ind; pow; pow-zero; pow-suc; comparison; geo-cauchy)
open import Reals.Analysis.Sums regular extensive pnno F M using (psum-cong; psum-scale)
open import Reals.Analysis.Descent regular extensive pnno F using (limit-descend)
open import Reals.Analysis.Continuity regular extensive pnno F M using (clamp; clamp-id; clamp-lo; clamp-hi)
open import Reals.Analysis.Exp regular extensive pnno F M using (term; term-zero; term-suc)
open Lattice.Lattice regular extensive F M using (∣_∣; ∘-∣∣; ∣∣-cong)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂; η)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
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
-- Small helpers

private
  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  0≤1 : 0# {Γ} ≤ 1#
  0≤1 = <⇒≤ (0<1′ F)

  0≤∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ h
  0≤∘ h p = ≤-resp-≈ F (∘-0 h) refl (≤-stable h p)

  0<∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# < x → 0# < x ∘ h
  0<∘ h p = <-resp-≈ (∘-0 h) refl (<-stable h p)

  -- |y| ≤ y for 0 ≤ y
  within-self : ∀ {y : Γ ⇒ C} → 0# ≤ y → W y y 0#
  within-self {Γ} {y} p = mkWithin (≤-resp-≈ F (⟺ (minus0 y)) refl (≤-refl {x = y}))
    (0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Γ 0#) y+y (+-mono-≤ F p p)))
    where
    open RS Γ
    y+y : y + y ≈ y - (0# - y)
    y+y = solve 1 (λ y → y :+ y := y :- (con (+ 0) :- y)) refl y

  W∘ : ∀ {K x : Γ ⇒ C} (g : Δ ⇒ Γ) → W K x 0# → W (K ∘ g) (x ∘ g) 0#
  W∘ g w = within-resp refl refl (∘-0 g) (within-stable g w)

  W-hi : ∀ {s x : Γ ⇒ C} → W s x 0# → x ≤ s
  W-hi {x = x} w = ≤-resp-≈ F (minus0 x) refl (Within.upper w)

  W-lo : ∀ {s x : Γ ⇒ C} → W s x 0# → - s ≤ x
  W-lo {Γ} {x = x} w = ≤-resp-≈ F refl (solve 1 (λ x → :- (con (+ 0) :- x) := x) refl x) (neg-≤ F (Within.lower w))
    where open RS Γ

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

  ⁂-at : ∀ {A B Y} (f : B ×ᶜ N ⇒ Y) (p : A ⇒ B) (b : Δ ⇒ A) (n : Δ ⇒ N) →
         (f ∘ (p ⁂ id)) ∘ ⟨ b , n ⟩ ≈ f ∘ ⟨ p ∘ b , n ⟩
  ⁂-at f p b n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

  -- equality of sequences from equality at every point
  ext : ∀ {A Y} {u v : A ×ᶜ N ⇒ Y} → (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩) → u ≈ v
  ext p = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ p π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ

------------------------------------------------------------------------
-- Powers at a stage, terms and partial sums

infixr 8 _^_

-- xⁿ
_^_ : (x : Δ ⇒ C) (n : Δ ⇒ N) → Δ ⇒ C
x ^ n = pow x ∘ ⟨ id , n ⟩

-- pterm c ((γ, x), n) = cₙ xⁿ
pterm : (c : Γ ×ᶜ N ⇒ C) → (Γ ×ᶜ C) ×ᶜ N ⇒ C
pterm c = c ∘ (π₁ ⁂ id) · pow π₂

-- psumP c ((γ, x), n) = Σ_{i<n} cᵢ xⁱ
psumP : (c : Γ ×ᶜ N ⇒ C) → (Γ ×ᶜ C) ×ᶜ N ⇒ C
psumP c = psum (pterm c)

-- Naturality and algebra of powers
pow-at : ∀ (q : Γ ⇒ C) (g : Δ ⇒ Γ) (n : Δ ⇒ N) → pow q ∘ ⟨ g , n ⟩ ≈ (q ∘ g) ^ n
pow-at {Γ} {Δ} q g n =
  ⟺ (⁂-at (pow q) g id n ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)) ○ ≈-ind U V base step id n
  where
  U V : Δ ×ᶜ N ⇒ C
  U = pow q ∘ (g ⁂ id)
  V = pow (q ∘ g)
  base : ∀ {E} (b : E ⇒ Δ) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base b = ⁂-at _ g b _ ○ pow-zero q _ ○ ⟺ (pow-zero (q ∘ g) b)
  step : ∀ {E} (b : E ⇒ Δ) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≈ V ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = ⁂-at _ g b _ ○ pow-suc q _ n
    ○ H.*-cong E (⟺ (⁂-at _ g b n) ○ ih) sym-assoc ○ ⟺ (pow-suc (q ∘ g) b n)

^-zero : ∀ (x : Δ ⇒ C) → x ^ ℕ.zero ≈ 1#
^-zero x = pow-zero x id

^-suc : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) → x ^ ℕ.suc n ≈ x ^ n · x
^-suc {Δ} x n = pow-suc x id n ○ H.*-congˡ Δ identityʳ

^-∘ : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) {E} (h : E ⇒ Δ) → (x ^ n) ∘ h ≈ (x ∘ h) ^ (n ∘ h)
^-∘ x n h = assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ refl)) ○ pow-at x h (n ∘ h)

-- the same at every point, for two sequences of powers
private
  pow-ind : ∀ {A} (u v : A ×ᶜ N ⇒ C) (x y : A ⇒ C) →
            (∀ {E} (b : E ⇒ A) (n : E ⇒ N) → u ∘ ⟨ b , ℕ.suc n ⟩ ≈ u ∘ ⟨ b , n ⟩ · x ∘ b) →
            (∀ {E} (b : E ⇒ A) (n : E ⇒ N) → v ∘ ⟨ b , ℕ.suc n ⟩ ≈ v ∘ ⟨ b , n ⟩ · y ∘ b) →
            (∀ {E} (b : E ⇒ A) → u ∘ ⟨ b , ℕ.zero ⟩ ≈ v ∘ ⟨ b , ℕ.zero ⟩) → x ≈ y →
            ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → u ∘ ⟨ b , n ⟩ ≈ v ∘ ⟨ b , n ⟩
  pow-ind u v x y us vs z x≈y = ≈-ind u v z
    (λ {E} b n ih → us b n ○ H.*-cong E ih (x≈y ⟩∘⟨refl) ○ ⟺ (vs b n))

^-cong : ∀ {x y : Δ ⇒ C} (n : Δ ⇒ N) → x ≈ y → x ^ n ≈ y ^ n
^-cong {x = x} {y} n x≈y =
  pow-ind (pow x) (pow y) x y (pow-suc x) (pow-suc y) (λ b → pow-zero x b ○ ⟺ (pow-zero y b)) x≈y id n

^-one : ∀ (n : Δ ⇒ N) → 1# ^ n ≈ 1#
^-one {Δ} n = pow-ind (pow 1#) 1# 1# 1# (pow-suc 1#)
  (λ {E} b n → ∘-1 _ ○ ⟺ (H.*-identityʳ E 1#) ○ ⟺ (H.*-cong E (∘-1 _) (∘-1 b)))
  (λ b → pow-zero 1# b ○ ⟺ (∘-1 _)) refl id n ○ ∘-1 _

^-· : ∀ (x y : Δ ⇒ C) (n : Δ ⇒ N) → (x · y) ^ n ≈ x ^ n · y ^ n
^-· {Δ} x y n = pow-ind (pow (x · y)) (pow x · pow y) (x · y) (x · y) (pow-suc (x · y)) vs
  (λ {E} b → pow-zero _ b ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (pow-zero x b) (pow-zero y b) ○ H.*-identityʳ E 1#))
  refl id n ○ ∘-· _ _ _
  where
  vs : ∀ {E} (b : E ⇒ Δ) (n : E ⇒ N) →
       (pow x · pow y) ∘ ⟨ b , ℕ.suc n ⟩ ≈ (pow x · pow y) ∘ ⟨ b , n ⟩ · (x · y) ∘ b
  vs {E} b n = ∘-· _ _ _ ○ H.*-cong E (pow-suc x b n) (pow-suc y b n)
    ○ solve 4 (λ P Q a c → (P :* a) :* (Q :* c) := (P :* Q) :* (a :* c)) refl _ _ _ _
    ○ ⟺ (H.*-cong E (∘-· _ _ _) (∘-· x y b))
    where open RS E

-- |xⁿ| ≤ sⁿ for |x| ≤ s
pow-within : ∀ {s x : Δ ⇒ C} → W s x 0# → (n : Δ ⇒ N) → W (s ^ n) (x ^ n) 0#
pow-within {Δ} {s} {x} hx n = within-ind (pow s) (pow x) base step id n
  where
  base : ∀ {E} (b : E ⇒ Δ) → W (pow s ∘ ⟨ b , ℕ.zero ⟩) (pow x ∘ ⟨ b , ℕ.zero ⟩) 0#
  base b = within-resp (⟺ (pow-zero s b)) (⟺ (pow-zero x b)) refl (within-self 0≤1)
  step : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → W (pow s ∘ ⟨ b , m ⟩) (pow x ∘ ⟨ b , m ⟩) 0# →
         W (pow s ∘ ⟨ b , ℕ.suc m ⟩) (pow x ∘ ⟨ b , ℕ.suc m ⟩) 0#
  step b m ih = within-resp (⟺ (pow-suc s b m)) (⟺ (pow-suc x b m)) refl (bound-· (W∘ b hx) ih)

pterm-at : ∀ (c : Γ ×ᶜ N ⇒ C) (g : Δ ⇒ Γ) (x : Δ ⇒ C) (n : Δ ⇒ N) →
           pterm c ∘ ⟨ ⟨ g , x ⟩ , n ⟩ ≈ c ∘ ⟨ g , n ⟩ · x ^ n
pterm-at {Δ = Δ} c g x n = ∘-· _ _ _
  ○ H.*-cong Δ (⁂-at c π₁ ⟨ g , x ⟩ n ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ refl))
               (pow-at π₂ ⟨ g , x ⟩ n ○ ^-cong n project₂)

-- n! and 1/n!
fact : N ⇒ C
fact = ℕ.primrec {A = ⊤} 1# (π₂ ∘ π₂ · ι ∘ ℕ.suc (π₁ ∘ π₂)) ∘ ⟨ ! , id ⟩

ifact : N ⇒ C
ifact = term ∘ ⟨ 1# , id ⟩

private
  fact-at : ∀ (n : Δ ⇒ N) → fact ∘ n ≈ ℕ.primrec {A = ⊤} 1# (π₂ ∘ π₂ · ι ∘ ℕ.suc (π₁ ∘ π₂)) ∘ ⟨ ! , n ⟩
  fact-at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (Terminal.!-unique (Cartesian.terminal cartesian) _)) identityˡ)

  fact-zero : fact ∘ ℕ.zero {Δ} ≈ 1#
  fact-zero = fact-at _ ○ ℕ.primrec-zero ! ○ ∘-1 !

  fact-suc : ∀ (n : Δ ⇒ N) → fact ∘ ℕ.suc n ≈ fact ∘ n · ι ∘ ℕ.suc n
  fact-suc {Δ} n = fact-at _ ○ ℕ.primrec-suc ! n ○ ∘-· _ _ _
    ○ H.*-cong Δ (pullʳ project₂ ○ project₂ ○ ⟺ (fact-at n))
                 (pullʳ (pullʳ (pullʳ project₂ ○ project₁)))

  ifact-at : ∀ (n : Δ ⇒ N) → ifact ∘ n ≈ term ∘ ⟨ 1# , n ⟩
  ifact-at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (∘-1 n) identityˡ)

fact-ifact : ∀ (n : Δ ⇒ N) → fact ∘ n · ifact ∘ n ≈ 1#
fact-ifact {Δ} n = ⟺ (∘-· fact ifact n) ○ ⟺ (pullʳ project₂)
  ○ ≈-ind {A = Δ} ((fact · ifact) ∘ π₂) 1# base step id n ○ ∘-1 _
  where
  U = (fact · ifact) ∘ π₂
  at : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → U ∘ ⟨ b , m ⟩ ≈ fact ∘ m · term ∘ ⟨ 1# , m ⟩
  at {E} b m = pullʳ project₂ ○ ∘-· _ _ _ ○ H.*-congˡ E (ifact-at m)
  base : ∀ {E} (b : E ⇒ Δ) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ 1# ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = at b _ ○ H.*-cong E fact-zero (term-zero 1#) ○ H.*-identityʳ E 1# ○ ⟺ (∘-1 _)
  step : ∀ {E} (b : E ⇒ Δ) (m : E ⇒ N) → U ∘ ⟨ b , m ⟩ ≈ 1# ∘ ⟨ b , m ⟩ →
         U ∘ ⟨ b , ℕ.suc m ⟩ ≈ 1# ∘ ⟨ b , ℕ.suc m ⟩
  step {E} b m ih = at b _ ○ H.*-cong E (fact-suc m) (term-suc 1# m)
    ○ solve 4 (λ f t I R → (f :* I) :* ((t :* con (+ 1)) :* R) := (f :* t) :* (I :* R)) refl _ _ _ _
    ○ H.*-cong E (⟺ (at b m) ○ ih ○ ∘-1 _) (inv-at m) ○ H.*-identityʳ E 1# ○ ⟺ (∘-1 _)
    where open RS E

-- The partial sums at a point x of a stage g, as a sequence over Δ.
At : (c : Γ ×ᶜ N ⇒ C) (g : Δ ⇒ Γ) (x : Δ ⇒ C) → Δ ×ᶜ N ⇒ C
At c g x = psumP c ∘ (⟨ g , x ⟩ ⁂ id)

private
  At-∘ : ∀ (c : Γ ×ᶜ N ⇒ C) (g : Δ ⇒ Γ) (x : Δ ⇒ C) {E} (h : E ⇒ Δ) →
         At c g x ∘ (h ⁂ id) ≈ At c (g ∘ h) (x ∘ h)
  At-∘ c g x h = assoc ○ (refl⟩∘⟨ (⁂∘⁂ ○ ⁂-cong₂ ⟨⟩∘ identity²))

  At-cong : ∀ (c : Γ ×ᶜ N ⇒ C) {g g′ : Δ ⇒ Γ} {x x′ : Δ ⇒ C} → g ≈ g′ → x ≈ x′ → At c g x ≈ At c g′ x′
  At-cong c p q = refl⟩∘⟨ ⁂-cong₂ (⟨⟩-cong₂ p q) refl

------------------------------------------------------------------------
-- Radii

record IsRadius {Γ} (c : Γ ×ᶜ N ⇒ C) (r : Γ ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkRadius
  field
    radius-pos : 0# < r
    bound      : Γ ⇒ C
    bounded    : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (bound ∘ g) (c ∘ ⟨ g , n ⟩ · (r ∘ g) ^ n) 0#

open IsRadius public

radius-stable : ∀ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (h : Δ ⇒ Γ) →
                IsRadius c r → IsRadius (c ∘ (h ⁂ id)) (r ∘ h)
radius-stable {c = c} h R = mkRadius (0<∘ h (radius-pos R)) (bound R ∘ h) λ {D} g n →
  within-resp sym-assoc (H.*-cong D (⟺ (⁂-at c h g n)) (^-cong n sym-assoc)) refl (bounded R (h ∘ g) n)

private
  -- |c (r y)ⁿ| ≤ K tⁿ from |c rⁿ| ≤ K and |y| ≤ t
  dom-lemma : ∀ {K c r y t : Δ ⇒ C} (n : Δ ⇒ N) → W K (c · r ^ n) 0# → W t y 0# →
              W (K · t ^ n) (c · (r · y) ^ n) 0#
  dom-lemma {Δ} {c = c} {r} {y} n wK wt =
    within-resp refl (H.*-assoc Δ _ _ _ ○ H.*-congˡ Δ (⟺ (^-· r y n))) refl (bound-· (pow-within wt n) wK)

  -- an inverse of a radius
  rinv : ∀ {r : Γ ⇒ C} → 0# < r → Σ[ ρ ∈ Γ ⇒ C ] r · ρ ≈ 1#
  rinv 0<r = inverse (#-inr 0<r)

  ·∘-inv : ∀ {r ρ : Γ ⇒ C} → r · ρ ≈ 1# → (g : Δ ⇒ Γ) → r ∘ g · ρ ∘ g ≈ 1#
  ·∘-inv {r = r} {ρ} eq g = ⟺ (∘-· r ρ g) ○ (eq ⟩∘⟨refl) ○ ∘-1 g

-- A smaller positive radius is a radius, with the same bound.
radius-mono : ∀ {c : Γ ×ᶜ N ⇒ C} {r r′ : Γ ⇒ C} → 0# < r′ → r′ ≤ r → IsRadius c r → IsRadius c r′
radius-mono {Γ} {c} {r} {r′} 0<r′ r′≤r R = mkRadius 0<r′ (bound R) λ {D} g n →
  within-resp (H.*-congˡ D (^-cong n (∘-1 g) ○ ^-one n) ○ H.*-identityʳ D _)
              (H.*-congˡ D (^-cong n (⟺ (∘-· r y g) ○ (ry ⟩∘⟨refl))))
              refl
    (dom-lemma n (bounded R g n) (W∘ g wy))
  where
  ρ = proj₁ (rinv (radius-pos R))
  rρ = proj₂ (rinv (radius-pos R))
  y = r′ · ρ
  0≤ρ : 0# ≤ ρ
  0≤ρ = <⇒≤ (inv-pos F (radius-pos R) rρ)
  wy : W 1# y 0#
  wy = within-mono (≤-resp-≈ F refl rρ (·-monoʳ-≤ 0≤ρ r′≤r)) (within-self (0≤-· (<⇒≤ 0<r′) 0≤ρ))
  ry : r · y ≈ r′
  ry = solve 3 (λ r r′ ρ → r :* (r′ :* ρ) := r′ :* (r :* ρ)) refl r r′ ρ ○ H.*-congˡ Γ rρ ○ H.*-identityʳ Γ r′
    where open RS Γ

radius-resp : ∀ {c c′ : Γ ×ᶜ N ⇒ C} {r r′ : Γ ⇒ C} → c ≈ c′ → r ≈ r′ → IsRadius c r → IsRadius c′ r′
radius-resp c≈c′ r≈r′ R = mkRadius (<-resp-≈ refl r≈r′ (radius-pos R)) (bound R) λ {D} g n →
  within-resp refl (H.*-cong D (c≈c′ ⟩∘⟨refl) (^-cong n (r≈r′ ⟩∘⟨refl))) refl (bounded R g n)

------------------------------------------------------------------------
-- Cauchy moduli: pointwise transport, restriction and scaling

private
  cauchy-resp : ∀ {x y : Γ ×ᶜ N ⇒ C} {μ : Γ ×ᶜ N ⇒ N} →
                (∀ {E} (e : E ⇒ Γ) (n : E ⇒ N) → x ∘ ⟨ e , n ⟩ ≈ y ∘ ⟨ e , n ⟩) →
                CauchyModulus x μ → CauchyModulus y μ
  cauchy-resp eq cm = mkCauchy λ e k i j → within-resp refl (eq e _) (eq e _) (cauchy cm e k i j)

  cauchy-stable : ∀ {x : Γ ×ᶜ N ⇒ C} {μ : Γ ×ᶜ N ⇒ N} (h : Δ ⇒ Γ) →
                  CauchyModulus x μ → CauchyModulus (x ∘ (h ⁂ id)) (μ ∘ (h ⁂ id))
  cauchy-stable {x = x} {μ} h cm = mkCauchy λ e k i j →
    within-resp refl (pt e k i) (pt e k j) (cauchy cm (h ∘ e) k i j)
    where
    pt : ∀ {E} (e : E ⇒ _) (k i : E ⇒ N) →
         x ∘ ⟨ h ∘ e , μ ∘ ⟨ h ∘ e , k ⟩ ℕ.+ i ⟩ ≈ (x ∘ (h ⁂ id)) ∘ ⟨ e , (μ ∘ (h ⁂ id)) ∘ ⟨ e , k ⟩ ℕ.+ i ⟩
    pt e k i = ⟺ (⁂-at x h e _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⁂-at μ h e k) refl)))

  -- K ≤ P + 1: a Cauchy modulus of x gives one of K x
  cauchy-scale : ∀ {x : Γ ×ᶜ N ⇒ C} {μ : Γ ×ᶜ N ⇒ N} (K : Γ ⇒ C) (P : Γ ⇒ N) →
                 0# ≤ K → K ≤ ι ∘ ℕ.suc P → CauchyModulus x μ →
                 CauchyModulus ((K ∘ π₁) · x) (μ ∘ ⟨ π₁ , ((P ∘ π₁) ℕ.· ℕ.suc π₂) ℕ.+ π₂ ⟩)
  cauchy-scale {Γ} {x} {μ} K P 0≤K K≤P cm = mkCauchy λ {D} e k i j →
    from within-0 (within-resp refl (eqd e k i j) refl
      (within-mono (≤-resp-≈ F (H.*-comm D _ _) refl (r-scale (P ∘ e) k (≤-resp-≈ F refl (P-at e) (≤-stable e K≤P))))
        (bound-· (to within-0 (cauchy cm e (k′ e k) i j)) (within-self (0≤∘ e 0≤K)))))
    where
    k′ : ∀ {D} (e : D ⇒ Γ) (k : D ⇒ N) → D ⇒ N
    k′ e k = ((P ∘ e) ℕ.· ℕ.suc k) ℕ.+ k
    P-at : ∀ {D} (e : D ⇒ Γ) → (ι ∘ ℕ.suc P) ∘ e ≈ ι ∘ ℕ.suc (P ∘ e)
    P-at e = assoc ○ (refl⟩∘⟨ assoc)
    μ′ = μ ∘ ⟨ π₁ , ((P ∘ π₁) ℕ.· ℕ.suc π₂) ℕ.+ π₂ ⟩
    μ-at : ∀ {D} (e : D ⇒ Γ) (k : D ⇒ N) → μ′ ∘ ⟨ e , k ⟩ ≈ μ ∘ ⟨ e , k′ e k ⟩
    μ-at e k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁
      (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-· _ _ _ ○ ℕ.·-cong (pullʳ project₁) (assoc ○ (refl⟩∘⟨ project₂))) project₂))
    sc : ∀ {D} (e : D ⇒ Γ) (m : D ⇒ N) → ((K ∘ π₁) · x) ∘ ⟨ e , m ⟩ ≈ K ∘ e · x ∘ ⟨ e , m ⟩
    sc {D} e m = ∘-· _ _ _ ○ H.*-congʳ D (pullʳ project₁)
    eqd : ∀ {D} (e : D ⇒ Γ) (k i j : D ⇒ N) →
          K ∘ e · (x ∘ ⟨ e , μ ∘ ⟨ e , k′ e k ⟩ ℕ.+ i ⟩ - x ∘ ⟨ e , μ ∘ ⟨ e , k′ e k ⟩ ℕ.+ j ⟩) ≈
          ((K ∘ π₁) · x) ∘ ⟨ e , μ′ ∘ ⟨ e , k ⟩ ℕ.+ i ⟩ - ((K ∘ π₁) · x) ∘ ⟨ e , μ′ ∘ ⟨ e , k ⟩ ℕ.+ j ⟩
    eqd {D} e k i j = solve 3 (λ K a b → K :* (a :- b) := K :* a :- K :* b) refl _ _ _
      ○ H.+-cong D (⟺ (sc e _) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (μ-at e k)) refl)))
                   (H.-‿cong D (⟺ (sc e _) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (μ-at e k)) refl))))
      where open RS D

  -- psum of a sequence restricted is the psum of the restriction
  psum-⁂ : ∀ {A B} (u : B ×ᶜ N ⇒ C) (h : A ⇒ B) {E} (e : E ⇒ A) (n : E ⇒ N) →
           (psum u ∘ (h ⁂ id)) ∘ ⟨ e , n ⟩ ≈ psum (u ∘ (h ⁂ id)) ∘ ⟨ e , n ⟩
  psum-⁂ u h e n = ⁂-at _ h e n ○ psum-cong u (u ∘ (h ⁂ id)) (h ∘ e) e
    (λ e′ i → (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl) ○ ⟺ (⁂-at u h (e ∘ e′) i)) n

  psum-pow-at : ∀ (q : Γ ⇒ C) (h : Δ ⇒ Γ) {E} (e : E ⇒ Δ) (n : E ⇒ N) →
                psum (pow q) ∘ ⟨ h ∘ e , n ⟩ ≈ psum (pow (q ∘ h)) ∘ ⟨ e , n ⟩
  psum-pow-at q h e n = psum-cong (pow q) (pow (q ∘ h)) (h ∘ e) e
    (λ e′ i → pow-at q ((h ∘ e) ∘ e′) i ○ ^-cong i ((refl⟩∘⟨ assoc) ○ sym-assoc) ○ ⟺ (pow-at (q ∘ h) (e ∘ e′) i)) n

------------------------------------------------------------------------
-- Convergence inside the radius

module _ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r) where

  private
    K = bound R
    ρ = proj₁ (rinv (radius-pos R))
    rρ = proj₂ (rinv (radius-pos R))
    0<ρ : 0# < ρ
    0<ρ = inv-pos F (radius-pos R) rρ
    0≤K : 0# ≤ K
    0≤K = ≤-resp-≈ F refl identityʳ (within-nonneg (bounded R id ℕ.zero))

  -- |cₙ xⁿ| ≤ K qⁿ for |x| ≤ s and q r = s
  ps-dominated : ∀ (g : Δ ⇒ Γ) {s q x : Δ ⇒ C} → q · r ∘ g ≈ s → W s x 0# → (n : Δ ⇒ N) →
                 W (bound R ∘ g · q ^ n) (c ∘ ⟨ g , n ⟩ · x ^ n) 0#
  ps-dominated {Δ} g {s} {q} {x} qr hx n =
    within-resp refl (H.*-congˡ Δ (^-cong n (solve 3 (λ R x P → R :* (x :* P) := x :* (R :* P)) refl _ _ _
                                             ○ H.*-congˡ Δ (·∘-inv rρ g) ○ H.*-identityʳ Δ x)))
                refl
      (dom-lemma n (bounded R g n) (within-resp eqq (H.*-comm Δ _ _) refl
        (bound-· hx (within-self (0≤∘ g (<⇒≤ 0<ρ))))))
    where
    open RS Δ
    eqq : ρ ∘ g · s ≈ q
    eqq = H.*-congˡ Δ (⟺ qr) ○ solve 3 (λ P q R → P :* (q :* R) := q :* (R :* P)) refl _ _ _
        ○ H.*-congˡ Δ (·∘-inv rρ g) ○ H.*-identityʳ Δ q

  private
    -- the comparison test at a stage, given the geometric modulus and P ≥ K
    core : ∀ (h : Δ ⇒ Γ) {s q x : Δ ⇒ C} → q · r ∘ h ≈ s → W s x 0# → 0# ≤ q →
           ∀ (P : Δ ⇒ N) → K ∘ h ≤ ι ∘ ℕ.suc P →
           ∀ {μ : Δ ×ᶜ N ⇒ N} → CauchyModulus (psum (pow q)) μ →
           Σ[ ν ∈ Δ ×ᶜ N ⇒ N ] CauchyModulus (At c h x) ν
    core {Δ} h {s} {q} {x} qr hx 0≤q P K≤P {μ} cm =
      _ , cauchy-resp (λ e n → ⟺ (psum-⁂ (pterm c) ⟨ h , x ⟩ e n))
            (comparison {a = a} {b = b} dom
              (cauchy-resp (λ {E} e n → ∘-· _ _ _ ○ H.*-congʳ E (pullʳ project₁) ○ ⟺ (psum-scale (K ∘ h) (pow q) e n))
                (cauchy-scale (K ∘ h) P (0≤∘ h 0≤K) K≤P cm)))
      where
      a b : Δ ×ᶜ N ⇒ C
      a = pterm c ∘ (⟨ h , x ⟩ ⁂ id)
      b = ((K ∘ h) ∘ π₁) · pow q
      dom : ∀ {E} (e : E ⇒ Δ) (n : E ⇒ N) → W (b ∘ ⟨ e , n ⟩) (a ∘ ⟨ e , n ⟩) 0#
      dom {E} e n = within-resp
        (H.*-cong E (⟺ (pullʳ project₁ ○ assoc)) (⟺ (pow-at q e n)) ○ ⟺ (∘-· _ _ _))
        (⟺ (⁂-at _ ⟨ h , x ⟩ e n ○ (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ pterm-at c (h ∘ e) (x ∘ e) n))
        refl
        (ps-dominated (h ∘ e) qr′ (W∘ e hx) n)
        where
        qr′ : q ∘ e · r ∘ (h ∘ e) ≈ s ∘ e
        qr′ = H.*-congˡ E sym-assoc ○ ⟺ (∘-· q (r ∘ h) e) ○ (qr ⟩∘⟨refl)

  ps-cauchy : IsArchimedean F → ∀ (g : Δ ⇒ Γ) {s x : Δ ⇒ C} → W s x 0# → s < r ∘ g →
              Locally (λ {E} (k : E ⇒ Δ) → Σ[ μ ∈ E ×ᶜ N ⇒ N ] CauchyModulus (At c (g ∘ k) (x ∘ k)) μ)
  ps-cauchy {Δ} arch g {s} {x} hx s<r =
    geo-cauchy q 0≤q q<1 (proj₂ τ) arch >>=ᴸ λ k₁ (μ , cm) →
    mapᴸ (λ k₂ (P , K<P) →
           core (g ∘ (k₁ ∘ k₂)) (qr (k₁ ∘ k₂)) (W∘ (k₁ ∘ k₂) hx) (0≤∘ (k₁ ∘ k₂) 0≤q) P
                (≤-trans (≤-resp-≈ F (assoc ○ assoc) refl (<⇒≤ K<P))
                         (≤-resp-≈ F (H.+-identityʳ _ _) (⟺ (ι-suc P)) (+-mono-≤ F ≤-refl 0≤1)))
                (cauchy-resp (λ e n → ⁂-at _ k₂ e n ○ ⁂-at _ k₁ (k₂ ∘ e) n ○ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl)
                                     ○ psum-pow-at q (k₁ ∘ k₂) e n)
                             (cauchy-stable k₂ cm)))
      (IsArchimedean.archimedean arch ((K ∘ g) ∘ k₁))
    where
    open RS Δ
    ρg = ρ ∘ g
    q : Δ ⇒ C
    q = s · ρg
    0≤q : 0# ≤ q
    0≤q = 0≤-· (within-nonneg hx) (0≤∘ g (<⇒≤ 0<ρ))
    q<1 : q < 1#
    q<1 = <-resp-≈ refl (·∘-inv rρ g) (·-monoʳ-< F (0<∘ g 0<ρ) s<r)
    τ : Σ[ t ∈ Δ ⇒ C ] (1# - q) · t ≈ 1#
    τ = inverse (#-inr (<-resp-≈ refl refl (<⇒0<- F q<1)))
    qr : ∀ {E} (k : E ⇒ Δ) → q ∘ k · r ∘ (g ∘ k) ≈ s ∘ k
    qr {E} k = H.*-congˡ E sym-assoc ○ ⟺ (∘-· q (r ∘ g) k)
      ○ ((solve 3 (λ s P R → (s :* P) :* R := s :* (R :* P)) refl s ρg (r ∘ g)
         ○ H.*-congˡ Δ (·∘-inv rρ g) ○ H.*-identityʳ Δ s) ⟩∘⟨refl)

  module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

    ps-local : ∀ (g : Δ ⇒ Γ) {s x : Δ ⇒ C} → W s x 0# → s < r ∘ g →
               Locally (λ {E} (k : E ⇒ Δ) → Σ[ l ∈ E ⇒ C ] Converges (At c (g ∘ k) (x ∘ k)) l)
    ps-local g hx s<r = ps-cauchy arch g hx s<r >>=ᴸ λ k (μ , cm) →
      mapᴸ (λ k′ (l , cl) → l , limit-resp (At-∘ c _ _ k′ ○ At-cong c assoc assoc) refl cl)
           (cauchy-converges cc arch cm)

    -- The sum on the closed disc |x| ≤ s
    module _ (s : Γ ⇒ C) (0≤s : 0# ≤ s) (s<r : s < r) where

      clampS : Γ ×ᶜ C ⇒ C
      clampS = clamp (- s) s

      private
        -s≤s : - s ≤ s
        -s≤s = ≤-trans (≤-resp-≈ F refl (solve 1 (λ s → :- con (+ 0) := con (+ 0)) refl s) (neg-≤ F 0≤s)) 0≤s
          where open RS Γ

        clamp-W : ∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → W (s ∘ g) (clampS ∘ ⟨ g , x ⟩) 0#
        clamp-W {Δ} g x = mkWithin (≤-resp-≈ F (⟺ (minus0 _)) refl (clamp-hi -s≤s))
          (≤-resp-≈ F (solve 1 (λ a → :- a := con (+ 0) :- a) refl _)
                      (H.-‿cong Δ (∘-- s g) ○ solve 1 (λ a → :- (:- a) := a) refl (s ∘ g))
                      (neg-≤ F clamp-lo))
          where open RS Δ

        clamp-at : ∀ {Δ} (g : Δ ⇒ Γ) {x : Δ ⇒ C} → W (s ∘ g) x 0# →
                   (psumP c ∘ (⟨ π₁ , clampS ⟩ ⁂ id)) ∘ (⟨ g , x ⟩ ⁂ id) ≈ At c g x
        clamp-at g hx = assoc ○ (refl⟩∘⟨ (⁂∘⁂ ○ ⁂-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁
          (clamp-id (≤-resp-≈ F (⟺ (∘-- s g)) refl (W-lo hx)) (W-hi hx))) identity²))

      opaque
        sumOn-exists : Σ[ f ∈ Γ ×ᶜ C ⇒ C ] Converges (psumP c ∘ (⟨ π₁ , clampS ⟩ ⁂ id)) f
        sumOn-exists = limit-descend (mapᴸ (λ k (l , cl) → l , limit-resp (⟺ (At-∘ c π₁ clampS k)) refl cl)
          (ps-local π₁ (within-resp refl (refl⟩∘⟨ η ○ identityʳ) refl (clamp-W π₁ π₂)) (<-stable π₁ s<r)))

      sumOn : Γ ×ᶜ C ⇒ C
      sumOn = proj₁ sumOn-exists

      sumOn-converges : Converges (psumP c ∘ (⟨ π₁ , clampS ⟩ ⁂ id)) sumOn
      sumOn-converges = proj₂ sumOn-exists

      sumOn-at : ∀ (g : Δ ⇒ Γ) {x : Δ ⇒ C} → W (s ∘ g) x 0# →
                 Converges (At c g x) (sumOn ∘ ⟨ g , x ⟩)
      sumOn-at g hx = limit-resp (clamp-at g hx) refl (limit-stable ⟨ g , _ ⟩ sumOn-converges)

    sumOn-indep : ∀ {s s′ : Γ ⇒ C} (0≤s : 0# ≤ s) (s<r : s < r) (0≤s′ : 0# ≤ s′) (s′<r : s′ < r)
                  (g : Δ ⇒ Γ) {x : Δ ⇒ C} → W (s ∘ g) x 0# → W (s′ ∘ g) x 0# →
                  sumOn s 0≤s s<r ∘ ⟨ g , x ⟩ ≈ sumOn s′ 0≤s′ s′<r ∘ ⟨ g , x ⟩
    sumOn-indep {s = s} {s′} 0≤s s<r 0≤s′ s′<r g hx hx′ =
      limit-unique (sumOn-at s 0≤s s<r g hx) (sumOn-at s′ 0≤s′ s′<r g hx′)

------------------------------------------------------------------------
-- Entire series

IsEntire : (c : Γ ×ᶜ N ⇒ C) → Set (o ⊔ ℓ ⊔ e)
IsEntire {Γ} c = ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ C) → 0# < r → IsRadius (c ∘ (g ⁂ id)) r

private
  -- the partial sums of c ∘ (h ⁂ id) are those of c at h
  At-⁂ : ∀ (c : Γ ×ᶜ N ⇒ C) (h : Δ ⇒ Γ) {E} (g : E ⇒ Δ) (x : E ⇒ C) →
         At (c ∘ (h ⁂ id)) g x ≈ At c (h ∘ g) x
  At-⁂ {Γ} {Δ} c h g x = ext λ {D} e n →
    ⁂-at _ ⟨ g , x ⟩ e n
    ○ psum-cong (pterm (c ∘ (h ⁂ id))) (pterm c) (⟨ g , x ⟩ ∘ e) (⟨ h ∘ g , x ⟩ ∘ e) (λ {F′} e′ i →
        (refl⟩∘⟨ ⟨⟩-cong₂ (assoc ○ ⟨⟩∘) refl) ○ pterm-at _ (g ∘ (e ∘ e′)) (x ∘ (e ∘ e′)) i
        ○ H.*-congʳ F′ (⁂-at c h _ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl))
        ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ (assoc ○ ⟨⟩∘) refl) ○ pterm-at c ((h ∘ g) ∘ (e ∘ e′)) (x ∘ (e ∘ e′)) i)) n
    ○ ⟺ (⁂-at _ ⟨ h ∘ g , x ⟩ e n)

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) {c : Γ ×ᶜ N ⇒ C} (E : IsEntire c) where

  opaque
    entire-exists : Σ[ f ∈ Γ ×ᶜ C ⇒ C ] Converges (psumP c) f
    entire-exists = limit-descend (mapᴸ (λ k (l , cl) → l , limit-resp (eq k) refl cl)
      (ps-local (E π₁ (S + 1#) 0<S+1) cc arch id (sq-bound π₂) (<-resp-≈ refl (⟺ identityʳ) (<+1 F S))))
      where
      S : Γ ×ᶜ C ⇒ C
      S = 1# + π₂ · π₂
      0<S+1 : 0# < S + 1#
      0<S+1 = ≤-<-trans (within-nonneg (sq-bound π₂)) (<+1 F S)
      eq : ∀ {D} (k : D ⇒ Γ ×ᶜ C) → At (c ∘ (π₁ ⁂ id)) (id ∘ k) (π₂ ∘ k) ≈ psumP c ∘ (k ⁂ id)
      eq k = At-⁂ c π₁ (id ∘ k) (π₂ ∘ k)
           ○ refl⟩∘⟨ ⁂-cong₂ (⟨⟩-cong₂ (refl⟩∘⟨ identityˡ) refl ○ ⟺ ⟨⟩∘ ○ (η ⟩∘⟨refl) ○ identityˡ) refl

  entireSum : Γ ×ᶜ C ⇒ C
  entireSum = proj₁ entire-exists

  entireSum-converges : Converges (psumP c) entireSum
  entireSum-converges = proj₂ entire-exists

  entireSum-at : ∀ (g : Δ ⇒ Γ) (x : Δ ⇒ C) → Converges (At c g x) (entireSum ∘ ⟨ g , x ⟩)
  entireSum-at g x = limit-stable ⟨ g , x ⟩ entireSum-converges
