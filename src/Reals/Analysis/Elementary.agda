{-# OPTIONS --without-K --allow-unsolved-metas #-}

------------------------------------------------------------------------
-- Elementary functions as power series (M10).
--
-- * exp: the coefficients 1/n! are entire, with |1/n!| rⁿ ≤ exp r
--   (ExpContinuity.expS≤exp), and the sum is Exp.exp (exp-sum).
-- * The geometric series: the coefficients 1 have radius 1 (bound 1),
--   and for |x| ≤ s < 1 the sum is 1/(1 − x) (geo-sum).
-- * cos and sin: (cosC n, sinC n) = (Re iⁿ, Im iⁿ)/n!, a primitive
--   recursion on pairs: (c, s) ↦ (−s, c)/(n + 1). Both are dominated by
--   1/n!, so entire; cos, sin : F ⇒ F are their sums.
-- * log (1 + x): lnC 0 = 0, lnC (n + 1) = (−1)ⁿ/(n + 1), radius 1
--   (bound 1); log1p s is its sum on |x| ≤ s < 1.
--
-- Identities between them (sin² + cos² = 1, exp ∘ log1p = 1 + x) need
-- derivatives and are left to a later milestone.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Elementary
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
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0≤-⇒≤; 0<1′; +-mono-≤; <⇒0<-; neg-≤)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
  using (ι; 1/[1+_]; inv-at; r-pos; ≤-stable; within-resp; within-stable; within-mono; within-neg; within-refl; within-0; within⇔dist)
open import Reals.Analysis.Estimates regular extensive F using (bound-·; within-nonneg; 0≤-·; ·-monoˡ-≤)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-resp; limit-stable; limit-unique; limit-const; limit-−; limit-neg; limit-squeeze)
open import Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Reals.Analysis.Cauchy regular extensive pnno F using (rate⇒converges)
open import Reals.Analysis.Descent regular extensive pnno F using (limit-local)
open import Reals.Analysis.Bridge regular extensive pnno F using (≈-ind; ι-suc; ι-nonneg)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-suc; ≤-ind; pow; pow-zero; pow-suc; geo-closed; geo-rate)
open import Reals.Analysis.Sums regular extensive pnno F M using (psum-cong; isz; isz-zero; isz-suc)
open import Reals.Analysis.Continuity regular extensive pnno F M using (Continuous; cont-resp)
open import Reals.Analysis.Exp regular extensive pnno F M using (exp; exp-converges; term; term-zero; term-suc; expS)
open import Reals.Analysis.ExpContinuity regular extensive pnno F M using (expS-bound; term-nonneg; expS≤exp)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
open import Reals.Analysis.PowerSeriesContinuity regular extensive pnno F M using (entireSum-continuous)
open Lattice.Lattice regular extensive F M using (∣_∣; ∘-∣∣; ∣∣-cong; max; ∘-max; max-cong; max-≤)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; ⁂-cong₂; η)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique; !-unique₂)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  -- a coefficient sequence that does not depend on the stage
  κ : N ⇒ C → ⊤ ×ᶜ N ⇒ C
  κ c = c ∘ π₂

  κ-at : ∀ (a : N ⇒ C) (g : Δ ⇒ ⊤) (n : Δ ⇒ N) → κ a ∘ ⟨ g , n ⟩ ≈ a ∘ n
  κ-at a g n = pullʳ project₂

  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  neg0 : - 0# {Γ} ≈ 0#
  neg0 {Γ} = solve 1 (λ u → :- con (+ 0) := con (+ 0)) refl (0# {Γ})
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

  W-abs : ∀ {ε u : Γ ⇒ C} → W ε u 0# ⇔ ∣ u ∣ ≤ ε
  W-abs {u = u} = mk⇔ (λ w → ≤-resp-≈ F (∣∣-cong (minus0 u)) refl (to (within⇔dist M) w))
                      (λ p → from (within⇔dist M) (≤-resp-≈ F (∣∣-cong (⟺ (minus0 u))) refl p))

  -- 0 < 1/(n+1) ≤ 1
  r≤1 : ∀ (n : Γ ⇒ N) → 1/[1+ n ] ≤ 1#
  r≤1 {Γ} n = ≤-resp-≈ F (H.*-identityʳ Γ _) (H.*-comm Γ _ _ ○ inv-at n)
    (·-monoˡ-≤ (<⇒≤ (r-pos n)) (≤-resp-≈ F (H.+-identityˡ Γ 1#) (⟺ (ι-suc n)) (+-mono-≤ F (ι-nonneg n) ≤-refl)))

  W-r : ∀ (n : Γ ⇒ N) → W 1# 1/[1+ n ] 0#
  W-r n = within-mono (r≤1 n) (within-self (<⇒≤ (r-pos n)))

  W-hi : ∀ {s x : Γ ⇒ C} → W s x 0# → x ≤ s
  W-hi {x = x} w = ≤-resp-≈ F (minus0 x) refl (Within.upper w)

  W-lo : ∀ {s x : Γ ⇒ C} → W s x 0# → - s ≤ x
  W-lo {Γ} {x = x} w = ≤-resp-≈ F refl (solve 1 (λ x → :- (con (+ 0) :- x) := x) refl x) (neg-≤ F (Within.lower w))
    where open RS Γ

  W-1 : W 1# (1# {Γ}) 0#
  W-1 = within-self 0≤1

  -- 1/n! and xⁿ/n!
  ifact-at : ∀ (n : Δ ⇒ N) → ifact ∘ n ≈ term ∘ ⟨ 1# , n ⟩
  ifact-at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (∘-1 n) identityˡ)

  ifact-zero : ifact ∘ ℕ.zero {Δ} ≈ 1#
  ifact-zero = ifact-at _ ○ term-zero 1#

  ifact-suc : ∀ (n : Δ ⇒ N) → ifact ∘ ℕ.suc n ≈ ifact ∘ n · 1/[1+ n ]
  ifact-suc {Δ} n = ifact-at _ ○ term-suc 1# n ○ H.*-congʳ Δ (H.*-identityʳ Δ _ ○ ⟺ (ifact-at n))

  ifact-nonneg : ∀ (n : Δ ⇒ N) → 0# ≤ ifact ∘ n
  ifact-nonneg n = ≤-resp-≈ F refl (⟺ (ifact-at n)) (term-nonneg 0≤1 n)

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

  -- the partial sums of κ a at x
  At-κ : ∀ (a : N ⇒ C) (x : Δ ⇒ C) {E} (e : E ⇒ Δ) (n : E ⇒ N) →
         At (κ a) ! x ∘ ⟨ e , n ⟩ ≈ psum (a ∘ π₂ · pow x) ∘ ⟨ e , n ⟩
  At-κ a x e n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)
    ○ psum-cong _ _ (⟨ ! , x ⟩ ∘ e) e (λ {D} e′ i →
        (refl⟩∘⟨ ⟨⟩-cong₂ (assoc ○ ⟨⟩∘) refl) ○ pterm-at (κ a) _ _ i
        ○ H.*-cong D (κ-at a _ i) refl
        ○ ⟺ (∘-· _ _ _ ○ H.*-cong D (pullʳ project₂) (pow-at x _ i))) n

------------------------------------------------------------------------
-- Entire series dominated by 1/n!

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  private
    ex : C ⇒ C
    ex = exp cc arch

    -- xⁿ/n! ≤ exp x for x ≥ 0
    term≤exp : ∀ {K : Δ ⇒ C} → 0# ≤ K → ∀ (n : Δ ⇒ N) → term ∘ ⟨ K , n ⟩ ≤ ex ∘ K
    term≤exp {Δ} {K} p n = ≤-trans
      (≤-resp-≈ F (H.+-identityˡ Δ _) (⟺ (psum-suc term K n)) (+-mono-≤ F S≥0 ≤-refl))
      (expS≤exp cc arch p (ℕ.suc n))
      where
      S≥0 : 0# ≤ expS ∘ ⟨ K , n ⟩
      S≥0 = ≤-resp-≈ F refl (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)
              (within-nonneg (expS-bound (within-self p) id n))

  -- an entire series dominated by 1/n!
  entire-by-exp : ∀ (a : N ⇒ C) → (∀ {Δ} (n : Δ ⇒ N) → W (ifact ∘ n) (a ∘ n) 0#) → IsEntire (κ a)
  entire-by-exp a dom g r 0<r = mkRadius 0<r (ex ∘ r) λ {D} h n →
    within-mono (≤-resp-≈ F (term-pow (r ∘ h) n) sym-assoc (term≤exp (0≤rh h) n))
      (within-resp refl (H.*-congʳ D (⟺ (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ) ○ κ-at a _ n))) refl
        (bound-· (within-self (within-nonneg (pow-within (within-self (0≤rh h)) n))) (dom n)))
    where
    0≤rh : ∀ {D} (h : D ⇒ _) → 0# ≤ r ∘ h
    0≤rh h = ≤-resp-≈ F (∘-0 h) refl (≤-stable h (<⇒≤ 0<r))

  exp-entire : IsEntire (κ ifact)
  exp-entire = entire-by-exp ifact (λ n → within-self (ifact-nonneg n))

  exp-sum : ∀ (x : Δ ⇒ C) → Converges (At (κ ifact) ! x) (exp cc arch ∘ x)
  exp-sum x = limit-resp (ext λ e n → pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)
                ○ psum-cong term _ (x ∘ e) e (λ {D} e′ i → term-pow _ i ○ ⟺ (A e e′ i)) n
                ○ ⟺ (At-κ ifact x e n))
              refl (limit-stable x (exp-converges cc arch))
    where
    A : ∀ {E D} (e : E ⇒ _) (e′ : D ⇒ E) (i : D ⇒ N) →
        (ifact ∘ π₂ · pow x) ∘ ⟨ e ∘ e′ , i ⟩ ≈ ifact ∘ i · ((x ∘ e) ∘ e′) ^ i
    A {D = D} e e′ i = ∘-· _ _ _ ○ H.*-cong D (pullʳ project₂) (pow-at x _ i ○ ^-cong i sym-assoc)
    ext : ∀ {u v : Δ ×ᶜ N ⇒ C} → (∀ {E} (a : E ⇒ Δ) (n : E ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩) → u ≈ v
    ext p = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ p π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ

  exp-entireSum : entireSum cc arch exp-entire ≈ exp cc arch ∘ π₂
  exp-entireSum = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η)
    ○ limit-unique (entireSum-at cc arch exp-entire π₁ π₂)
        (limit-resp (refl⟩∘⟨ ⁂-cong₂ (⟨⟩-cong₂ (!-unique π₁) refl) refl) refl (exp-sum π₂))

------------------------------------------------------------------------
-- The geometric series

geo-radius : IsRadius (1# {⊤ ×ᶜ N}) 1#
geo-radius = mkRadius (0<1′ F) 1# λ {D} g n →
  within-resp (⟺ (∘-1 g)) (⟺ (H.*-cong D (∘-1 _) (^-cong n (∘-1 g) ○ ^-one n) ○ H.*-identityʳ D 1#)) refl W-1

geo-sum : IsArchimedean F → ∀ {s x ρ : Δ ⇒ C} → W s x 0# → s < 1# → (1# - x) · ρ ≈ 1# →
          Converges (At 1# ! x) ρ
geo-sum {Δ} arch {s} {x} {ρ} hx s<1 inv =
  limit-resp (ext Sx-eq) minus0′
    (limit-resp (ext y-eq) refl
      (limit-· (limit-const ρ) (limit-− (limit-const 1#) xⁿ→0)))
  where
  ext : ∀ {u v : Δ ×ᶜ N ⇒ C} → (∀ {E} (a : E ⇒ Δ) (n : E ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩) → u ≈ v
  ext p = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ p π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ
  c∘ : ∀ (k : Δ ⇒ C) {E} (e : E ⇒ Δ) (n : E ⇒ N) → (k ∘ π₁) ∘ ⟨ e , n ⟩ ≈ k ∘ e
  c∘ k e n = pullʳ project₁
  minus0′ : ρ · (1# - 0#) ≈ ρ
  minus0′ = H.*-congˡ Δ (minus0 1#) ○ H.*-identityʳ Δ ρ
  0≤s : 0# ≤ s
  0≤s = within-nonneg hx
  τ : Σ[ t ∈ Δ ⇒ C ] (1# - s) · t ≈ 1#
  τ = inverse (#-inr (<⇒0<- F s<1))
  -- Σ sⁱ → 1/(1 − s), so sⁿ = 1 − (1 − s) Σ sⁱ → 0
  Ss : Converges (psum (pow s)) (proj₁ τ)
  Ss = limit-local (Locally.cov G) (rate⇒converges arch (proj₂ (Locally.val G)))
    where G = geo-rate s 0≤s s<1 (proj₂ τ) arch
  sⁿ→0 : Converges (pow s) 0#
  sⁿ→0 = limit-resp (ext s-eq) (H.+-congˡ Δ (H.-‿cong Δ (proj₂ τ)) ○ (let open RS Δ in solve 0 (con (+ 1) :- con (+ 1) := con (+ 0)) refl))
           (limit-− (limit-const 1#) (limit-· (limit-const (1# - s)) Ss))
    where
    s-eq : ∀ {E} (e : E ⇒ Δ) (n : E ⇒ N) →
           ((1# ∘ π₁) - ((1# - s) ∘ π₁ · psum (pow s))) ∘ ⟨ e , n ⟩ ≈ pow s ∘ ⟨ e , n ⟩
    s-eq {E} e n = ∘-− _ _ _ ○ H.+-cong E (c∘ 1# e n ○ ∘-1 e)
        (H.-‿cong E (∘-· _ _ _ ○ H.*-congʳ E (c∘ _ e n ○ ∘-− 1# s e ○ H.+-congʳ E (∘-1 e)) ○ geo-closed s e n))
      ○ (let open RS E in solve 2 (λ a b → a :- (a :- b) := b) refl _ _)
  xⁿ→0 : Converges (pow x) 0#
  xⁿ→0 = limit-squeeze (limit-resp refl neg0 (limit-neg sⁿ→0)) sⁿ→0 λ {E} e n →
    let w = within-resp (⟺ (pow-at s e n)) (⟺ (pow-at x e n)) refl
              (pow-within (within-resp refl refl (∘-0 e) (within-stable e hx)) n)
    in ≤-resp-≈ F (⟺ (∘-- _ _)) refl (W-lo w) , W-hi w
  y-eq : ∀ {E} (e : E ⇒ Δ) (n : E ⇒ N) →
         (ρ ∘ π₁ · (1# ∘ π₁ - pow x)) ∘ ⟨ e , n ⟩ ≈ psum (pow x) ∘ ⟨ e , n ⟩
  y-eq {E} e n = ∘-· _ _ _ ○ H.*-cong E (c∘ ρ e n) (∘-− _ _ _ ○ H.+-congʳ E (c∘ 1# e n ○ ∘-1 e) ○ ⟺ (geo-closed x e n))
    ○ (let open RS E in solve 3 (λ r t S → r :* (t :* S) := (t :* r) :* S) refl _ _ _)
    ○ H.*-congʳ E (H.*-congʳ E (H.+-congʳ E (⟺ (∘-1 e)) ○ ⟺ (∘-− 1# x e)) ○ ⟺ (∘-· _ _ e) ○ (inv ⟩∘⟨refl) ○ ∘-1 e)
    ○ H.*-identityˡ E _
  Sx-eq : ∀ {E} (e : E ⇒ Δ) (n : E ⇒ N) → psum (pow x) ∘ ⟨ e , n ⟩ ≈ At 1# ! x ∘ ⟨ e , n ⟩
  Sx-eq {E} e n = psum-cong (pow x) (pterm 1#) e (⟨ ! , x ⟩ ∘ e) (λ {D} e′ i →
      pow-at x _ i ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ (assoc ○ ⟨⟩∘) refl) ○ pterm-at 1# _ _ i
                         ○ H.*-congʳ D (∘-1 _) ○ H.*-identityˡ D _)) n
    ○ ⟺ (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))

------------------------------------------------------------------------
-- cos and sin

-- (cosC n, sinC n) = (Re iⁿ, Im iⁿ) / n!: (c, s) ↦ (−s, c)/(n + 1)
cs-step : ⊤ ×ᶜ (N ×ᶜ (C ×ᶜ C)) ⇒ C ×ᶜ C
cs-step = ⟨ - (π₂ ∘ π₂ ∘ π₂) · 1/[1+ π₁ ∘ π₂ ] , (π₁ ∘ π₂ ∘ π₂) · 1/[1+ π₁ ∘ π₂ ] ⟩

cs : N ⇒ C ×ᶜ C
cs = ℕ.primrec {A = ⊤} ⟨ 1# , 0# ⟩ cs-step ∘ ⟨ ! , id ⟩

cosC sinC : N ⇒ C
cosC = π₁ ∘ cs
sinC = π₂ ∘ cs

private
  cs-at : ∀ (n : Δ ⇒ N) → cs ∘ n ≈ ℕ.primrec {A = ⊤} ⟨ 1# , 0# ⟩ cs-step ∘ ⟨ ! , n ⟩
  cs-at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ)

  cosC-zero : cosC ∘ ℕ.zero {Δ} ≈ 1#
  cosC-zero = pullʳ (cs-at _ ○ ℕ.primrec-zero !) ○ pullˡ project₁ ○ ∘-1 !

  sinC-zero : sinC ∘ ℕ.zero {Δ} ≈ 0#
  sinC-zero = pullʳ (cs-at _ ○ ℕ.primrec-zero !) ○ pullˡ project₂ ○ ∘-0 !

  cs-suc : ∀ (n : Δ ⇒ N) → cs ∘ ℕ.suc n ≈ cs-step ∘ ⟨ ! , ⟨ n , cs ∘ n ⟩ ⟩
  cs-suc n = cs-at _ ○ ℕ.primrec-suc ! n ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟨⟩-cong₂ refl (⟺ (cs-at n))))

  R-at : ∀ (n : Δ ⇒ N) {X : Δ ⇒ C ×ᶜ C} → 1/[1+ π₁ ∘ π₂ ] ∘ ⟨ ! , ⟨ n , X ⟩ ⟩ ≈ 1/[1+ n ]
  R-at n = assoc ○ (refl⟩∘⟨ (pullʳ project₂ ○ project₁))

  π₂³-at : ∀ (n : Δ ⇒ N) {X : Δ ⇒ C ×ᶜ C} → (π₂ ∘ π₂) ∘ ⟨ ! , ⟨ n , X ⟩ ⟩ ≈ X
  π₂³-at n = pullʳ project₂ ○ project₂

  cosC-suc : ∀ (n : Δ ⇒ N) → cosC ∘ ℕ.suc n ≈ - (sinC ∘ n) · 1/[1+ n ]
  cosC-suc {Δ} n = pullʳ (cs-suc n) ○ pullˡ project₁ ○ ∘-· _ _ _
    ○ H.*-cong Δ (∘-- _ _ ○ H.-‿cong Δ (pullʳ (π₂³-at n) ○ sym-assoc)) (R-at n)

  sinC-suc : ∀ (n : Δ ⇒ N) → sinC ∘ ℕ.suc n ≈ cosC ∘ n · 1/[1+ n ]
  sinC-suc {Δ} n = pullʳ (cs-suc n) ○ pullˡ project₂ ○ ∘-· _ _ _
    ○ H.*-cong Δ (pullʳ (π₂³-at n) ○ sym-assoc) (R-at n)

  -- |cosC n|, |sinC n| ≤ 1/n!, by induction on max |cosC n| |sinC n|
  cs-bound : ∀ (n : Δ ⇒ N) → W (ifact ∘ n) (cosC ∘ n) 0# × W (ifact ∘ n) (sinC ∘ n) 0#
  cs-bound n = unpack (≤-resp-≈ F (u-at ! n) (v-at ! n) (≤-ind u v base step ! n))
    where
    u v : ⊤ ×ᶜ N ⇒ C
    u = max ∣ cosC ∘ π₂ ∣ ∣ sinC ∘ π₂ ∣
    v = ifact ∘ π₂
    u-at : ∀ {E} (a : E ⇒ ⊤) (m : E ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ max ∣ cosC ∘ m ∣ ∣ sinC ∘ m ∣
    u-at a m = ∘-max _ _ _ ○ max-cong (∘-∣∣ _ _ ○ ∣∣-cong (pullʳ project₂)) (∘-∣∣ _ _ ○ ∣∣-cong (pullʳ project₂))
    v-at : ∀ {E} (a : E ⇒ ⊤) (m : E ⇒ N) → v ∘ ⟨ a , m ⟩ ≈ ifact ∘ m
    v-at a m = pullʳ project₂
    pack : ∀ {E} {I c s : E ⇒ C} → W I c 0# × W I s 0# → max ∣ c ∣ ∣ s ∣ ≤ I
    pack (wc , ws) = from max-≤ (to W-abs wc , to W-abs ws)
    unpack : ∀ {E} {I c s : E ⇒ C} → max ∣ c ∣ ∣ s ∣ ≤ I → W I c 0# × W I s 0#
    unpack p = from W-abs (proj₁ (to max-≤ p)) , from W-abs (proj₂ (to max-≤ p))
    base : ∀ {E} (a : E ⇒ ⊤) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ v ∘ ⟨ a , ℕ.zero ⟩
    base a = ≤-resp-≈ F (⟺ (u-at a _)) (⟺ (v-at a _)) (pack
      ( within-resp (⟺ ifact-zero) (⟺ cosC-zero) refl W-1
      , within-resp (⟺ ifact-zero) (⟺ sinC-zero) refl (within-refl 0≤1)))
    step : ∀ {E} (a : E ⇒ ⊤) (m : E ⇒ N) → u ∘ ⟨ a , m ⟩ ≤ v ∘ ⟨ a , m ⟩ →
           u ∘ ⟨ a , ℕ.suc m ⟩ ≤ v ∘ ⟨ a , ℕ.suc m ⟩
    step a m p = ≤-resp-≈ F (⟺ (u-at a _)) (⟺ (v-at a _)) (pack
      ( within-resp (⟺ (ifact-suc m)) (⟺ (cosC-suc m)) refl
          (bound-· (W-R m) (within-resp refl refl neg0 (within-neg (proj₂ ih))))
      , within-resp (⟺ (ifact-suc m)) (⟺ (sinC-suc m)) refl (bound-· (W-R m) (proj₁ ih))))
      where
      W-R : ∀ {E} (m : E ⇒ N) → W 1/[1+ m ] 1/[1+ m ] 0#
      W-R m = within-self (<⇒≤ (r-pos m))
      ih = unpack (≤-resp-≈ F (u-at a m) (v-at a m) p)

  -- the sum of an entire series over ⊤, as a function
  ⊤-sum : ∀ (f : ⊤ ×ᶜ C ⇒ C) (x : Δ ⇒ C) → f ∘ ⟨ ! , x ⟩ ≈ (f ∘ ⟨ ! , id ⟩) ∘ x
  ⊤-sum f x = ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ))

  ⊤-fun : ∀ (f : ⊤ ×ᶜ C ⇒ C) → f ≈ (f ∘ ⟨ ! , id ⟩) ∘ π₂
  ⊤-fun f = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ (refl⟩∘⟨ ⟨⟩-cong₂ !-unique₂ refl) ○ ⊤-sum f π₂

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  cos-entire : IsEntire (κ cosC)
  cos-entire = entire-by-exp cc arch cosC (λ n → proj₁ (cs-bound n))

  sin-entire : IsEntire (κ sinC)
  sin-entire = entire-by-exp cc arch sinC (λ n → proj₂ (cs-bound n))

  cos sin : C ⇒ C
  cos = entireSum cc arch cos-entire ∘ ⟨ ! , id ⟩
  sin = entireSum cc arch sin-entire ∘ ⟨ ! , id ⟩

  cos-sum : ∀ (x : Δ ⇒ C) → Converges (At (κ cosC) ! x) (cos ∘ x)
  cos-sum x = limit-resp refl (⊤-sum _ x) (entireSum-at cc arch cos-entire ! x)

  sin-sum : ∀ (x : Δ ⇒ C) → Converges (At (κ sinC) ! x) (sin ∘ x)
  sin-sum x = limit-resp refl (⊤-sum _ x) (entireSum-at cc arch sin-entire ! x)

  cos-continuous : Continuous {⊤} (cos ∘ π₂)
  cos-continuous = cont-resp (⊤-fun _) (entireSum-continuous cc arch cos-entire)

  sin-continuous : Continuous {⊤} (sin ∘ π₂)
  sin-continuous = cont-resp (⊤-fun _) (entireSum-continuous cc arch sin-entire)

------------------------------------------------------------------------
-- log (1 + x)

-- lnC 0 = 0, lnC (n + 1) = (−1)ⁿ / (n + 1)
lnC : N ⇒ C
lnC = (1# - isz) · (- 1#) ^ (ℕ.pred) · 1/[1+ ℕ.pred ]

private
  lnC-at : ∀ (n : Δ ⇒ N) → lnC ∘ n ≈ (1# - isz ∘ n) · (- 1#) ^ (ℕ.pred ∘ n) · 1/[1+ ℕ.pred ∘ n ]
  lnC-at {Δ} n = ∘-· _ _ _ ○ H.*-cong Δ (∘-· _ _ _ ○ H.*-cong Δ (∘-− _ _ _ ○ H.+-congʳ Δ (∘-1 n))
                   (^-∘ (- 1#) ℕ.pred n ○ ^-cong _ (∘-- _ _ ○ H.-‿cong Δ (∘-1 n)))) assoc

  -- |1 − isz n| ≤ 1
  W-isz : ∀ (n : Δ ⇒ N) → W 1# (1# - isz ∘ n) 0#
  W-isz n = from W-abs (≤-resp-≈ F (u-at ! n) (∘-1 _) (≤-ind u 1# base step ! n))
    where
    u : ⊤ ×ᶜ N ⇒ C
    u = ∣ 1# - isz ∘ π₂ ∣
    u-at : ∀ {E} (a : E ⇒ ⊤) (m : E ⇒ N) → u ∘ ⟨ a , m ⟩ ≈ ∣ 1# - isz ∘ m ∣
    u-at {E} a m = ∘-∣∣ _ _ ○ ∣∣-cong (∘-− _ _ _ ○ H.+-cong E (∘-1 _) (H.-‿cong E (pullʳ project₂)))
    base : ∀ {E} (a : E ⇒ ⊤) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ 1# ∘ ⟨ a , ℕ.zero ⟩
    base {E} a = ≤-resp-≈ F (⟺ (u-at a _)) (⟺ (∘-1 _)) (to W-abs
      (within-resp refl (⟺ (H.+-congˡ E (H.-‿cong E isz-zero) ○ H.-‿inverseʳ E 1#)) refl (within-refl 0≤1)))
    step : ∀ {E} (a : E ⇒ ⊤) (m : E ⇒ N) → u ∘ ⟨ a , m ⟩ ≤ 1# ∘ ⟨ a , m ⟩ →
           u ∘ ⟨ a , ℕ.suc m ⟩ ≤ 1# ∘ ⟨ a , ℕ.suc m ⟩
    step {E} a m _ = ≤-resp-≈ F (⟺ (u-at a _)) (⟺ (∘-1 _)) (to W-abs
      (within-resp refl (⟺ (H.+-congˡ E (H.-‿cong E (isz-suc m)) ○ minus0 1#)) refl W-1))

  -- |lnC n| ≤ 1
  lnC-bound : ∀ (n : Δ ⇒ N) → W 1# (lnC ∘ n) 0#
  lnC-bound {Δ} n = within-resp (H.*-identityʳ Δ _ ○ H.*-identityʳ Δ 1#) (⟺ (lnC-at n)) refl
    (bound-· (W-r (ℕ.pred ∘ n)) (bound-· W-sign (W-isz n)))
    where
    W-sign : W 1# ((- 1#) ^ (ℕ.pred ∘ n)) 0#
    W-sign = within-resp (^-one _) refl refl (pow-within (within-resp refl refl neg0 (within-neg W-1)) _)

log1p-radius : IsRadius (κ lnC) 1#
log1p-radius = mkRadius (0<1′ F) 1# λ {D} g n →
  within-resp (⟺ (∘-1 g)) (⟺ (H.*-cong D (κ-at lnC g n) (^-cong n (∘-1 g) ○ ^-one n) ○ H.*-identityʳ D _)) refl
    (lnC-bound n)

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  log1p : (s : ⊤ ⇒ C) → 0# ≤ s → s < 1# → C ⇒ C
  log1p s 0≤s s<1 = sumOn log1p-radius cc arch s 0≤s s<1 ∘ ⟨ ! , id ⟩

  log1p-sum : ∀ {s : ⊤ ⇒ C} (0≤s : 0# ≤ s) (s<1 : s < 1#) {x : Δ ⇒ C} → W (s ∘ !) x 0# →
              Converges (At (κ lnC) ! x) (log1p s 0≤s s<1 ∘ x)
  log1p-sum {s = s} 0≤s s<1 {x} hx =
    limit-resp refl (⊤-sum _ x) (sumOn-at log1p-radius cc arch s 0≤s s<1 ! hx)
