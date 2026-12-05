{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Algebra of power series (M10): sums, scalar multiples and the Cauchy
-- product, generalising Binomial/ExpAdd.
--
-- Sums and multiples are coefficientwise, on a common radius.
--
-- The Cauchy product (a ⋆ b)ₙ = Σ_{i≤n} aᵢ b_{n−i} has every radius
-- s < r of a and b: |(a ⋆ b)ₙ| sⁿ ≤ K_a K_b (n + 1) qⁿ ≤ K_a K_b ρ, with
-- q r = s, (1 − q) ρ = 1, since (n + 1) qⁿ ≤ Σ_{i≤n} qⁱ (radius-⋆).
-- Its partial sums at x differ from the product of the partial sums by
-- a triangle of terms with i + j ≥ n (Binomial.Conv.gap in general
-- form), dominated by the same triangle for |a|, |b| at s, which tends
-- to 0 (cauchy-product).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerSeriesAlgebra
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

open OF regular extensive using (cartesian)
import Reals.Specification regular extensive pnno as Spec
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; <⇒0<-; inv-pos; ·-monoʳ-<)
open Spec using (Within; mkWithin; module Within; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
  using (within-resp; within-+; within-neg; within-mono; within-stable; ι)
open import Reals.Analysis.Estimates regular extensive F using (bound-·; sq-bound; within-nonneg; 0≤-·; ·-monoˡ-≤)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-resp; limit-+; limit-const; limit-neg; limit-squeeze)
open import Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; pow)
open import Reals.Analysis.Sums regular extensive pnno F M using (psum-cong; psum-+; psum-scale)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
open import Reals.Analysis.CauchyProduct regular extensive pnno F M
  using (conv; cprod; conv-at; cprod-at; psum-upto; cprod-comm; gap-term; cprod-gap; pow-+;
         module Geo; module Dominated; npow-vanish)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  -- a morphism out of A × N is determined by its values at generalised elements
  at-η : ∀ {A X} (f : A ×ᶜ N ⇒ X) → f ∘ ⟨ π₁ , π₂ ⟩ ≈ f
  at-η f = (refl⟩∘⟨ η) ○ identityʳ

  ext : ∀ {A} {u v : A ×ᶜ N ⇒ C} →
        (∀ {E} (b : E ⇒ A) (n : E ⇒ N) → u ∘ ⟨ b , n ⟩ ≈ v ∘ ⟨ b , n ⟩) → u ≈ v
  ext {u = u} {v} f = ⟺ (at-η u) ○ f π₁ π₂ ○ at-η v

  psum-resp : ∀ {A} {u v : A ×ᶜ N ⇒ C} → u ≈ v → psum u ≈ psum v
  psum-resp {u = u} {v} e = ext λ b n → psum-cong u v b b (λ h i → e ⟩∘⟨refl) n

  -- pterm at a generalised element
  pt-pt : ∀ (c : Γ ×ᶜ N ⇒ C) {E} (b : E ⇒ Γ ×ᶜ C) (n : E ⇒ N) →
          pterm c ∘ ⟨ b , n ⟩ ≈ c ∘ ⟨ π₁ ∘ b , n ⟩ · pow π₂ ∘ ⟨ b , n ⟩
  pt-pt {Γ} c {E} b n = ∘-· _ _ _ ○ H.*-congʳ E (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))

  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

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

  -- q = s / t, with q t = s, 0 ≤ q < 1 and (1 − q) ρ = 1, for 0 ≤ s < t
  module Ratio {Δ} {s t : Δ ⇒ C} (0≤s : 0# ≤ s) (s<t : s < t) where
    0<t : 0# < t
    0<t = ≤-<-trans 0≤s s<t
    ti : Δ ⇒ C
    ti = proj₁ (inverse (#-inr 0<t))
    tti : t · ti ≈ 1#
    tti = proj₂ (inverse (#-inr 0<t))
    0<ti : 0# < ti
    0<ti = inv-pos F 0<t tti
    q : Δ ⇒ C
    q = s · ti
    qt : q · t ≈ s
    qt = solve 3 (λ s ti t → (s :* ti) :* t := s :* (t :* ti)) refl s ti t
       ○ H.*-congˡ Δ tti ○ H.*-identityʳ Δ s
      where open RS Δ
    0≤q : 0# ≤ q
    0≤q = 0≤-· 0≤s (<⇒≤ 0<ti)
    q<1 : q < 1#
    q<1 = <-resp-≈ refl tti (·-monoʳ-< F 0<ti s<t)
    ρ : Δ ⇒ C
    ρ = proj₁ (inverse (#-inr (<⇒0<- F q<1)))
    inv : (1# - q) · ρ ≈ 1#
    inv = proj₂ (inverse (#-inr (<⇒0<- F q<1)))

  -- |pterm c (⟨g, x⟩ e, i)| ≤ K qⁱ, for |x| ≤ s and q r = s
  dom-ps : ∀ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r) (g : Δ ⇒ Γ) {s q x : Δ ⇒ C} →
           q · r ∘ g ≈ s → W s x 0# →
           ∀ {E} (e : E ⇒ Δ) (i : E ⇒ N) →
           W ((bound R ∘ g) ∘ e · pow q ∘ ⟨ e , i ⟩) (pterm c ∘ ⟨ ⟨ g , x ⟩ ∘ e , i ⟩) 0#
  dom-ps {c = c} {r} R g {s} {q} {x} qr hx {E} e i = within-resp
    (H.*-cong E sym-assoc (⟺ (pow-at q e i)))
    (⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ pterm-at c (g ∘ e) (x ∘ e) i))
    refl
    (ps-dominated R (g ∘ e) qr′ (W∘ e hx) i)
    where
    qr′ : q ∘ e · r ∘ (g ∘ e) ≈ s ∘ e
    qr′ = H.*-congˡ E sym-assoc ○ ⟺ (∘-· q (r ∘ g) e) ○ (qr ⟩∘⟨refl)

------------------------------------------------------------------------
-- Sums and scalar multiples

radius-+ : ∀ {a b : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius b r → IsRadius (a + b) r
radius-+ {a = a} {b} Ra Rb = mkRadius (radius-pos Ra) (bound Ra + bound Rb) bd
  where
  bd : ∀ {Δ} (g : Δ ⇒ _) (n : Δ ⇒ N) → W ((bound Ra + bound Rb) ∘ g) ((a + b) ∘ ⟨ g , n ⟩ · (_ ∘ g) ^ n) 0#
  bd {Δ} g n = within-resp (⟺ (∘-+ _ _ _)) (⟺ (H.*-congʳ Δ (∘-+ _ _ _) ○ H.distribʳ Δ _ _ _)) (H.+-identityʳ Δ 0#)
    (within-+ (bounded Ra g n) (bounded Rb g n))

radius-scale : ∀ (k : Γ ⇒ C) {a : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius (k ∘ π₁ · a) r
radius-scale {Γ} k {a} {r} Ra = mkRadius (radius-pos Ra) ((1# + k · k) · bound Ra) bd
  where
  bd : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
       W (((1# + k · k) · bound Ra) ∘ g) ((k ∘ π₁ · a) ∘ ⟨ g , n ⟩ · (r ∘ g) ^ n) 0#
  bd {Δ} g n = within-resp
    (⟺ (∘-· _ _ _ ○ H.*-congʳ Δ (∘-+ _ _ _ ○ H.+-cong Δ (∘-1 g) (∘-· _ _ _))))
    (⟺ (H.*-congʳ Δ (∘-· _ _ _ ○ H.*-congʳ Δ (pullʳ project₁)) ○ H.*-assoc Δ _ _ _)) refl
    (bound-· (bounded Ra g n) (sq-bound (k ∘ g)))

radius-neg : ∀ {a : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius (- a) r
radius-neg {Γ} {a} {r} Ra = mkRadius (radius-pos Ra) (bound Ra) bd
  where
  bd : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (bound Ra ∘ g) ((- a) ∘ ⟨ g , n ⟩ · (r ∘ g) ^ n) 0#
  bd {Δ} g n = within-resp refl
    (solve 2 (λ x y → :- (x :* y) := (:- x) :* y) refl _ _ ○ H.*-congʳ Δ (⟺ (∘-- _ _)))
    (solve 0 (:- con (+ 0) := con (+ 0)) refl)
    (within-neg (bounded Ra g n))
    where open RS Δ

psumP-+ : ∀ (a b : Γ ×ᶜ N ⇒ C) → psumP (a + b) ≈ psumP a + psumP b
psumP-+ {Γ} a b = psum-resp (ext λ {E} p n → pt-pt (a + b) p n
    ○ H.*-congʳ E (∘-+ _ _ _) ○ H.distribʳ E _ _ _
    ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (pt-pt a p n) (pt-pt b p n)))
  ○ ext (λ p n → psum-+ (pterm a) (pterm b) p n ○ ⟺ (∘-+ _ _ _))

psumP-scale : ∀ (k : Γ ⇒ C) (a : Γ ×ᶜ N ⇒ C) → psumP (k ∘ π₁ · a) ≈ k ∘ π₁ ∘ π₁ · psumP a
psumP-scale {Γ} k a = psum-resp {v = (k ∘ π₁) ∘ π₁ · pterm a} (ext λ {E} p n → pt-pt (k ∘ π₁ · a) p n
    ○ H.*-congʳ E (∘-· _ _ _ ○ H.*-congʳ E (pullʳ project₁)) ○ H.*-assoc E _ _ _
    ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ assoc) (pt-pt a p n)))
  ○ ext (λ {E} p n → psum-scale (k ∘ π₁) (pterm a) p n
    ○ ⟺ (∘-· _ _ _ ○ H.*-congʳ E (pullʳ (pullʳ project₁) ○ sym-assoc)))

series-+ : ∀ {a b : Γ ×ᶜ N ⇒ C} (g : Δ ⇒ Γ) {x l m : Δ ⇒ C} →
           Converges (At a g x) l → Converges (At b g x) m → Converges (At (a + b) g x) (l + m)
series-+ {a = a} {b} g ca cb = limit-resp (⟺ ((psumP-+ a b ⟩∘⟨refl) ○ ∘-+ _ _ _)) refl (limit-+ ca cb)

series-scale : ∀ (k : Γ ⇒ C) {a : Γ ×ᶜ N ⇒ C} (g : Δ ⇒ Γ) {x l : Δ ⇒ C} →
               Converges (At a g x) l → Converges (At (k ∘ π₁ · a) g x) (k ∘ g · l)
series-scale {Δ = Δ} k {a} g {x} ca = limit-resp eq refl (limit-· (limit-const (k ∘ g)) ca)
  where
  eq : (k ∘ g) ∘ π₁ · At a g x ≈ At (k ∘ π₁ · a) g x
  eq = ⟺ ((psumP-scale k a ⟩∘⟨refl) ○ ∘-· _ _ _
         ○ H.*-congʳ (Δ ×ᶜ N) (pullʳ (pullʳ project₁ ○ pullˡ project₁) ○ sym-assoc))

------------------------------------------------------------------------
-- The Cauchy product

-- conv-term a b ((γ, n), i) = aᵢ b_{n−i}
conv-term : (a b : Γ ×ᶜ N ⇒ C) → (Γ ×ᶜ N) ×ᶜ N ⇒ C
conv-term a b = a ∘ (π₁ ⁂ id) · b ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩

-- (a ⋆ b)ₙ = Σ_{i<n+1} aᵢ b_{n−i}
_⋆_ : (a b : Γ ×ᶜ N ⇒ C) → Γ ×ᶜ N ⇒ C
a ⋆ b = psum (conv-term a b) ∘ ⟨ id , ℕ.suc π₂ ⟩

-- pterm (a ⋆ b) = pterm a ⋆ pterm b, pointwise
⋆-pt : ∀ (a b : Γ ×ᶜ N ⇒ C) {E} (p : E ⇒ Γ ×ᶜ C) (n : E ⇒ N) →
       cprod (pterm a) (pterm b) ∘ ⟨ p , n ⟩ ≈ pterm (a ⋆ b) ∘ ⟨ p , n ⟩
⋆-pt {Γ} a b {E} p n =
  cprod-at (pterm a) (pterm b) p n
  ○ ⟺ (psum-upto f (conv (pterm a) (pterm b)) eq p n)
  ○ psum-scale (pow π₂) S1 ⟨ p , n ⟩ (ℕ.suc n)
  ○ H.*-congˡ E (psum-cong S1 (conv a b) ⟨ p , n ⟩ ⟨ π₁ ∘ p , n ⟩
                   (λ h i → S1-pt (⟨ p , n ⟩ ∘ h) i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (sym-assoc ○ (key p n ⟩∘⟨refl)) refl))
                   (ℕ.suc n)
                 ○ ⟺ (cprod-at a b (π₁ ∘ p) n))
  ○ H.*-comm E _ _ ○ ⟺ (pt-pt (a ⋆ b) p n)
  where
  S1 : ((Γ ×ᶜ C) ×ᶜ N) ×ᶜ N ⇒ C
  S1 = conv a b ∘ (⟨ π₁ ∘ π₁ , π₂ ⟩ ⁂ id)
  f : ((Γ ×ᶜ C) ×ᶜ N) ×ᶜ N ⇒ C
  f = (pow π₂ ∘ π₁) · S1
  key : ∀ {D} (p : D ⇒ Γ ×ᶜ C) (m : D ⇒ N) → ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ ⟨ p , m ⟩ ≈ ⟨ π₁ ∘ p , m ⟩
  key p m = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂
  S1-pt : ∀ {D} (c : D ⇒ (Γ ×ᶜ C) ×ᶜ N) (i : D ⇒ N) → S1 ∘ ⟨ c , i ⟩ ≈ conv a b ∘ ⟨ ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ c , i ⟩
  S1-pt c i = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)
  eq : ∀ {D} (a′ : D ⇒ Γ ×ᶜ C) (k i : D ⇒ N) →
       f ∘ ⟨ ⟨ a′ , k ℕ.+ i ⟩ , i ⟩ ≈ conv (pterm a) (pterm b) ∘ ⟨ ⟨ a′ , k ℕ.+ i ⟩ , i ⟩
  eq {D} a′ k i = ∘-· _ _ _
    ○ H.*-cong D (pullʳ project₁ ○ pow-+ π₂ a′ k i)
                 (S1-pt _ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (key a′ (k ℕ.+ i)) refl) ○ conv-at a b (π₁ ∘ a′) (k ℕ.+ i) i
                  ○ H.*-congˡ D (refl⟩∘⟨ ⟨⟩-cong₂ refl ki))
    ○ solve 4 (λ Pk Pi A B → (Pk :* Pi) :* (A :* B) := (A :* Pi) :* (B :* Pk)) refl _ _ _ _
    ○ ⟺ (conv-at (pterm a) (pterm b) a′ (k ℕ.+ i) i
         ○ H.*-cong D (pt-pt a a′ i) ((refl⟩∘⟨ ⟨⟩-cong₂ refl ki) ○ pt-pt b a′ k))
    where
    open RS D
    ki : (k ℕ.+ i) ℕ.∸ i ≈ k
    ki = ℕ.+-∸ k i

⋆-comm : ∀ (a b : Γ ×ᶜ N ⇒ C) → a ⋆ b ≈ b ⋆ a
⋆-comm a b = cprod-comm a b

radius-⋆ : ∀ {a b : Γ ×ᶜ N ⇒ C} {r s : Γ ⇒ C} → IsRadius a r → IsRadius b r →
           0# < s → s < r → IsRadius (a ⋆ b) s
radius-⋆ {Γ} {a} {b} {r} {s} Ra Rb 0<s s<r = mkRadius 0<s Kab bd
  where
  0≤s : 0# ≤ s
  0≤s = <⇒≤ 0<s
  open Ratio 0≤s (<-resp-≈ refl (⟺ identityʳ) s<r)
  open Geo 0≤q q<1 inv
  open Dominated {P = ⟨ id , s ⟩} 0≤q q<1 inv
  du : Dom (pterm a) (bound Ra ∘ id)
  du = dom-ps Ra id qt (within-self 0≤s)
  dv : Dom (pterm b) (bound Rb ∘ id)
  dv = dom-ps Rb id qt (within-self 0≤s)
  dv′ : ∀ {E} (e : E ⇒ Γ) (i : E ⇒ N) → W ((bound Rb ∘ id) ∘ e) (pterm b ∘ ⟨ ⟨ id , s ⟩ ∘ e , i ⟩) 0#
  dv′ {E} e i = within-mono (≤-resp-≈ F refl (H.*-identityʳ E _) (·-monoˡ-≤ (dom≥0 dv e) (pow≤1 e i))) (dv e i)
  Kab : Γ ⇒ C
  Kab = bound Rb ∘ id · bound Ra ∘ id · ρ
  bd : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (Kab ∘ g) ((a ⋆ b) ∘ ⟨ g , n ⟩ · (s ∘ g) ^ n) 0#
  bd g n = within-resp refl
    (⋆-pt a b _ n ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ refl) refl) ○ pterm-at (a ⋆ b) g (s ∘ g) n)
    refl (cprod-bound du dv′ g n)

cauchy-product : IsArchimedean F → ∀ {a b : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius b r →
                 ∀ (g : Δ ⇒ Γ) {s x l m : Δ ⇒ C} → W s x 0# → s < r ∘ g →
                 Converges (At a g x) l → Converges (At b g x) m → Converges (At (a ⋆ b) g x) (l · m)
cauchy-product {Γ} {Δ} arch {a} {b} {r} Ra Rb g {s} {x} {l} {m} hx s<r ca cb = limit-squeeze lo hi sq
  where
  open Ratio (within-nonneg hx) s<r
  open Dominated {P = ⟨ g , x ⟩} 0≤q q<1 inv
  KLρ : Δ ⇒ C
  KLρ = bound Ra ∘ g · bound Rb ∘ g · ρ
  Er AB : Δ ×ᶜ N ⇒ C
  Er = KLρ ∘ π₁ · (ι ∘ π₂ · pow q)
  AB = At a g x · At b g x
  cE : Converges Er 0#
  cE = limit-resp refl (H.zeroʳ Δ KLρ) (limit-· (limit-const KLρ) (npow-vanish arch 0≤q q<1 inv))
  lo : Converges (AB - Er) (l · m)
  lo = limit-resp refl (solve 1 (λ L → L :- con (+ 0) := L) refl (l · m)) (limit-+ (limit-· ca cb) (limit-neg cE))
    where open RS Δ
  hi : Converges (AB + Er) (l · m)
  hi = limit-resp refl (H.+-identityʳ Δ _) (limit-+ (limit-· ca cb) cE)
  du : Dom (pterm a) (bound Ra ∘ g)
  du = dom-ps Ra g qt hx
  dv : Dom (pterm b) (bound Rb ∘ g)
  dv = dom-ps Rb g qt hx
  At-pt : ∀ (c : Γ ×ᶜ N ⇒ C) {E} (e : E ⇒ Δ) (n : E ⇒ N) →
          At c g x ∘ ⟨ e , n ⟩ ≈ psum (pterm c) ∘ ⟨ ⟨ g , x ⟩ ∘ e , n ⟩
  At-pt c e n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)
  sq : ∀ {E} (e : E ⇒ Δ) (n : E ⇒ N) →
       (AB - Er) ∘ ⟨ e , n ⟩ ≤ At (a ⋆ b) g x ∘ ⟨ e , n ⟩ × At (a ⋆ b) g x ∘ ⟨ e , n ⟩ ≤ (AB + Er) ∘ ⟨ e , n ⟩
  sq {E} e n = 0≤-⇒≤ F (≤-resp-≈ F refl eq₁ (≤⇒0≤- F (Within.upper wG)))
             , 0≤-⇒≤ F (≤-resp-≈ F refl eq₂ (≤⇒0≤- F (Within.lower wG)))
    where
    open RS E
    pe : E ⇒ Γ ×ᶜ C
    pe = ⟨ g , x ⟩ ∘ e
    G Y Z Ee : E ⇒ C
    G = psum (gap-term (pterm a) (pterm b)) ∘ ⟨ ⟨ pe , n ⟩ , n ⟩
    Y = At (a ⋆ b) g x ∘ ⟨ e , n ⟩
    Z = AB ∘ ⟨ e , n ⟩
    Ee = Er ∘ ⟨ e , n ⟩
    Ee-eq : Ee ≈ KLρ ∘ e · (ι ∘ n · pow q ∘ ⟨ e , n ⟩)
    Ee-eq = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₁) (∘-· _ _ _ ○ H.*-congʳ E (pullʳ project₂))
    wG : W Ee G 0#
    wG = within-resp (⟺ Ee-eq) refl refl (gap-bound du dv e n)
    gapEq : G ≈ Z - Y
    gapEq = ⟺ (H.+-cong E (∘-· _ _ _ ○ H.*-cong E (At-pt a e n) (At-pt b e n))
                          (H.-‿cong E (At-pt (a ⋆ b) e n
                             ○ ⟺ (psum-cong (cprod (pterm a) (pterm b)) (pterm (a ⋆ b)) pe pe
                                    (λ h i → ⋆-pt a b (pe ∘ h) i) n)))
               ○ cprod-gap (pterm a) (pterm b) pe n)
    eq₁ : Ee - (G - 0#) ≈ Y - (AB - Er) ∘ ⟨ e , n ⟩
    eq₁ = H.+-congˡ E (H.-‿cong E (H.+-congʳ E gapEq))
        ○ solve 3 (λ Ee Z Y → Ee :- ((Z :- Y) :- con (+ 0)) := Y :- (Z :- Ee)) refl Ee Z Y
        ○ H.+-congˡ E (H.-‿cong E (⟺ (∘-− _ _ _)))
    eq₂ : Ee - (0# - G) ≈ (AB + Er) ∘ ⟨ e , n ⟩ - Y
    eq₂ = H.+-congˡ E (H.-‿cong E (H.+-congˡ E (H.-‿cong E gapEq)))
        ○ solve 3 (λ Ee Z Y → Ee :- (con (+ 0) :- (Z :- Y)) := (Z :+ Ee) :- Y) refl Ee Z Y
        ○ H.+-congʳ E (⟺ (∘-+ _ _ _))
