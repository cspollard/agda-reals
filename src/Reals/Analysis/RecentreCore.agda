{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The analysis behind Recentre, for any limit b of the inner sums.
--
-- rtermC c a ((γ, k), n) = B (n, k) c_{n+k} aⁿ (Recentre.rterm, with
-- B = Binom.binom). For |a| ≤ t < r, with K the bound of the radius r
-- of c and |y| ≤ σ, t + σ ≤ q r (Binom.dom-core):
--
--   |rtermC ((γ, k), n) yᵏ| ≤ K q^{n+k}                    (rt-dom)
--
--   recoeff-exists′  the inner sums converge: c′ = B (n, k) c_{n+k} has
--                    radius s = (t + r)/2 with bound K / σᵏ, σ = (r − t)/2,
--                    then PowerSeries.ps-local and Descent
--   col-tail         |(bₖ − Σ_{n<N} rtermC) yᵏ| ≤ K q^{N+k} / (1 − q)
--   radius′          b has radius ρ for t + ρ < r          (N = 0)
--   triangle         Σ_{k<M} (Σ_{n<M−k} rtermC) (x − a)ᵏ = Σ_{m<M} cₘ xᵐ
--   recentre′        Σ bₖ (x − a)ᵏ has the limit of Σ cₘ xᵐ: the
--                    difference from the triangle is ≤ M K qᴹ/(1 − q) → 0
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.RecentreCore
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
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0≤-⇒≤; 0<1′; +-mono-≤; <⇒0<-; 0<-⇒<; inv-pos; ·-monoʳ-<; neg-≤)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
  using (within-resp; within-stable; within-mono; within-0; ≤-stable; ι)
open import Reals.Analysis.Estimates regular extensive F
  using (bound-·; within-nonneg; 0≤-·; ·-monoʳ-≤; ·-monoˡ-≤; half; half-pos; halves)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-resp; limit-stable; limit-const; limit-+; limit-−; limit-neg; limit-shift;
         limit-within; limit-squeeze)
open import Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Reals.Analysis.Bridge regular extensive pnno F using (≈-ind)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; psum-zero; psum-suc; pow)
open import Reals.Analysis.Sums regular extensive pnno F M
  using (psum-cong; psum-+; psum-scale; psum-split; psum-dominate; isz)
open import Reals.Analysis.Descent regular extensive pnno F using (limit-descend)
open import Reals.Analysis.Exp regular extensive pnno F M using (term)
open import Reals.Analysis.Binomial regular extensive pnno F M using (tm; module Conv)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
open import Reals.Analysis.CauchyProduct regular extensive pnno F M using (pow-+; psum-const; module Geo; npow-vanish)
open import Reals.Analysis.Binom regular extensive pnno F M
open Lattice.Lattice regular extensive F M using (∣_∣)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; η; g-η) renaming (_×_ to _×ᶜ_)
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

  ext : ∀ {A Y} {u v : A ×ᶜ N ⇒ Y} → (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩) → u ≈ v
  ext p = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ p π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ

  ^-cong₂ : ∀ {x y : Δ ⇒ C} {n m : Δ ⇒ N} → x ≈ y → n ≈ m → x ^ n ≈ y ^ m
  ^-cong₂ {n = n} p q = ^-cong n p ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl q)

  -- x^{m+n} = x^m xⁿ
  ^-+ : ∀ (x : Δ ⇒ C) (m n : Δ ⇒ N) → x ^ (m ℕ.+ n) ≈ x ^ m · x ^ n
  ^-+ x m n = pow-+ x id m n

  rinv : ∀ {r : Γ ⇒ C} → 0# < r → Σ[ ρ ∈ Γ ⇒ C ] r · ρ ≈ 1#
  rinv 0<r = inverse (#-inr 0<r)

  ·∘-inv : ∀ {r ρ : Γ ⇒ C} → r · ρ ≈ 1# → (g : Δ ⇒ Γ) → r ∘ g · ρ ∘ g ≈ 1#
  ·∘-inv {r = r} {ρ} eq g = ⟺ (∘-· r ρ g) ○ (eq ⟩∘⟨refl) ○ ∘-1 g

  -- a ∘ π₁ ∘ π₁ at a point
  𝑎-at : ∀ {A B Y : Obj} {E} (f : A ⇒ Y) (p : E ⇒ A) (k : E ⇒ B) (n : E ⇒ N) →
         (f ∘ π₁ ∘ π₁) ∘ ⟨ ⟨ p , k ⟩ , n ⟩ ≈ f ∘ p
  𝑎-at f p k n = pullʳ (pullʳ project₁ ○ project₁)

------------------------------------------------------------------------
-- The terms

-- rtermC c a ((γ, k), n) = B (n, k) c_{n+k} aⁿ
rtermC : (c : Γ ×ᶜ N ⇒ C) (a : Γ ⇒ C) → (Γ ×ᶜ N) ×ᶜ N ⇒ C
rtermC c a = binom ∘ ⟨ π₂ , π₂ ∘ π₁ ⟩ · c ∘ ⟨ π₁ ∘ π₁ , π₂ ℕ.+ π₂ ∘ π₁ ⟩ · (a ∘ π₁ ∘ π₁) ^ π₂

rterm-at : ∀ (c : Γ ×ᶜ N ⇒ C) (a : Γ ⇒ C) {E} (γ : E ⇒ Γ) (k n : E ⇒ N) →
           rtermC c a ∘ ⟨ ⟨ γ , k ⟩ , n ⟩ ≈ binom ∘ ⟨ n , k ⟩ · c ∘ ⟨ γ , n ℕ.+ k ⟩ · (a ∘ γ) ^ n
rterm-at c a {E} γ k n = ∘-· _ _ _ ○ H.*-cong E (∘-· _ _ _ ○ H.*-cong E
    (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ project₁ ○ project₂)))
    (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁ ○ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ (pullʳ project₁ ○ project₂)))))
  (^-∘ _ π₂ _ ○ ^-cong₂ (𝑎-at a γ k n) project₂)

------------------------------------------------------------------------
-- Domination, convergence of the inner sums, tails and the radius

module _ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r)
         (a t : Γ ⇒ C) (|a|≤t : W t a 0#) (t<r : t < r) where

  private
    K : Γ ⇒ C
    K = bound R
    ρr : Γ ⇒ C
    ρr = proj₁ (rinv (radius-pos R))
    rρ : r · ρr ≈ 1#
    rρ = proj₂ (rinv (radius-pos R))
    0≤ρr : 0# ≤ ρr
    0≤ρr = <⇒≤ (inv-pos F (radius-pos R) rρ)
    0≤K : 0# ≤ K
    0≤K = ≤-resp-≈ F refl identityʳ (within-nonneg (bounded R id ℕ.zero))
    0≤t : 0# ≤ t
    0≤t = within-nonneg |a|≤t
    rt : (Γ ×ᶜ N) ×ᶜ N ⇒ C
    rt = rtermC c a

  -- |rtermC ((γ, k), n) yᵏ| ≤ K q^{n+k} for |y| ≤ σ, t + σ ≤ q r
  rt-dom : ∀ {E} (γ : E ⇒ Γ) (k n : E ⇒ N) {σ y q : E ⇒ C} → W σ y 0# → 0# ≤ q → t ∘ γ + σ ≤ q · r ∘ γ →
           W (K ∘ γ · q ^ (n ℕ.+ k)) (rt ∘ ⟨ ⟨ γ , k ⟩ , n ⟩ · y ^ k) 0#
  rt-dom {E} γ k n wy 0≤q le = within-resp refl (H.*-congʳ E (⟺ (rterm-at c a γ k n))) refl
    (dom-core n k (bounded R γ (n ℕ.+ k)) (·∘-inv rρ γ) (0≤∘ γ 0≤ρr) (W∘ γ |a|≤t) wy 0≤q le)

  private
    le∘ : ∀ {E E′} {γ : E ⇒ Γ} {σ q : E ⇒ C} (h : E′ ⇒ E) → t ∘ γ + σ ≤ q · r ∘ γ →
          t ∘ (γ ∘ h) + σ ∘ h ≤ q ∘ h · r ∘ (γ ∘ h)
    le∘ {E′ = E′} h le = ≤-resp-≈ F (∘-+ _ _ _ ○ H.+-congʳ E′ assoc) (∘-· _ _ _ ○ H.*-congˡ E′ assoc) (≤-stable h le)

  module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

    recoeff-exists′ : Σ[ b ∈ Γ ×ᶜ N ⇒ C ] Converges (psum rt) b
    recoeff-exists′ = limit-descend (mapᴸ (λ k (l , cl) → l , limit-resp (eqAt k) refl cl)
      (ps-local R′ cc arch id {s = t ∘ π₁} {x = a ∘ π₁} (W∘ π₁ |a|≤t) (<-resp-≈ refl (⟺ identityʳ) (<-stable π₁ t<s))))
      where
      open RS Γ
      s σ : Γ ⇒ C
      s = (t + r) · half
      σ = (r - t) · half
      0<σ : 0# < σ
      0<σ = ·-pos (<⇒0<- F t<r) half-pos
      st : s - t ≈ σ
      st = H.+-congˡ Γ (H.-‿cong Γ (⟺ (halves t)))
         ○ solve 3 (λ t r h → (t :+ r) :* h :- (t :* h :+ t :* h) := (r :- t) :* h) refl t r half
      t<s : t < s
      t<s = 0<-⇒< F (<-resp-≈ refl (⟺ st) 0<σ)
      0≤s : 0# ≤ s
      0≤s = <⇒≤ (≤-<-trans 0≤t t<s)
      sσ : s + σ ≈ r
      sσ = solve 3 (λ t r h → (t :+ r) :* h :+ (r :- t) :* h := r :* h :+ r :* h) refl t r half ○ halves r
      ρσ : Γ ⇒ C
      ρσ = proj₁ (rinv 0<σ)
      σρ : σ · ρσ ≈ 1#
      σρ = proj₂ (rinv 0<σ)
      0≤ρσ : 0# ≤ ρσ
      0≤ρσ = <⇒≤ (inv-pos F 0<σ σρ)
      c′ : (Γ ×ᶜ N) ×ᶜ N ⇒ C
      c′ = binom ∘ ⟨ π₂ , π₂ ∘ π₁ ⟩ · c ∘ ⟨ π₁ ∘ π₁ , π₂ ℕ.+ π₂ ∘ π₁ ⟩
      c′-at : ∀ {D} (g : D ⇒ Γ ×ᶜ N) (n : D ⇒ N) →
              c′ ∘ ⟨ g , n ⟩ ≈ binom ∘ ⟨ n , π₂ ∘ g ⟩ · c ∘ ⟨ π₁ ∘ g , n ℕ.+ π₂ ∘ g ⟩
      c′-at {D} g n = ∘-· _ _ _ ○ H.*-cong D (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ project₁)))
        (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ (pullʳ project₁))))
      bnd : ∀ {D} (g : D ⇒ Γ ×ᶜ N) (n : D ⇒ N) →
            W ((K ∘ π₁ · (ρσ ∘ π₁) ^ π₂) ∘ g) (c′ ∘ ⟨ g , n ⟩ · ((s ∘ π₁) ∘ g) ^ n) 0#
      bnd {D} g n = within-resp eqK eqV refl
        (bound-· (within-self (pow-nonneg (0≤∘ γ 0≤ρσ) k))
          (dom-core n k (bounded R γ (n ℕ.+ k)) (·∘-inv rρ γ) (0≤∘ γ 0≤ρr)
                    (within-self (0≤∘ γ 0≤s)) (within-self (0≤∘ γ (<⇒≤ 0<σ))) 0≤1 le1))
        where
        γ : D ⇒ Γ
        γ = π₁ ∘ g
        k : D ⇒ N
        k = π₂ ∘ g
        le1 : s ∘ γ + σ ∘ γ ≤ 1# · r ∘ γ
        le1 = ≤-resp-≈ F refl (⟺ (∘-+ _ _ _) ○ (sσ ⟩∘⟨refl) ○ ⟺ (H.*-identityˡ D _)) ≤-refl
        σρk : (σ ∘ γ) ^ k · (ρσ ∘ γ) ^ k ≈ 1#
        σρk = ⟺ (^-· _ _ k) ○ ^-cong k (·∘-inv σρ γ) ○ ^-one k
        eqK : (K ∘ γ · 1# ^ (n ℕ.+ k)) · (ρσ ∘ γ) ^ k ≈ (K ∘ π₁ · (ρσ ∘ π₁) ^ π₂) ∘ g
        eqK = H.*-congʳ D (H.*-congˡ D (^-one _) ○ H.*-identityʳ D _)
          ○ ⟺ (∘-· _ _ g ○ H.*-cong D assoc (^-∘ (ρσ ∘ π₁) π₂ g ○ ^-cong k assoc))
        eqV : (binom ∘ ⟨ n , k ⟩ · c ∘ ⟨ γ , n ℕ.+ k ⟩ · (s ∘ γ) ^ n · (σ ∘ γ) ^ k) · (ρσ ∘ γ) ^ k ≈
              c′ ∘ ⟨ g , n ⟩ · ((s ∘ π₁) ∘ g) ^ n
        eqV = H.*-assoc D _ _ _ ○ H.*-congˡ D σρk ○ H.*-identityʳ D _
          ○ H.*-cong D (⟺ (c′-at g n)) (^-cong n sym-assoc)
      R′ : IsRadius c′ (s ∘ π₁)
      R′ = mkRadius (0<∘ π₁ (≤-<-trans 0≤t t<s)) (K ∘ π₁ · (ρσ ∘ π₁) ^ π₂) bnd
      eqAt : ∀ {D} (k : D ⇒ Γ ×ᶜ N) → At c′ (id ∘ k) ((a ∘ π₁) ∘ k) ≈ psum rt ∘ (k ⁂ id)
      eqAt {D} k = ext at-pt
        where
        at-pt : ∀ {E} (e : E ⇒ D) (n : E ⇒ N) →
                At c′ (id ∘ k) ((a ∘ π₁) ∘ k) ∘ ⟨ e , n ⟩ ≈ (psum rt ∘ (k ⁂ id)) ∘ ⟨ e , n ⟩
        at-pt {E} e n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ⟨⟩∘ identityˡ)
          ○ psum-cong (pterm c′) rt ⟨ (id ∘ k) ∘ e , ((a ∘ π₁) ∘ k) ∘ e ⟩ (k ∘ e) pt n
          ○ ⟺ (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))
          where
          pt : ∀ {E′} (h : E′ ⇒ E) (i : E′ ⇒ N) →
               pterm c′ ∘ ⟨ ⟨ (id ∘ k) ∘ e , ((a ∘ π₁) ∘ k) ∘ e ⟩ ∘ h , i ⟩ ≈ rt ∘ ⟨ (k ∘ e) ∘ h , i ⟩
          pt {E′} h i = (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ pterm-at c′ _ _ i
            ○ H.*-cong E′ (refl⟩∘⟨ ⟨⟩-cong₂ ((identityˡ ⟩∘⟨refl) ⟩∘⟨refl) refl)
                          (^-cong i (assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc) ○ assoc))
            ○ ⟺ (∘-· _ _ _ ○ H.*-congˡ E′ (^-∘ _ π₂ _ ○ ^-cong₂ (pullʳ (pullʳ project₁)) project₂))

  module _ (b : Γ ×ᶜ N ⇒ C) (cb : Converges (psum rt) b) where

    private
      P : ∀ {E} (γ : E ⇒ Γ) (k n : E ⇒ N) → E ⇒ C
      P γ k n = psum rt ∘ ⟨ ⟨ γ , k ⟩ , n ⟩

      -- |(Σ_{N≤n<N+j} rtermC) yᵏ| ≤ K q^{N+k} / (1 − q)
      fin : ∀ {E} (γ : E ⇒ Γ) (k Nn j : E ⇒ N) {σ y q ι₁ : E ⇒ C} → W σ y 0# → 0# ≤ q → q < 1# →
            (1# - q) · ι₁ ≈ 1# → t ∘ γ + σ ≤ q · r ∘ γ →
            W (K ∘ γ · q ^ (Nn ℕ.+ k) · ι₁) ((P γ k (Nn ℕ.+ j) - P γ k Nn) · y ^ k) 0#
      fin {E} γ k Nn j {σ} {y} {q} {ι₁} wy 0≤q q<1 inv le =
        within-resp refl (⟺ val) refl (within-mono bnd-le (psum-dominate u v id id dom j))
        where
        open RS E
        open Geo 0≤q q<1 inv using (geo-sum≤)
        u′ u v : E ×ᶜ N ⇒ C
        u′ = rt ∘ ⟨ ⟨ γ ∘ π₁ , k ∘ π₁ ⟩ , Nn ∘ π₁ ℕ.+ π₂ ⟩
        u = (y ^ k) ∘ π₁ · u′
        Kq : E ⇒ C
        Kq = K ∘ γ · q ^ (Nn ℕ.+ k)
        v = Kq ∘ π₁ · pow q
        u′-at : ∀ {E′} (h : E′ ⇒ E) (i : E′ ⇒ N) → u′ ∘ ⟨ h , i ⟩ ≈ rt ∘ ⟨ ⟨ γ ∘ h , k ∘ h ⟩ , Nn ∘ h ℕ.+ i ⟩
        u′-at h i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₁))
                                          (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
        pt : ∀ {E′} (h : E′ ⇒ E) (i : E′ ⇒ N) →
             (rt ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩) ∘ ⟨ ⟨ ⟨ γ , k ⟩ , Nn ⟩ ∘ h , i ⟩ ≈ u′ ∘ ⟨ id ∘ h , i ⟩
        pt h i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁ ○ pullˡ project₁ ○ ⟨⟩∘)
                                      (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁ ○ pullˡ project₂) project₂))
          ○ ⟺ (u′-at (id ∘ h) i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩-cong₂ (refl⟩∘⟨ identityˡ) (refl⟩∘⟨ identityˡ))
                                                     (ℕ.+-cong (refl⟩∘⟨ identityˡ) refl)))
        split : P γ k (Nn ℕ.+ j) - P γ k Nn ≈ psum u′ ∘ ⟨ id , j ⟩
        split = H.+-congʳ E (psum-split rt ⟨ γ , k ⟩ Nn j)
          ○ solve 2 (λ A B → (A :+ B) :- A := B) refl _ _
          ○ psum-cong _ u′ ⟨ ⟨ γ , k ⟩ , Nn ⟩ id pt j
        val : (P γ k (Nn ℕ.+ j) - P γ k Nn) · y ^ k ≈ psum u ∘ ⟨ id , j ⟩
        val = H.*-congʳ E split ○ H.*-comm E _ _ ○ H.*-congʳ E (⟺ identityʳ) ○ ⟺ (psum-scale (y ^ k) u′ id j)
        dom : ∀ {E′} (h : E′ ⇒ E) (i : E′ ⇒ N) → W (v ∘ ⟨ id ∘ h , i ⟩) (u ∘ ⟨ id ∘ h , i ⟩) 0#
        dom {E′} h i = within-resp eqv equ refl
          (rt-dom (γ ∘ h′) (k ∘ h′) (Nn ∘ h′ ℕ.+ i) (W∘ h′ wy) (0≤∘ h′ 0≤q) (le∘ h′ le))
          where
          open RS E′ renaming (solve to solve′)
          h′ : E′ ⇒ E
          h′ = id ∘ h
          q′ : E′ ⇒ C
          q′ = q ∘ h′
          ex : (Nn ∘ h′ ℕ.+ i) ℕ.+ k ∘ h′ ≈ (Nn ∘ h′ ℕ.+ k ∘ h′) ℕ.+ i
          ex = ℕ.+-assoc _ _ _ ○ ℕ.+-cong refl (ℕ.+-comm i _) ○ ⟺ (ℕ.+-assoc _ _ _)
          eqv : K ∘ (γ ∘ h′) · q′ ^ ((Nn ∘ h′ ℕ.+ i) ℕ.+ k ∘ h′) ≈ v ∘ ⟨ h′ , i ⟩
          eqv = H.*-congˡ E′ (^-cong₂ refl ex ○ ^-+ q′ _ i) ○ ⟺ (H.*-assoc E′ _ _ _)
            ○ ⟺ (∘-· _ _ _ ○ H.*-cong E′ (pullʳ project₁ ○ ∘-· _ _ _ ○ H.*-cong E′ assoc
                    (^-∘ q _ h′ ○ ^-cong₂ refl (ℕ.∘-+ _ _ _))) (pow-at q h′ i))
          equ : rt ∘ ⟨ ⟨ γ ∘ h′ , k ∘ h′ ⟩ , Nn ∘ h′ ℕ.+ i ⟩ · (y ∘ h′) ^ (k ∘ h′) ≈ u ∘ ⟨ h′ , i ⟩
          equ = H.*-comm E′ _ _ ○ ⟺ (∘-· _ _ _ ○ H.*-cong E′ (pullʳ project₁ ○ ^-∘ y k h′) (u′-at h′ i))
        0≤Kq : 0# ≤ Kq
        0≤Kq = 0≤-· (0≤∘ γ 0≤K) (pow-nonneg 0≤q _)
        bnd-le : psum v ∘ ⟨ id , j ⟩ ≤ Kq · ι₁
        bnd-le = ≤-resp-≈ F (⟺ (psum-scale Kq (pow q) id j ○ H.*-congʳ E identityʳ)) (H.*-congˡ E identityʳ)
          (·-monoˡ-≤ 0≤Kq (geo-sum≤ id j))

    -- |(bₖ − Σ_{n<N} rtermC) yᵏ| ≤ K q^{N+k} / (1 − q)
    col-tail : ∀ {E} (γ : E ⇒ Γ) (k Nn : E ⇒ N) {σ y q ι₁ : E ⇒ C} → W σ y 0# → 0# ≤ q → q < 1# →
               (1# - q) · ι₁ ≈ 1# → t ∘ γ + σ ≤ q · r ∘ γ →
               W (K ∘ γ · q ^ (Nn ℕ.+ k) · ι₁) ((b ∘ ⟨ γ , k ⟩ - P γ k Nn) · y ^ k) 0#
    col-tail {E} γ k Nn {σ} {y} {q} {ι₁} wy 0≤q q<1 inv le = limit-within cx (limit-const 0#) pt
      where
      open Geo 0≤q q<1 inv using () renaming (inv-at to inv∘)
      ys xs : E ×ᶜ N ⇒ C
      ys = (psum rt ∘ (⟨ γ , k ⟩ ⁂ id)) ∘ ⟨ π₁ , (Nn ∘ π₁) ℕ.+ π₂ ⟩
      xs = (ys - P γ k Nn ∘ π₁) · (y ^ k) ∘ π₁
      cx : Converges xs ((b ∘ ⟨ γ , k ⟩ - P γ k Nn) · y ^ k)
      cx = limit-· (limit-− (limit-shift Nn (limit-stable ⟨ γ , k ⟩ cb)) (limit-const _)) (limit-const _)
      pt : ∀ {D} (e : D ⇒ E) (j : D ⇒ N) →
           W ((K ∘ γ · q ^ (Nn ℕ.+ k) · ι₁) ∘ e) (xs ∘ ⟨ e , j ⟩) ((0# ∘ π₁) ∘ ⟨ e , j ⟩)
      pt {D} e j = within-resp eqε eqx (⟺ (assoc ○ ∘-0 _))
        (fin (γ ∘ e) (k ∘ e) (Nn ∘ e) j (W∘ e wy) (0≤∘ e 0≤q) (<-resp-≈ refl (∘-1 e) (<-stable e q<1))
             (inv∘ e) (le∘ e le))
        where
        eqε : K ∘ (γ ∘ e) · (q ∘ e) ^ (Nn ∘ e ℕ.+ k ∘ e) · ι₁ ∘ e ≈ (K ∘ γ · q ^ (Nn ℕ.+ k) · ι₁) ∘ e
        eqε = ⟺ (∘-· _ _ _ ○ H.*-congʳ D (∘-· _ _ _ ○ H.*-cong D assoc (^-∘ q _ e ○ ^-cong₂ refl (ℕ.∘-+ _ _ _))))
        eqx : (P (γ ∘ e) (k ∘ e) (Nn ∘ e ℕ.+ j) - P (γ ∘ e) (k ∘ e) (Nn ∘ e)) · (y ∘ e) ^ (k ∘ e) ≈ xs ∘ ⟨ e , j ⟩
        eqx = ⟺ (∘-· _ _ _ ○ H.*-cong D
                  (∘-− _ _ _ ○ H.+-cong D
                     (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂)))
                      ○ pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ⟨⟩∘ identityˡ))
                     (H.-‿cong D (pullʳ project₁ ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ ⟨⟩∘ refl))))
                  (pullʳ project₁ ○ ^-∘ y k e))

    -- b has radius ρ for 0 < ρ, t + ρ < r
    radius′ : ∀ {ρ : Γ ⇒ C} → 0# < ρ → t + ρ < r → IsRadius b ρ
    radius′ {ρ} 0<ρ tρ<r = mkRadius 0<ρ (K · ι₁) bnd
      where
      q : Γ ⇒ C
      q = (t + ρ) · ρr
      0≤q : 0# ≤ q
      0≤q = 0≤-· (≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F 0≤t (<⇒≤ 0<ρ))) 0≤ρr
      q<1 : q < 1#
      q<1 = <-resp-≈ refl rρ (·-monoʳ-< F (inv-pos F (radius-pos R) rρ) tρ<r)
      τ : Σ[ ι₁ ∈ Γ ⇒ C ] (1# - q) · ι₁ ≈ 1#
      τ = inverse (#-inr (<⇒0<- F q<1))
      ι₁ : Γ ⇒ C
      ι₁ = proj₁ τ
      open Geo 0≤q q<1 (proj₂ τ) using (pow≤1; inv-at) renaming (0≤ρ to 0≤ι₁)
      bnd : ∀ {D} (g : D ⇒ Γ) (n : D ⇒ N) → W ((K · ι₁) ∘ g) (b ∘ ⟨ g , n ⟩ · (ρ ∘ g) ^ n) 0#
      bnd {D} g n = within-mono le2 (within-resp refl eqv refl
        (col-tail g n ℕ.zero (within-self (0≤∘ g (<⇒≤ 0<ρ))) (0≤∘ g 0≤q)
                  (<-resp-≈ refl (∘-1 g) (<-stable g q<1)) (inv-at g) leg))
        where
        open RS D
        leg : t ∘ g + ρ ∘ g ≤ q ∘ g · r ∘ g
        leg = ≤-resp-≈ F refl (⟺ (H.*-congʳ D (∘-· _ _ g)
                  ○ solve 3 (λ A P R → (A :* P) :* R := A :* (R :* P)) refl _ _ _
                  ○ H.*-congˡ D (·∘-inv rρ g) ○ H.*-identityʳ D _ ○ ∘-+ _ _ _)) ≤-refl
        eqv : (b ∘ ⟨ g , n ⟩ - P g n ℕ.zero) · (ρ ∘ g) ^ n ≈ b ∘ ⟨ g , n ⟩ · (ρ ∘ g) ^ n
        eqv = H.*-congʳ D (H.+-congˡ D (H.-‿cong D (psum-zero rt ⟨ g , n ⟩)) ○ minus0 _)
        le2 : K ∘ g · (q ∘ g) ^ (ℕ.zero ℕ.+ n) · ι₁ ∘ g ≤ (K · ι₁) ∘ g
        le2 = ≤-resp-≈ F refl (⟺ (∘-· K ι₁ g))
          (·-monoʳ-≤ (0≤∘ g 0≤ι₁) (≤-resp-≈ F refl (H.*-identityʳ D _)
            (·-monoˡ-≤ (0≤∘ g 0≤K) (≤-resp-≈ F (pow-at q g (ℕ.zero ℕ.+ n)) refl (pow≤1 g (ℕ.zero ℕ.+ n))))))
