{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Re-centring the sum (the analysis behind Recentre.recentre).
--
-- For |x − a| ≤ ρ, t + ρ < r and q = (t + ρ)/r, the triangle
--   Σ_{k<M} (Σ_{n<M−k} rtermC) (x − a)ᵏ = Σ_{m<M} cₘ xᵐ
-- holds by induction on M (the new diagonal is the binomial theorem),
-- and by RecentreCore.col-tail the difference from Σ_{k<M} bₖ (x − a)ᵏ
-- is at most M K qᴹ / (1 − q) → 0.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.RecentreSum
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
open import Reals.Analysis.RecentreCore regular extensive pnno F M using (rtermC; col-tail)
open import Reals.Analysis.RecentreTriangle regular extensive pnno F M using (Tri; Tri-at; triangle)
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
  0≤∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ h
  0≤∘ h p = ≤-resp-≈ F (∘-0 h) refl (≤-stable h p)

  0<∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# < x → 0# < x ∘ h
  0<∘ h p = <-resp-≈ (∘-0 h) refl (<-stable h p)

  W∘ : ∀ {K x : Γ ⇒ C} (g : Δ ⇒ Γ) → W K x 0# → W (K ∘ g) (x ∘ g) 0#
  W∘ g w = within-resp refl refl (∘-0 g) (within-stable g w)

  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  W-hi : ∀ {s x : Γ ⇒ C} → W s x 0# → x ≤ s
  W-hi {x = x} w = ≤-resp-≈ F (minus0 x) refl (Within.upper w)

  W-lo : ∀ {s x : Γ ⇒ C} → W s x 0# → - s ≤ x
  W-lo {Γ} {x = x} w = ≤-resp-≈ F refl (solve 1 (λ x → :- (con (+ 0) :- x) := x) refl x) (neg-≤ F (Within.lower w))
    where open RS Γ

  ^-cong₂ : ∀ {x y : Δ ⇒ C} {n m : Δ ⇒ N} → x ≈ y → n ≈ m → x ^ n ≈ y ^ m
  ^-cong₂ {n = n} p q = ^-cong n p ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl q)

  ^-+ : ∀ (x : Δ ⇒ C) (m n : Δ ⇒ N) → x ^ (m ℕ.+ n) ≈ x ^ m · x ^ n
  ^-+ x m n = pow-+ x id m n

  rinv : ∀ {r : Γ ⇒ C} → 0# < r → Σ[ ρ ∈ Γ ⇒ C ] r · ρ ≈ 1#
  rinv 0<r = inverse (#-inr 0<r)

  ·∘-inv : ∀ {r ρ : Γ ⇒ C} → r · ρ ≈ 1# → (g : Δ ⇒ Γ) → r ∘ g · ρ ∘ g ≈ 1#
  ·∘-inv {r = r} {ρ} eq g = ⟺ (∘-· r ρ g) ○ (eq ⟩∘⟨refl) ○ ∘-1 g

  𝑎-at : ∀ {A B Y : Obj} {E} (f : A ⇒ Y) (p : E ⇒ A) (k : E ⇒ B) (n : E ⇒ N) →
         (f ∘ π₁ ∘ π₁) ∘ ⟨ ⟨ p , k ⟩ , n ⟩ ≈ f ∘ p
  𝑎-at f p k n = pullʳ (pullʳ project₁ ○ project₁)

  𝑀-at : ∀ {A B : Obj} {E} (p : E ⇒ A) (m : E ⇒ B) (n : E ⇒ N) → (π₂ ∘ π₁) ∘ ⟨ ⟨ p , m ⟩ , n ⟩ ≈ m
  𝑀-at p m n = pullʳ project₁ ○ project₂

------------------------------------------------------------------------
-- Re-centring the sum

module _ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r)
         (a t : Γ ⇒ C) (|a|≤t : W t a 0#) (t<r : t < r)
         (b : Γ ×ᶜ N ⇒ C) (cb : Converges (psum (rtermC c a)) b) (arch : IsArchimedean F) where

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
    P : ∀ {E} (γ : E ⇒ Γ) (k n : E ⇒ N) → E ⇒ C
    P γ k n = psum rt ∘ ⟨ ⟨ γ , k ⟩ , n ⟩

    le∘ : ∀ {E E′} {γ : E ⇒ Γ} {σ q : E ⇒ C} (h : E′ ⇒ E) → t ∘ γ + σ ≤ q · r ∘ γ →
          t ∘ (γ ∘ h) + σ ∘ h ≤ q ∘ h · r ∘ (γ ∘ h)
    le∘ {E′ = E′} h le = ≤-resp-≈ F (∘-+ _ _ _ ○ H.+-congʳ E′ assoc) (∘-· _ _ _ ○ H.*-congˡ E′ assoc) (≤-stable h le)

    At-at : ∀ (d : Γ ×ᶜ N ⇒ C) {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) {E} (e : E ⇒ Δ) (M : E ⇒ N) →
            At d g x ∘ ⟨ e , M ⟩ ≈ psum (pterm d) ∘ ⟨ ⟨ g ∘ e , x ∘ e ⟩ , M ⟩
    At-at d g x e M = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ⟨⟩∘ identityˡ)

  -- Σₖ bₖ (x − a)ᵏ has the limit of Σₘ cₘ xᵐ
  recentre′ : ∀ (g : Δ ⇒ Γ) {ρ x l : Δ ⇒ C} → W ρ x (a ∘ g) → t ∘ g + ρ < r ∘ g →
              Converges (At c g x) l → Converges (At b g (x - a ∘ g)) l
  recentre′ {Δ} g {ρ} {x} {l} wx le conv =
    limit-resp {x = Dseq + At c g x} {At b g (x - a ∘ g)} {0# + l} {l} fin-eq (H.+-identityˡ Δ l)
      (limit-+ {x = Dseq} {At c g x} {0#} {l} dlim conv)
    where
    h : Δ ⇒ C
    h = x - a ∘ g
    wh : W ρ h 0#
    wh = to within-0 wx
    0≤ρ : 0# ≤ ρ
    0≤ρ = within-nonneg wh
    rg : r ∘ g · ρr ∘ g ≈ 1#
    rg = ·∘-inv rρ g
    q : Δ ⇒ C
    q = (t ∘ g + ρ) · ρr ∘ g
    0≤q : 0# ≤ q
    0≤q = 0≤-· (≤-resp-≈ F (H.+-identityʳ Δ 0#) refl (+-mono-≤ F (0≤∘ g 0≤t) 0≤ρ)) (0≤∘ g 0≤ρr)
    q<1 : q < 1#
    q<1 = <-resp-≈ refl rg (·-monoʳ-< F (0<∘ g (inv-pos F (radius-pos R) rρ)) le)
    τ : Σ[ ι₁ ∈ Δ ⇒ C ] (1# - q) · ι₁ ≈ 1#
    τ = inverse (#-inr (<⇒0<- F q<1))
    ι₁ : Δ ⇒ C
    ι₁ = proj₁ τ
    open Geo 0≤q q<1 (proj₂ τ) using (pow≤1; inv-at) renaming (0≤ρ to 0≤ι₁)
    leq : t ∘ g + ρ ≤ q · r ∘ g
    leq = ≤-resp-≈ F refl (⟺ (solve 3 (λ A P R → (A :* P) :* R := A :* (R :* P)) refl _ _ _
                             ○ H.*-congˡ Δ rg ○ H.*-identityʳ Δ _)) ≤-refl
      where open RS Δ
    KI : Δ ⇒ C
    KI = K ∘ g · ι₁


    S Df : (Δ ×ᶜ N) ×ᶜ N ⇒ C
    S = b ∘ ⟨ g ∘ π₁ ∘ π₁ , π₂ ⟩ · (h ∘ π₁ ∘ π₁) ^ π₂
    Df = S + ((- 1#) ∘ π₁) · Tri a g x

    pw : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) → ((h ∘ π₁ ∘ π₁) ^ π₂) ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ (h ∘ d) ^ k
    pw d M k = ^-∘ _ π₂ _ ○ ^-cong₂ (𝑎-at h d M k) project₂
    S-at : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) → S ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ b ∘ ⟨ g ∘ d , k ⟩ · (h ∘ d) ^ k
    S-at {E} d M k = ∘-· _ _ _ ○ H.*-cong E (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (𝑎-at g d M k) project₂)) (pw d M k)
    Df-at : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) →
            Df ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ (b ∘ ⟨ g ∘ d , k ⟩ - P (g ∘ d) k (M ℕ.∸ k)) · (h ∘ d) ^ k
    Df-at {E} d M k = ∘-+ _ _ _
      ○ H.+-cong E (S-at d M k) (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ ∘-- 1# _ ○ H.-‿cong E (∘-1 _)) (Tri-at a g x d M k))
      ○ solve 3 (λ B Q Y → B :* Y :+ (:- con (+ 1)) :* (Q :* Y) := (B :- Q) :* Y) refl _ _ _
      where open RS E

    -- the difference, as one sum
    Dseq : Δ ×ᶜ N ⇒ C
    Dseq = At b g h - At c g x
    D-sum : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) → psum Df ∘ ⟨ ⟨ e , M ⟩ , M ⟩ ≈ Dseq ∘ ⟨ e , M ⟩
    D-sum {E} e M = psum-+ S _ ⟨ e , M ⟩ M
      ○ H.+-cong E Ssum (psum-scale (- 1#) (Tri a g x) ⟨ e , M ⟩ M
                          ○ H.*-congʳ E (∘-- 1# _ ○ H.-‿cong E (∘-1 _))
                          ○ solve 1 (λ X → (:- con (+ 1)) :* X := :- X) refl _
                          ○ H.-‿cong E (triangle a g x e M))
      ○ ⟺ (∘-− _ _ _)
      where
      open RS E
      Ssum : psum S ∘ ⟨ ⟨ e , M ⟩ , M ⟩ ≈ At b g h ∘ ⟨ e , M ⟩
      Ssum = psum-cong S (pterm b) ⟨ e , M ⟩ ⟨ g ∘ e , h ∘ e ⟩
          (λ h′ i → (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ S-at (e ∘ h′) (M ∘ h′) i
                    ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ assoc assoc) refl)
                         ○ pterm-at b (g ∘ (e ∘ h′)) (h ∘ (e ∘ h′)) i))
          M
        ○ ⟺ (At-at b g h e M)

    fin-eq : Dseq + At c g x ≈ At b g (x - a ∘ g)
    fin-eq = solve 2 (λ A B → (A :- B) :+ B := A) refl _ _
      where open RS (Δ ×ᶜ N)
    -- termwise: |(bₖ − Σ_{n<M−k} rt) hᵏ| ≤ K q^M / (1 − q)
    Kq : Δ ×ᶜ N ⇒ C
    Kq = KI ∘ π₁ · pow q
    dom : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) {E′} (h′ : E′ ⇒ E) (i : E′ ⇒ N) →
          W ((Kq ∘ π₁) ∘ ⟨ ⟨ e , M ⟩ ∘ h′ , i ⟩) (Df ∘ ⟨ ⟨ e , M ⟩ ∘ h′ , i ⟩) 0#
    dom e M {E′} h′ i = within-resp eqε eqx refl (within-mono le′
        (col-tail R a t |a|≤t t<r b cb (g ∘ d) i (Mm ℕ.∸ i) {ρ ∘ d} {h ∘ d} {q ∘ d} {ι₁ ∘ d}
          (W∘ d wh) (0≤∘ d 0≤q) (<-resp-≈ refl (∘-1 d) (<-stable d q<1)) (inv-at d) (le∘ d leq)))
      where
      open RS E′
      d : E′ ⇒ Δ
      d = e ∘ h′
      Mm : E′ ⇒ N
      Mm = M ∘ h′
      pw≤ : (q ∘ d) ^ ((Mm ℕ.∸ i) ℕ.+ i) ≤ (q ∘ d) ^ Mm
      pw≤ = ≤-resp-≈ F (⟺ (^-cong₂ refl (ℕ.∸-+-sym Mm i) ○ ^-+ (q ∘ d) (i ℕ.∸ Mm) Mm)) (H.*-identityˡ E′ _)
        (·-monoʳ-≤ (pow-nonneg (0≤∘ d 0≤q) Mm) (≤-resp-≈ F (pow-at q d _) refl (pow≤1 d (i ℕ.∸ Mm))))
      le′ : K ∘ (g ∘ d) · (q ∘ d) ^ ((Mm ℕ.∸ i) ℕ.+ i) · ι₁ ∘ d ≤ K ∘ (g ∘ d) · (q ∘ d) ^ Mm · ι₁ ∘ d
      le′ = ·-monoʳ-≤ (0≤∘ d 0≤ι₁) (·-monoˡ-≤ (0≤∘ (g ∘ d) 0≤K) pw≤)
      eqε : K ∘ (g ∘ d) · (q ∘ d) ^ Mm · ι₁ ∘ d ≈ (Kq ∘ π₁) ∘ ⟨ ⟨ e , M ⟩ ∘ h′ , i ⟩
      eqε = ⟺ (pullʳ project₁ ○ (refl⟩∘⟨ ⟨⟩∘) ○ ∘-· _ _ _
               ○ H.*-cong E′ (pullʳ project₁ ○ ∘-· _ _ _ ○ H.*-congʳ E′ assoc) (pow-at q d Mm)
               ○ solve 3 (λ A B Q → (A :* B) :* Q := (A :* Q) :* B) refl _ _ _)
      eqx : (b ∘ ⟨ g ∘ d , i ⟩ - P (g ∘ d) i (Mm ℕ.∸ i)) · (h ∘ d) ^ i ≈ Df ∘ ⟨ ⟨ e , M ⟩ ∘ h′ , i ⟩
      eqx = ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ Df-at d Mm i)

    Z : Δ ×ᶜ N ⇒ C
    Z = KI ∘ π₁ · (ι ∘ π₂ · pow q)
    bnd : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) → W (Z ∘ ⟨ e , M ⟩) (Dseq ∘ ⟨ e , M ⟩) 0#
    bnd {E} e M = within-resp eqZ (D-sum e M) refl (psum-dominate Df (Kq ∘ π₁) ⟨ e , M ⟩ ⟨ e , M ⟩ (dom e M) M)
      where
      open RS E
      eqZ : psum (Kq ∘ π₁) ∘ ⟨ ⟨ e , M ⟩ , M ⟩ ≈ Z ∘ ⟨ e , M ⟩
      eqZ = psum-const Kq ⟨ e , M ⟩ M ○ H.*-congˡ E (∘-· _ _ _)
        ○ ⟺ (∘-· _ _ _ ○ H.*-congˡ E (∘-· _ _ _ ○ H.*-congʳ E (pullʳ project₂))
             ○ solve 3 (λ A I Q → A :* (I :* Q) := I :* (A :* Q)) refl _ _ _)
    zlim : Converges Z 0#
    zlim = limit-resp refl (H.zeroʳ Δ KI) (limit-· (limit-const KI) (npow-vanish arch 0≤q q<1 (proj₂ τ)))
    dlim : Converges Dseq 0#
    dlim = limit-squeeze {x = - Z} {y = Dseq} {z = Z} (limit-resp refl (solve 1 (λ u → :- con (+ 0) := con (+ 0)) refl 0#) (limit-neg zlim))
      zlim (λ e M → ≤-resp-≈ F (⟺ (∘-- Z _)) refl (W-lo (bnd e M)) , W-hi (bnd e M))
      where open RS Δ
