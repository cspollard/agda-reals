{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The triangle identity behind Recentre.recentre: with h = x − a,
--
--   Σ_{k<M} (Σ_{n<M−k} rtermC c a) hᵏ = Σ_{m<M} cₘ xᵐ      (triangle)
--
-- by induction on M; the new diagonal Σ_{k≤M} B (M − k, k) c_M a^{M−k} hᵏ
-- is c_M (a + h)^M by the binomial theorem (Binomial.Conv).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.RecentreTriangle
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
open import Reals.Analysis.RecentreCore regular extensive pnno F M using (rtermC; rterm-at)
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
-- The triangle

module _ {c : Γ ×ᶜ N ⇒ C} (a : Γ ⇒ C) {Δ : Obj} (g : Δ ⇒ Γ) (x : Δ ⇒ C) where

  private
    rt : (Γ ×ᶜ N) ×ᶜ N ⇒ C
    rt = rtermC c a
    P : ∀ {E} (γ : E ⇒ Γ) (k n : E ⇒ N) → E ⇒ C
    P γ k n = psum rt ∘ ⟨ ⟨ γ , k ⟩ , n ⟩

    At-at : ∀ (d : Γ ×ᶜ N ⇒ C) {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) {E} (e : E ⇒ Δ) (M : E ⇒ N) →
            At d g x ∘ ⟨ e , M ⟩ ≈ psum (pterm d) ∘ ⟨ ⟨ g ∘ e , x ∘ e ⟩ , M ⟩
    At-at d g x e M = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ⟨⟩∘ identityˡ)

    h : Δ ⇒ C
    h = x - a ∘ g

    -- the triangle Σ_{k<M} (Σ_{n<M−k} rt) hᵏ
    T T₂ : (Δ ×ᶜ N) ×ᶜ N ⇒ C
    T = psum rt ∘ ⟨ ⟨ g ∘ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩ · (h ∘ π₁ ∘ π₁) ^ π₂
    T₂ = isz ∘ (π₂ ℕ.∸ π₂ ∘ π₁) · rt ∘ ⟨ ⟨ g ∘ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩ · (h ∘ π₁ ∘ π₁) ^ π₂

    inner : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) →
            ⟨ ⟨ g ∘ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩ ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ ⟨ ⟨ g ∘ d , k ⟩ , M ℕ.∸ k ⟩
    inner d M k = ⟨⟩∘ ○ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ (𝑎-at g d M k) project₂)
                                 (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (𝑀-at d M k) project₂)
    pw : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) → ((h ∘ π₁ ∘ π₁) ^ π₂) ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ (h ∘ d) ^ k
    pw d M k = ^-∘ _ π₂ _ ○ ^-cong₂ (𝑎-at h d M k) project₂

    T-at : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) → T ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ P (g ∘ d) k (M ℕ.∸ k) · (h ∘ d) ^ k
    T-at {E} d M k = ∘-· _ _ _ ○ H.*-cong E (pullʳ (inner d M k)) (pw d M k)
    T₂-at : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) →
            T₂ ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ isz ∘ (k ℕ.∸ M) · rt ∘ ⟨ ⟨ g ∘ d , k ⟩ , M ℕ.∸ k ⟩ · (h ∘ d) ^ k
    T₂-at {E} d M k = ∘-· _ _ _ ○ H.*-cong E
      (∘-· _ _ _ ○ H.*-cong E (pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong project₂ (𝑀-at d M k))) (pullʳ (inner d M k)))
      (pw d M k)
    -- one step of the triangle
    T-step : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) → T ∘ ⟨ ⟨ d , ℕ.suc M ⟩ , k ⟩ ≈ (T + T₂) ∘ ⟨ ⟨ d , M ⟩ , k ⟩
    T-step {E} d M k = T-at d (ℕ.suc M) k ○ H.*-congʳ E (psum-step∸ rt ⟨ g ∘ d , k ⟩ M k)
      ○ H.distribʳ E _ _ _ ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (T-at d M k) (T₂-at d M k))

    -- the new diagonal is a binomial expansion
    module Cv = Conv h (a ∘ g)
    Fc : Δ ×ᶜ N ⇒ C
    Fc = fact ∘ π₂ · c ∘ ⟨ g ∘ π₁ , π₂ ⟩
    Fc-at : ∀ {E} (d : E ⇒ Δ) (m : E ⇒ N) → Fc ∘ ⟨ d , m ⟩ ≈ fact ∘ m · c ∘ ⟨ g ∘ d , m ⟩
    Fc-at {E} d m = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂))

    T₂-cs : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) → T₂ ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ ((Fc ∘ π₁) · Cv.cs) ∘ ⟨ ⟨ d , M ⟩ , k ⟩
    T₂-cs {E} d M k = T₂-at d M k
      ○ H.*-cong E (H.*-congˡ E (rterm-at c a (g ∘ d) k n
                                 ○ H.*-cong E (H.*-congʳ E (binom-at n k)) (pow-term (a ∘ (g ∘ d)) n)))
                   (pow-term (h ∘ d) k)
      ○ solve 9 (λ I F In Ik Cn fn ta fk th →
            (I :* ((((F :* In) :* Ik) :* Cn) :* (fn :* ta))) :* (fk :* th)
              := ((I :* (F :* Cn)) :* (th :* ta)) :* ((fn :* In) :* (fk :* Ik))) refl _ _ _ _ _ _ _ _ _
      ○ H.*-congˡ E (H.*-cong E (fact-ifact n) (fact-ifact k) ○ H.*-identityʳ E 1#) ○ H.*-identityʳ E _
      ○ H.*-congʳ E (H.*-congˡ E (⟺ (Fc-at d (n ℕ.+ k)) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-+-sym M k)))
                     ○ isz-collapse Fc d (k ℕ.∸ M) M)
      ○ solve 4 (λ I G th ta → (I :* G) :* (th :* ta) := G :* (th :* (I :* ta))) refl _ _ _ _
      ○ ⟺ rhs
      where
      open RS E
      n : E ⇒ N
      n = M ℕ.∸ k
      rhs : ((Fc ∘ π₁) · Cv.cs) ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈
            Fc ∘ ⟨ d , M ⟩ · (term ∘ ⟨ h ∘ d , k ⟩ · (isz ∘ (k ℕ.∸ M) · term ∘ ⟨ a ∘ (g ∘ d) , n ⟩))
      rhs = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₁)
        (Cv.cs-pt ⟨ d , M ⟩ k ○ H.*-cong E (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ project₁) refl)
           (H.*-cong E (refl⟩∘⟨ ℕ.∸-cong refl project₂)
                       (refl⟩∘⟨ ⟨⟩-cong₂ ((refl⟩∘⟨ project₁) ○ assoc) (ℕ.∸-cong project₂ refl))))

    T₂-sum : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) →
             psum T₂ ∘ ⟨ ⟨ e , M ⟩ , ℕ.suc M ⟩ ≈ c ∘ ⟨ g ∘ e , M ⟩ · (x ∘ e) ^ M
    T₂-sum {E} e M =
      psum-cong T₂ ((Fc ∘ π₁) · Cv.cs) ⟨ e , M ⟩ ⟨ e , M ⟩
        (λ h′ i → (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ T₂-cs (e ∘ h′) (M ∘ h′) i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ ⟨⟩∘) refl))
        (ℕ.suc M)
      ○ psum-scale Fc Cv.cs ⟨ e , M ⟩ (ℕ.suc M)
      ○ H.*-cong E (Fc-at e M) (Cv.binomial e M ○ (refl⟩∘⟨ ⟨⟩-cong₂ xe refl))
      ○ solve 3 (λ Fm Cm Tm → (Fm :* Cm) :* Tm := Cm :* (Fm :* Tm)) refl _ _ _
      ○ H.*-congˡ E (⟺ (pow-term (x ∘ e) M))
      where
      open RS E
      xe : h ∘ e + (a ∘ g) ∘ e ≈ x ∘ e
      xe = H.+-congʳ E (∘-− _ _ _) ○ solve 2 (λ X Y → (X :- Y) :+ Y := X) refl _ _

    -- the triangle identity
    U : Δ ×ᶜ N ⇒ C
    U = psum T ∘ ⟨ id , π₂ ⟩
    U-at : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) → U ∘ ⟨ e , M ⟩ ≈ psum T ∘ ⟨ ⟨ e , M ⟩ , M ⟩
    U-at e M = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ project₂)
    tri : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) → U ∘ ⟨ e , M ⟩ ≈ At c g x ∘ ⟨ e , M ⟩
    tri = ≈-ind U (At c g x) base step
      where
      base : ∀ {E} (e : E ⇒ Δ) → U ∘ ⟨ e , ℕ.zero ⟩ ≈ At c g x ∘ ⟨ e , ℕ.zero ⟩
      base e = U-at e ℕ.zero ○ psum-zero T _ ○ ⟺ (At-at c g x e ℕ.zero ○ psum-zero (pterm c) _)
      step : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) → U ∘ ⟨ e , M ⟩ ≈ At c g x ∘ ⟨ e , M ⟩ →
             U ∘ ⟨ e , ℕ.suc M ⟩ ≈ At c g x ∘ ⟨ e , ℕ.suc M ⟩
      step {E} e M ih = U-at e (ℕ.suc M)
        ○ psum-cong T (T + T₂) ⟨ e , ℕ.suc M ⟩ ⟨ e , M ⟩
            (λ h′ i → (refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ refl (ℕ.∘-suc M h′)) refl)
                      ○ T-step (e ∘ h′) (M ∘ h′) i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ ⟨⟩∘) refl))
            (ℕ.suc M)
        ○ psum-+ T T₂ ⟨ e , M ⟩ (ℕ.suc M)
        ○ H.+-cong E (psum-suc T ⟨ e , M ⟩ M ○ H.+-congˡ E diag ○ H.+-identityʳ E _) (T₂-sum e M)
        ○ H.+-cong E (⟺ (U-at e M) ○ ih ○ At-at c g x e M) (⟺ (pterm-at c (g ∘ e) (x ∘ e) M))
        ○ ⟺ (At-at c g x e (ℕ.suc M) ○ psum-suc (pterm c) ⟨ g ∘ e , x ∘ e ⟩ M)
        where
        diag : T ∘ ⟨ ⟨ e , M ⟩ , M ⟩ ≈ 0#
        diag = T-at e M M ○ H.*-congʳ E ((refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-self M)) ○ psum-zero rt _) ○ H.zeroˡ E _

  -- Tri ((d, M), k) = (Σ_{n<M−k} rtermC c a) hᵏ
  Tri : (Δ ×ᶜ N) ×ᶜ N ⇒ C
  Tri = T

  Tri-at : ∀ {E} (d : E ⇒ Δ) (M k : E ⇒ N) →
           Tri ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ psum (rtermC c a) ∘ ⟨ ⟨ g ∘ d , k ⟩ , M ℕ.∸ k ⟩ · ((x - a ∘ g) ∘ d) ^ k
  Tri-at = T-at

  triangle : ∀ {E} (e : E ⇒ Δ) (M : E ⇒ N) → psum Tri ∘ ⟨ ⟨ e , M ⟩ , M ⟩ ≈ At c g x ∘ ⟨ e , M ⟩
  triangle e M = ⟺ (U-at e M) ○ tri e M
