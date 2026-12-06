{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Cauchy product of sequences: definitions and exact identities
-- (cprod-comm, cprod-triangle, cprod-gap, pow-+, psum-const). The
-- estimates are in CauchyProduct, which re-exports this module; the two
-- are split to keep each check under the memory budget.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.CauchyProductCore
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
-- The Cauchy product

conv : (u v : A ×ᶜ N ⇒ C) → (A ×ᶜ N) ×ᶜ N ⇒ C
conv u v = u ∘ (π₁ ⁂ id) · v ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩

cprod : (u v : A ×ᶜ N ⇒ C) → A ×ᶜ N ⇒ C
cprod u v = psum (conv u v) ∘ ⟨ id , ℕ.suc π₂ ⟩

conv-pt : ∀ (u v : A ×ᶜ N ⇒ C) {E} (b : E ⇒ A ×ᶜ N) (i : E ⇒ N) →
          conv u v ∘ ⟨ b , i ⟩ ≈ u ∘ ⟨ π₁ ∘ b , i ⟩ · v ∘ ⟨ π₁ ∘ b , π₂ ∘ b ℕ.∸ i ⟩
conv-pt u v {E} b i = ∘-· _ _ _ ○ H.*-cong E (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))
  (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (pullʳ project₁) project₂)))

conv-at : ∀ (u v : A ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (n i : E ⇒ N) →
          conv u v ∘ ⟨ ⟨ a , n ⟩ , i ⟩ ≈ u ∘ ⟨ a , i ⟩ · v ∘ ⟨ a , n ℕ.∸ i ⟩
conv-at u v {E} a n i = conv-pt u v ⟨ a , n ⟩ i
  ○ H.*-cong E (refl⟩∘⟨ ⟨⟩-cong₂ project₁ refl) (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.∸-cong project₂ refl))

cprod-at : ∀ (u v : A ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (n : E ⇒ N) →
           cprod u v ∘ ⟨ a , n ⟩ ≈ psum (conv u v) ∘ ⟨ ⟨ a , n ⟩ , ℕ.suc n ⟩
cprod-at u v a n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (ℕ.∘-suc _ _ ○ ℕ.suc-cong project₂))

------------------------------------------------------------------------
-- Reindexing

-- Sums to n + 1 of summands that agree when i ≤ n.
psum-upto : ∀ (f g : (A ×ᶜ N) ×ᶜ N ⇒ C) →
  (∀ {E} (a : E ⇒ A) (k i : E ⇒ N) → f ∘ ⟨ ⟨ a , k ℕ.+ i ⟩ , i ⟩ ≈ g ∘ ⟨ ⟨ a , k ℕ.+ i ⟩ , i ⟩) →
  ∀ {E} (a : E ⇒ A) (n : E ⇒ N) → psum f ∘ ⟨ ⟨ a , n ⟩ , ℕ.suc n ⟩ ≈ psum g ∘ ⟨ ⟨ a , n ⟩ , ℕ.suc n ⟩
psum-upto f g eq {E} a n = psum-suc f ⟨ a , n ⟩ n
  ○ H.+-cong E (psum-bounded f g (λ a i k → eq a (ℕ.suc k) i) a n) last
  ○ ⟺ (psum-suc g ⟨ a , n ⟩ n)
  where
  pt : ⟨ ⟨ a , n ⟩ , n ⟩ ≈ ⟨ ⟨ a , ℕ.zero ℕ.+ n ⟩ , n ⟩
  pt = ⟨⟩-cong₂ (⟨⟩-cong₂ refl (⟺ (ℕ.+-identityˡ n))) refl
  last : f ∘ ⟨ ⟨ a , n ⟩ , n ⟩ ≈ g ∘ ⟨ ⟨ a , n ⟩ , n ⟩
  last = (refl⟩∘⟨ pt) ○ eq a ℕ.zero n ○ (refl⟩∘⟨ ⟺ pt)

-- Σ_{i<n+1} wᵢ = Σ_{i<n+1} w_{n−i}
rev : (w : A ×ᶜ N ⇒ C) → (A ×ᶜ N) ×ᶜ N ⇒ C
rev w = w ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩

rev-pt : ∀ (w : A ×ᶜ N ⇒ C) {E} (b : E ⇒ A ×ᶜ N) (i : E ⇒ N) →
         rev w ∘ ⟨ b , i ⟩ ≈ w ∘ ⟨ π₁ ∘ b , π₂ ∘ b ℕ.∸ i ⟩
rev-pt w b i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (pullʳ project₁) project₂))

psum-rev : ∀ (w : A ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (n : E ⇒ N) →
           psum w ∘ ⟨ a , ℕ.suc n ⟩ ≈ psum (rev w) ∘ ⟨ ⟨ a , n ⟩ , ℕ.suc n ⟩
psum-rev {A} w a n = ⟺ (U-pt a n) ○ ≈-ind U V base step a n ○ V-pt a n
  where
  U V : A ×ᶜ N ⇒ C
  U = psum w ∘ ⟨ π₁ , ℕ.suc π₂ ⟩
  V = psum (rev w) ∘ ⟨ id , ℕ.suc π₂ ⟩
  U-pt : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ psum w ∘ ⟨ b , ℕ.suc n ⟩
  U-pt b n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-suc _ _ ○ ℕ.suc-cong project₂))
  V-pt : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → V ∘ ⟨ b , n ⟩ ≈ psum (rev w) ∘ ⟨ ⟨ b , n ⟩ , ℕ.suc n ⟩
  V-pt b n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (ℕ.∘-suc _ _ ○ ℕ.suc-cong project₂))
  r-at : ∀ {E} (b : E ⇒ A) (n i : E ⇒ N) → rev w ∘ ⟨ ⟨ b , n ⟩ , i ⟩ ≈ w ∘ ⟨ b , n ℕ.∸ i ⟩
  r-at b n i = rev-pt w ⟨ b , n ⟩ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.∸-cong project₂ refl))
  base : ∀ {E} (b : E ⇒ A) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = U-pt b _ ○ psum-suc w b _
    ○ H.+-cong E (psum-zero w b ○ ⟺ (psum-zero (rev w) _))
                 ((refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.zero-∸ ℕ.zero))) ○ ⟺ (r-at b ℕ.zero ℕ.zero))
    ○ ⟺ (V-pt b _ ○ psum-suc (rev w) _ _)
  step : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≈ V ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = U-pt b _ ○ psum-suc w b _ ○ H.+-comm E _ _
    ○ H.+-cong E ((refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.∸-zeroʳ _))) ○ ⟺ (r-at b (ℕ.suc n) ℕ.zero))
                 (⟺ (U-pt b n) ○ ih ○ V-pt b n ○ ⟺ shifted)
    ○ ⟺ (V-pt b _ ○ psum-shift (rev w) ⟨ b , ℕ.suc n ⟩ (ℕ.suc n))
    where
    shifted : psum (rev w ∘ ⟨ π₁ , ℕ.suc π₂ ⟩) ∘ ⟨ ⟨ b , ℕ.suc n ⟩ , ℕ.suc n ⟩ ≈
              psum (rev w) ∘ ⟨ ⟨ b , n ⟩ , ℕ.suc n ⟩
    shifted = psum-cong (rev w ∘ ⟨ π₁ , ℕ.suc π₂ ⟩) (rev w) ⟨ b , ℕ.suc n ⟩ ⟨ b , n ⟩
      (λ h i → pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂))
             ○ (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ r-at (b ∘ h) _ _
             ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong (ℕ.∘-suc _ _) refl ○ ℕ.suc-∸ _ _))
             ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ r-at (b ∘ h) _ _))
      (ℕ.suc n)

cprod-comm : ∀ (u v : A ×ᶜ N ⇒ C) → cprod u v ≈ cprod v u
cprod-comm {A} u v = ext λ {E} a n → cprod-at u v a n
  ○ psum-rev (conv u v) ⟨ a , n ⟩ n
  ○ psum-cong (rev (conv u v)) R ⟨ ⟨ a , n ⟩ , n ⟩ ⟨ a , n ⟩ re (ℕ.suc n)
  ○ psum-upto R (conv v u) eq a n
  ○ ⟺ (cprod-at v u a n)
  where
  R : (A ×ᶜ N) ×ᶜ N ⇒ C
  R = conv u v ∘ ⟨ π₁ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩
  re : ∀ {E D} {a : E ⇒ A} {n : E ⇒ N} (h : D ⇒ E) (i : D ⇒ N) →
       rev (conv u v) ∘ ⟨ ⟨ ⟨ a , n ⟩ , n ⟩ ∘ h , i ⟩ ≈ R ∘ ⟨ ⟨ a , n ⟩ ∘ h , i ⟩
  re {a = a} {n} h i = rev-pt (conv u v) _ i
    ○ (refl⟩∘⟨ ⟨⟩-cong₂ (pullˡ project₁) (ℕ.∸-cong (pullˡ project₂ ○ ⟺ (pullˡ project₂)) refl))
    ○ ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (pullʳ project₁) project₂)))
  eq : ∀ {E} (a : E ⇒ A) (k i : E ⇒ N) →
       R ∘ ⟨ ⟨ a , k ℕ.+ i ⟩ , i ⟩ ≈ conv v u ∘ ⟨ ⟨ a , k ℕ.+ i ⟩ , i ⟩
  eq {E} a k i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (pullʳ project₁ ○ project₂) project₂))
    ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ki∸i k i)) ○ conv-at u v a _ k
    ○ H.*-cong E refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ki∸k k i)) ○ H.*-comm E _ _
    ○ H.*-cong E refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ki∸i k i))) ○ ⟺ (conv-at v u a _ i)

------------------------------------------------------------------------
-- The product of partial sums

-- gap-term u v ((a, n), i) = uᵢ (V_n − V_{n−i}),  V = psum v
gap-term : (u v : A ×ᶜ N ⇒ C) → (A ×ᶜ N) ×ᶜ N ⇒ C
gap-term u v = u ∘ (π₁ ⁂ id) · (psum v ∘ π₁ - rev (psum v))

gap-at : ∀ (u v : A ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (n i : E ⇒ N) →
         gap-term u v ∘ ⟨ ⟨ a , n ⟩ , i ⟩ ≈ u ∘ ⟨ a , i ⟩ · (psum v ∘ ⟨ a , n ⟩ - psum v ∘ ⟨ a , n ℕ.∸ i ⟩)
gap-at u v {E} a n i = ∘-· _ _ _ ○ H.*-cong E (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ project₁ identityˡ))
  (∘-− _ _ _ ○ H.+-cong E (pullʳ project₁)
     (H.-‿cong E (rev-pt (psum v) ⟨ a , n ⟩ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.∸-cong project₂ refl)))))

-- Σ_{k<n} (u ⋆ v)ₖ = Σ_{i<n} uᵢ V_{n−i}
cprod-triangle : ∀ (u v : A ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (n : E ⇒ N) →
                 psum (cprod u v) ∘ ⟨ a , n ⟩ ≈ psum (conv u (psum v)) ∘ ⟨ ⟨ a , n ⟩ , n ⟩
cprod-triangle {A} u v a n = ≈-ind (psum (cprod u v)) Vt base step a n ○ Vt-pt a n
  where
  Cf : (A ×ᶜ N) ×ᶜ N ⇒ C
  Cf = conv u (psum v)
  Vt : A ×ᶜ N ⇒ C
  Vt = psum Cf ∘ ⟨ id , π₂ ⟩
  Vt-pt : ∀ {E} (b : E ⇒ A) (k : E ⇒ N) → Vt ∘ ⟨ b , k ⟩ ≈ psum Cf ∘ ⟨ ⟨ b , k ⟩ , k ⟩
  Vt-pt b k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ project₂)
  -- the summand at bound k + 1, with parameter (a, k)
  f : (A ×ᶜ N) ×ᶜ N ⇒ C
  f = Cf ∘ ⟨ ⟨ π₁ ∘ π₁ , ℕ.suc (π₂ ∘ π₁) ⟩ , π₂ ⟩
  f-pt : ∀ {E} (c : E ⇒ A ×ᶜ N) (i : E ⇒ N) → f ∘ ⟨ c , i ⟩ ≈ Cf ∘ ⟨ ⟨ π₁ ∘ c , ℕ.suc (π₂ ∘ c) ⟩ , i ⟩
  f-pt c i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-suc _ _ ○ ℕ.suc-cong (pullʳ project₁))) project₂)
  sk∸ : ∀ {E} (k i : E ⇒ N) → ℕ.suc (k ℕ.+ i) ℕ.∸ i ≈ ℕ.suc k
  sk∸ k i = ℕ.∸-cong (⟺ (ℕ.+-sucˡ k i)) refl ○ ℕ.+-∸ (ℕ.suc k) i
  eq : ∀ {E} (a : E ⇒ A) (k i : E ⇒ N) →
       f ∘ ⟨ ⟨ a , k ℕ.+ i ⟩ , i ⟩ ≈ (Cf + conv u v) ∘ ⟨ ⟨ a , k ℕ.+ i ⟩ , i ⟩
  eq {E} a k i = f-pt _ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩-cong₂ project₁ (ℕ.suc-cong project₂)) refl)
    ○ conv-at u (psum v) a _ i
    ○ H.*-congˡ E ((refl⟩∘⟨ ⟨⟩-cong₂ refl (sk∸ k i)) ○ psum-suc v a k) ○ H.distribˡ E _ _ _
    ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (conv-at u (psum v) a _ i ○ H.*-congˡ E (refl⟩∘⟨ ⟨⟩-cong₂ refl (ki∸i k i)))
                                 (conv-at u v a _ i ○ H.*-congˡ E (refl⟩∘⟨ ⟨⟩-cong₂ refl (ki∸i k i))))
  base : ∀ {E} (b : E ⇒ A) → psum (cprod u v) ∘ ⟨ b , ℕ.zero ⟩ ≈ Vt ∘ ⟨ b , ℕ.zero ⟩
  base b = psum-zero _ b ○ ⟺ (Vt-pt b _ ○ psum-zero _ _)
  step : ∀ {E} (b : E ⇒ A) (k : E ⇒ N) → psum (cprod u v) ∘ ⟨ b , k ⟩ ≈ Vt ∘ ⟨ b , k ⟩ →
         psum (cprod u v) ∘ ⟨ b , ℕ.suc k ⟩ ≈ Vt ∘ ⟨ b , ℕ.suc k ⟩
  step {E} b k ih = psum-suc (cprod u v) b k ○ H.+-cong E (ih ○ Vt-pt b k) (cprod-at u v b k)
    ○ ⟺ (Vt-pt b (ℕ.suc k) ○ big)
    where
    fe : ∀ {D} (h : D ⇒ E) (i : D ⇒ N) → Cf ∘ ⟨ ⟨ b , ℕ.suc k ⟩ ∘ h , i ⟩ ≈ f ∘ ⟨ ⟨ b , k ⟩ ∘ h , i ⟩
    fe h i = (refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ refl (ℕ.∘-suc _ _)) refl)
      ○ ⟺ (f-pt _ i ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩-cong₂ (pullˡ project₁) (ℕ.suc-cong (pullˡ project₂))) refl))
    lastz : Cf ∘ ⟨ ⟨ b , k ⟩ , k ⟩ ≈ 0#
    lastz = conv-at u (psum v) b k k
      ○ H.*-congˡ E ((refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-self k)) ○ psum-zero v b) ○ H.zeroʳ E _
    big : psum Cf ∘ ⟨ ⟨ b , ℕ.suc k ⟩ , ℕ.suc k ⟩ ≈
          psum Cf ∘ ⟨ ⟨ b , k ⟩ , k ⟩ + psum (conv u v) ∘ ⟨ ⟨ b , k ⟩ , ℕ.suc k ⟩
    big = psum-cong Cf f ⟨ b , ℕ.suc k ⟩ ⟨ b , k ⟩ fe (ℕ.suc k)
      ○ psum-upto f (Cf + conv u v) eq b k
      ○ psum-+ Cf (conv u v) ⟨ b , k ⟩ (ℕ.suc k)
      ○ H.+-congʳ E (psum-suc Cf ⟨ b , k ⟩ k ○ H.+-congˡ E lastz ○ H.+-identityʳ E _)

-- Σ_{i<n} uᵢ · Σ_{j<n} vⱼ − Σ_{k<n} (u ⋆ v)ₖ = Σ_{i<n} uᵢ (V_n − V_{n−i})
cprod-gap : ∀ (u v : A ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (n : E ⇒ N) →
            psum u ∘ ⟨ a , n ⟩ · psum v ∘ ⟨ a , n ⟩ - psum (cprod u v) ∘ ⟨ a , n ⟩ ≈
            psum (gap-term u v) ∘ ⟨ ⟨ a , n ⟩ , n ⟩
cprod-gap {A} u v {E} a n = H.+-congʳ E prod ○ H.+-congˡ E (H.-‿cong E (cprod-triangle u v a n))
  ○ fin _ _
  where
  fin : ∀ (G T : E ⇒ C) → (G + T) - T ≈ G
  fin G T = solve 2 (λ G T → (G :+ T) :- T := G) refl G T where open RS E
  u′ : (A ×ᶜ N) ×ᶜ N ⇒ C
  u′ = u ∘ (π₁ ⁂ id)
  mor : (psum v ∘ π₁) · u′ ≈ gap-term u v + conv u (psum v)
  mor = solve 3 (λ P U X → P :* U := U :* (P :- X) :+ U :* X) refl (psum v ∘ π₁) u′ (rev (psum v))
    where open RS ((A ×ᶜ N) ×ᶜ N)
  prod : psum u ∘ ⟨ a , n ⟩ · psum v ∘ ⟨ a , n ⟩ ≈
         psum (gap-term u v) ∘ ⟨ ⟨ a , n ⟩ , n ⟩ + psum (conv u (psum v)) ∘ ⟨ ⟨ a , n ⟩ , n ⟩
  prod = H.*-comm E _ _
    ○ H.*-congˡ E (⟺ (psum-cong u′ u ⟨ a , n ⟩ a (λ h i → pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ (pullˡ project₁) identityˡ)) n))
    ○ ⟺ (psum-scale (psum v) u′ ⟨ a , n ⟩ n)
    ○ psum-cong _ _ ⟨ a , n ⟩ ⟨ a , n ⟩ (λ h i → mor ⟩∘⟨refl) n
    ○ psum-+ (gap-term u v) (conv u (psum v)) ⟨ a , n ⟩ n

------------------------------------------------------------------------
-- Powers and constant sums

pow-+ : ∀ (q : D ⇒ C) {E} (b : E ⇒ D) (m n : E ⇒ N) →
        pow q ∘ ⟨ b , m ℕ.+ n ⟩ ≈ pow q ∘ ⟨ b , m ⟩ · pow q ∘ ⟨ b , n ⟩
pow-+ {D} q {E} b m n =
  (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ project₁) (ℕ.+-cong (⟺ project₂) refl))
  ○ ⟺ (U-pt ⟨ b , m ⟩ n) ○ ≈-ind U V base step ⟨ b , m ⟩ n ○ V-pt ⟨ b , m ⟩ n
  ○ H.*-congˡ E (refl⟩∘⟨ ⟨⟩-cong₂ project₁ refl)
  where
  U V : (D ×ᶜ N) ×ᶜ N ⇒ C
  U = pow q ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩
  V = pow q ∘ π₁ · pow q ∘ (π₁ ⁂ id)
  U-pt : ∀ {E} (c : E ⇒ D ×ᶜ N) (k : E ⇒ N) → U ∘ ⟨ c , k ⟩ ≈ pow q ∘ ⟨ π₁ ∘ c , π₂ ∘ c ℕ.+ k ⟩
  U-pt c k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
  V-pt : ∀ {E} (c : E ⇒ D ×ᶜ N) (k : E ⇒ N) → V ∘ ⟨ c , k ⟩ ≈ pow q ∘ c · pow q ∘ ⟨ π₁ ∘ c , k ⟩
  V-pt {E} c k = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₁) (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))
  base : ∀ {E} (c : E ⇒ D ×ᶜ N) → U ∘ ⟨ c , ℕ.zero ⟩ ≈ V ∘ ⟨ c , ℕ.zero ⟩
  base {E} c = U-pt c _ ○ (refl⟩∘⟨ (⟨⟩-cong₂ refl (ℕ.+-zeroʳ _) ○ g-η))
    ○ ⟺ (H.*-identityʳ E _) ○ H.*-congˡ E (⟺ (pow-zero q _)) ○ ⟺ (V-pt c _)
  step : ∀ {E} (c : E ⇒ D ×ᶜ N) (k : E ⇒ N) → U ∘ ⟨ c , k ⟩ ≈ V ∘ ⟨ c , k ⟩ →
         U ∘ ⟨ c , ℕ.suc k ⟩ ≈ V ∘ ⟨ c , ℕ.suc k ⟩
  step {E} c k ih = U-pt c _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _)) ○ pow-suc q _ _
    ○ H.*-congʳ E (⟺ (U-pt c k) ○ ih ○ V-pt c k) ○ H.*-assoc E _ _ _
    ○ H.*-congˡ E (⟺ (pow-suc q _ k)) ○ ⟺ (V-pt c _)

-- Σ_{i<n} c = n c
psum-const : ∀ (c : A ⇒ C) {E} (p : E ⇒ A) (n : E ⇒ N) → psum (c ∘ π₁) ∘ ⟨ p , n ⟩ ≈ ι ∘ n · c ∘ p
psum-const {A} c p n = ≈-ind (psum (c ∘ π₁)) (ι ∘ π₂ · c ∘ π₁) base step p n ○ V-pt p n
  where
  V-pt : ∀ {E} (b : E ⇒ A) (k : E ⇒ N) → (ι ∘ π₂ · c ∘ π₁) ∘ ⟨ b , k ⟩ ≈ ι ∘ k · c ∘ b
  V-pt {E} b k = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (pullʳ project₁)
  base : ∀ {E} (b : E ⇒ A) → psum (c ∘ π₁) ∘ ⟨ b , ℕ.zero ⟩ ≈ (ι ∘ π₂ · c ∘ π₁) ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = psum-zero _ b ○ ⟺ (V-pt b _ ○ H.*-congʳ E (fromℕᴿ-zero {commutativeRing}) ○ H.zeroˡ E _)
  step : ∀ {E} (b : E ⇒ A) (k : E ⇒ N) →
         psum (c ∘ π₁) ∘ ⟨ b , k ⟩ ≈ (ι ∘ π₂ · c ∘ π₁) ∘ ⟨ b , k ⟩ →
         psum (c ∘ π₁) ∘ ⟨ b , ℕ.suc k ⟩ ≈ (ι ∘ π₂ · c ∘ π₁) ∘ ⟨ b , ℕ.suc k ⟩
  step {E} b k ih = psum-suc _ b k ○ H.+-cong E (ih ○ V-pt b k) (pullʳ project₁)
    ○ ⟺ (V-pt b _ ○ H.*-congʳ E (ι-suc k) ○ H.distribʳ E _ _ _ ○ H.+-congˡ E (H.*-identityˡ E _))

------------------------------------------------------------------------
