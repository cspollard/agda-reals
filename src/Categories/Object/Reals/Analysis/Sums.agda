{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Finite sums: congruence, linearity, reindexing and comparison of
-- partial sums (Series.psum), at a parameter p : D ⇒ A.
--
--   psum-cong      termwise equal summands, possibly at different
--                  parameters, have equal sums
--   psum-+         Σ (u + v) = Σ u + Σ v
--   psum-scale     Σ c u = c Σ u, for c constant in the index
--   psum-shift     Σ_{i<m+1} u i = u 0 + Σ_{i<m} u (i + 1)
--   psum-mono      termwise ≤ gives ≤ of sums
--   psum-dominate  termwise |u i| ≤ v i gives |Σ u| ≤ Σ v
--   psum-extend    Σ_{i<m} u i ≤ Σ_{i<m+j} u i, for u ≥ 0
--
-- psum-bounded: summands that agree for i < n have the same sum Σ_{i<n},
-- for summands that depend on n too. The premise i < n is not a
-- subobject premise: it is stated as n = (k + 1) + i. The proof runs
-- the induction on m along the sums to min (m, n) = m ∸ (m ∸ n), which
-- grow by isz (m + 1 ∸ n) u m, where isz k is 1 at k = 0 and 0 after
-- (isz). The two equations it needs are proved by Order.by-diag, which
-- splits N × N along the diagonal, so no case analysis on i < n.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.Sums
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈; +-mono-≤)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F using (within-resp)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (≈-ind)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-zero; psum-suc; ≤-ind; dominate)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; g-η) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open OF.OrderedField F

private
  variable
    A B D Γ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  ⁂-pt : ∀ {E X} (f : A ×ᶜ N ⇒ X) (p : D ⇒ A) (b : E ⇒ D) (n : E ⇒ N) →
         (f ∘ (p ⁂ id)) ∘ ⟨ b , n ⟩ ≈ f ∘ ⟨ p ∘ b , n ⟩
  ⁂-pt f p b n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

  lift : ∀ {X} (f : A ×ᶜ N ⇒ X) (p : D ⇒ A) (m : D ⇒ N) →
         (f ∘ (p ⁂ id)) ∘ ⟨ id , m ⟩ ≈ f ∘ ⟨ p , m ⟩
  lift f p m = ⁂-pt f p id m ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)

------------------------------------------------------------------------
-- Congruence and linearity

psum-cong : ∀ (u : A ×ᶜ N ⇒ C) (v : B ×ᶜ N ⇒ C) (p : D ⇒ A) (q : D ⇒ B) →
  (∀ {E} (h : E ⇒ D) (i : E ⇒ N) → u ∘ ⟨ p ∘ h , i ⟩ ≈ v ∘ ⟨ q ∘ h , i ⟩) →
  ∀ (m : D ⇒ N) → psum u ∘ ⟨ p , m ⟩ ≈ psum v ∘ ⟨ q , m ⟩
psum-cong {D = D} u v p q eq m = ⟺ (lift (psum u) p m) ○ ≈-ind U V base step id m ○ lift (psum v) q m
  where
  U V : D ×ᶜ N ⇒ C
  U = psum u ∘ (p ⁂ id)
  V = psum v ∘ (q ⁂ id)
  base : ∀ {E} (b : E ⇒ D) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base b = ⁂-pt _ p b _ ○ psum-zero u _ ○ ⟺ (⁂-pt _ q b _ ○ psum-zero v _)
  step : ∀ {E} (b : E ⇒ D) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≈ V ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = ⁂-pt _ p b _ ○ psum-suc u _ _
    ○ H.+-cong E (⟺ (⁂-pt _ p b n) ○ ih ○ ⁂-pt _ q b n) (eq b n)
    ○ ⟺ (⁂-pt _ q b _ ○ psum-suc v _ _)

psum-+ : ∀ (u v : A ×ᶜ N ⇒ C) (p : D ⇒ A) (m : D ⇒ N) →
         psum (u + v) ∘ ⟨ p , m ⟩ ≈ psum u ∘ ⟨ p , m ⟩ + psum v ∘ ⟨ p , m ⟩
psum-+ {A} u v p m = ≈-ind (psum (u + v)) (psum u + psum v) base step p m ○ ∘-+ _ _ _
  where
  base : ∀ {E} (b : E ⇒ A) → psum (u + v) ∘ ⟨ b , ℕ.zero ⟩ ≈ (psum u + psum v) ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = psum-zero _ b ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (psum-zero u b) (psum-zero v b) ○ H.+-identityʳ E 0#)
  step : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → psum (u + v) ∘ ⟨ b , n ⟩ ≈ (psum u + psum v) ∘ ⟨ b , n ⟩ →
         psum (u + v) ∘ ⟨ b , ℕ.suc n ⟩ ≈ (psum u + psum v) ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = psum-suc _ b n ○ H.+-cong E (ih ○ ∘-+ _ _ _) (∘-+ u v _)
    ○ solve 4 (λ P Q a c → (P :+ Q) :+ (a :+ c) := (P :+ a) :+ (Q :+ c)) refl _ _ _ _
    ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (psum-suc u b n) (psum-suc v b n))
    where open RS E

psum-scale : ∀ (c : A ⇒ C) (u : A ×ᶜ N ⇒ C) (p : D ⇒ A) (m : D ⇒ N) →
             psum ((c ∘ π₁) · u) ∘ ⟨ p , m ⟩ ≈ (c ∘ p) · psum u ∘ ⟨ p , m ⟩
psum-scale {A} c u p m =
  ≈-ind (psum ((c ∘ π₁) · u)) ((c ∘ π₁) · psum u) base step p m ○ ∘-· _ _ _ ○ H.*-congʳ _ (pullʳ project₁)
  where
  cb : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → (c ∘ π₁) ∘ ⟨ b , n ⟩ ≈ c ∘ b
  cb b n = pullʳ project₁
  base : ∀ {E} (b : E ⇒ A) → psum ((c ∘ π₁) · u) ∘ ⟨ b , ℕ.zero ⟩ ≈ ((c ∘ π₁) · psum u) ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = psum-zero _ b ○ ⟺ (∘-· _ _ _ ○ H.*-congˡ E (psum-zero u b) ○ H.zeroʳ E _)
  step : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) →
         psum ((c ∘ π₁) · u) ∘ ⟨ b , n ⟩ ≈ ((c ∘ π₁) · psum u) ∘ ⟨ b , n ⟩ →
         psum ((c ∘ π₁) · u) ∘ ⟨ b , ℕ.suc n ⟩ ≈ ((c ∘ π₁) · psum u) ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = psum-suc _ b n
    ○ H.+-cong E (ih ○ ∘-· _ _ _ ○ H.*-congʳ E (cb b n)) (∘-· _ _ _ ○ H.*-congʳ E (cb b n))
    ○ ⟺ (H.distribˡ E _ _ _)
    ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (cb b _) (psum-suc u b n))

------------------------------------------------------------------------
-- Reindexing: split off the first term

psum-shift : ∀ (u : A ×ᶜ N ⇒ C) (p : D ⇒ A) (m : D ⇒ N) →
  psum u ∘ ⟨ p , ℕ.suc m ⟩ ≈ u ∘ ⟨ p , ℕ.zero ⟩ + psum (u ∘ ⟨ π₁ , ℕ.suc π₂ ⟩) ∘ ⟨ p , m ⟩
psum-shift {A} u p m =
  ⟺ (U-pt p m) ○ ≈-ind U V base step p m ○ ∘-+ _ _ _ ○ H.+-congʳ _ (u0-pt p m)
  where
  u′ : A ×ᶜ N ⇒ C
  u′ = u ∘ ⟨ π₁ , ℕ.suc π₂ ⟩
  U V : A ×ᶜ N ⇒ C
  U = psum u ∘ ⟨ π₁ , ℕ.suc π₂ ⟩
  V = u ∘ ⟨ π₁ , ℕ.zero ⟩ + psum u′
  sc-pt : ∀ {E X} (f : A ×ᶜ N ⇒ X) (b : E ⇒ A) (n : E ⇒ N) →
          (f ∘ ⟨ π₁ , ℕ.suc π₂ ⟩) ∘ ⟨ b , n ⟩ ≈ f ∘ ⟨ b , ℕ.suc n ⟩
  sc-pt f b n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂))
  U-pt : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ psum u ∘ ⟨ b , ℕ.suc n ⟩
  U-pt = sc-pt (psum u)
  u0-pt : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → (u ∘ ⟨ π₁ , ℕ.zero ⟩) ∘ ⟨ b , n ⟩ ≈ u ∘ ⟨ b , ℕ.zero ⟩
  u0-pt b n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-zero _))
  V-pt : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → V ∘ ⟨ b , n ⟩ ≈ u ∘ ⟨ b , ℕ.zero ⟩ + psum u′ ∘ ⟨ b , n ⟩
  V-pt {E} b n = ∘-+ _ _ _ ○ H.+-congʳ E (u0-pt b n)
  base : ∀ {E} (b : E ⇒ A) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = U-pt b _ ○ psum-suc u b _ ○ H.+-congʳ E (psum-zero u b)
    ○ H.+-comm E _ _ ○ H.+-congˡ E (⟺ (psum-zero u′ b)) ○ ⟺ (V-pt b _)
  step : ∀ {E} (b : E ⇒ A) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≈ V ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = U-pt b _ ○ psum-suc u b _
    ○ H.+-congʳ E (⟺ (U-pt b n) ○ ih ○ V-pt b n)
    ○ H.+-assoc E _ _ _
    ○ H.+-congˡ E (H.+-congˡ E (⟺ (sc-pt u b n)) ○ ⟺ (psum-suc u′ b n))
    ○ ⟺ (V-pt b _)

-- Split off the first m terms: Σ_{i<m+j} u i = Σ_{i<m} u i + Σ_{i<j} u (m + i)
psum-split : ∀ (u : A ×ᶜ N ⇒ C) (p : D ⇒ A) (m j : D ⇒ N) →
  psum u ∘ ⟨ p , m ℕ.+ j ⟩ ≈ psum u ∘ ⟨ p , m ⟩ + psum (u ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩) ∘ ⟨ ⟨ p , m ⟩ , j ⟩
psum-split {A} u p m j =
  (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ project₁) (ℕ.+-cong (⟺ project₂) refl))
  ○ ⟺ (sh-pt (psum u) ⟨ p , m ⟩ j) ○ ≈-ind U V base step ⟨ p , m ⟩ j
  ○ ∘-+ _ _ _ ○ H.+-congʳ _ (pullʳ project₁)
  where
  u′ : (A ×ᶜ N) ×ᶜ N ⇒ C
  u′ = u ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩
  U V : (A ×ᶜ N) ×ᶜ N ⇒ C
  U = psum u ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩
  V = psum u ∘ π₁ + psum u′
  sh-pt : ∀ {E} (f : A ×ᶜ N ⇒ C) (b : E ⇒ A ×ᶜ N) (n : E ⇒ N) →
          (f ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩) ∘ ⟨ b , n ⟩ ≈ f ∘ ⟨ π₁ ∘ b , π₂ ∘ b ℕ.+ n ⟩
  sh-pt f b n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
  V-pt : ∀ {E} (b : E ⇒ A ×ᶜ N) (n : E ⇒ N) → V ∘ ⟨ b , n ⟩ ≈ psum u ∘ b + psum u′ ∘ ⟨ b , n ⟩
  V-pt {E} b n = ∘-+ _ _ _ ○ H.+-congʳ E (pullʳ project₁)
  base : ∀ {E} (b : E ⇒ A ×ᶜ N) → U ∘ ⟨ b , ℕ.zero ⟩ ≈ V ∘ ⟨ b , ℕ.zero ⟩
  base {E} b = sh-pt (psum u) b _ ○ (refl⟩∘⟨ (⟨⟩-cong₂ refl (ℕ.+-zeroʳ _) ○ g-η))
    ○ ⟺ (H.+-identityʳ E _) ○ H.+-congˡ E (⟺ (psum-zero u′ b)) ○ ⟺ (V-pt b _)
  step : ∀ {E} (b : E ⇒ A ×ᶜ N) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≈ V ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = sh-pt (psum u) b _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _)) ○ psum-suc u _ _
    ○ H.+-cong E (⟺ (sh-pt (psum u) b n) ○ ih ○ V-pt b n) (⟺ (sh-pt u b n))
    ○ H.+-assoc E _ _ _ ○ H.+-congˡ E (⟺ (psum-suc u′ b n)) ○ ⟺ (V-pt b _)

------------------------------------------------------------------------
-- Comparison

psum-mono : ∀ (u : A ×ᶜ N ⇒ C) (v : B ×ᶜ N ⇒ C) (p : D ⇒ A) (q : D ⇒ B) →
  (∀ {E} (h : E ⇒ D) (i : E ⇒ N) → u ∘ ⟨ p ∘ h , i ⟩ ≤ v ∘ ⟨ q ∘ h , i ⟩) →
  ∀ (m : D ⇒ N) → psum u ∘ ⟨ p , m ⟩ ≤ psum v ∘ ⟨ q , m ⟩
psum-mono {D = D} u v p q le m =
  ≤-resp-≈ F (lift (psum u) p m) (lift (psum v) q m) (≤-ind U V base step id m)
  where
  U V : D ×ᶜ N ⇒ C
  U = psum u ∘ (p ⁂ id)
  V = psum v ∘ (q ⁂ id)
  base : ∀ {E} (b : E ⇒ D) → U ∘ ⟨ b , ℕ.zero ⟩ ≤ V ∘ ⟨ b , ℕ.zero ⟩
  base b = ≤-resp-≈ F (⟺ (⁂-pt _ p b _ ○ psum-zero u _)) (⟺ (⁂-pt _ q b _ ○ psum-zero v _)) ≤-refl
  step : ∀ {E} (b : E ⇒ D) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≤ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≤ V ∘ ⟨ b , ℕ.suc n ⟩
  step b n ih = ≤-resp-≈ F (⟺ (⁂-pt _ p b _ ○ psum-suc u _ _)) (⟺ (⁂-pt _ q b _ ○ psum-suc v _ _))
    (+-mono-≤ F (≤-resp-≈ F (⁂-pt _ p b n) (⁂-pt _ q b n) ih) (le b n))

psum-dominate : ∀ (u : A ×ᶜ N ⇒ C) (v : B ×ᶜ N ⇒ C) (p : D ⇒ A) (q : D ⇒ B) →
  (∀ {E} (h : E ⇒ D) (i : E ⇒ N) → W (v ∘ ⟨ q ∘ h , i ⟩) (u ∘ ⟨ p ∘ h , i ⟩) 0#) →
  ∀ (m : D ⇒ N) → W (psum v ∘ ⟨ q , m ⟩) (psum u ∘ ⟨ p , m ⟩) 0#
psum-dominate {D = D} u v p q dom m =
  within-resp (lift (psum v) q m) (lift (psum u) p m) refl
    (dominate (psum u ∘ (p ⁂ id)) (psum v ∘ (q ⁂ id)) (u ∘ (p ⁂ id)) (v ∘ (q ⁂ id))
      (λ b → ⁂-pt _ p b _ ○ psum-zero u _) (λ b → ⁂-pt _ q b _ ○ psum-zero v _)
      (λ {E} b n → ⁂-pt _ p b _ ○ psum-suc u _ _ ○ ⟺ (H.+-cong E (⁂-pt _ p b n) (⁂-pt _ p b n)))
      (λ {E} b n → ⁂-pt _ q b _ ○ psum-suc v _ _ ○ ⟺ (H.+-cong E (⁂-pt _ q b n) (⁂-pt _ q b n)))
      (λ b n → within-resp (⟺ (⁂-pt _ q b n)) (⟺ (⁂-pt _ p b n)) refl (dom b n))
      id m)

psum-extend : ∀ (u : A ×ᶜ N ⇒ C) → (∀ {E} (b : E ⇒ A) (i : E ⇒ N) → 0# ≤ u ∘ ⟨ b , i ⟩) →
  ∀ (p : D ⇒ A) (m j : D ⇒ N) → psum u ∘ ⟨ p , m ⟩ ≤ psum u ∘ ⟨ p , m ℕ.+ j ⟩
psum-extend {A} u nn p m j =
  ≤-resp-≈ F (U-pt _ j) (V-pt _ j ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.+-cong project₂ refl)))
    (≤-ind U V base step ⟨ p , m ⟩ j)
  where
  U V : (A ×ᶜ N) ×ᶜ N ⇒ C
  U = psum u ∘ π₁
  V = psum u ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩
  U-pt : ∀ {E} (b : E ⇒ A ×ᶜ N) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≈ psum u ∘ b
  U-pt b n = pullʳ project₁
  V-pt : ∀ {E} (b : E ⇒ A ×ᶜ N) (n : E ⇒ N) → V ∘ ⟨ b , n ⟩ ≈ psum u ∘ ⟨ π₁ ∘ b , π₂ ∘ b ℕ.+ n ⟩
  V-pt b n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
  base : ∀ {E} (b : E ⇒ A ×ᶜ N) → U ∘ ⟨ b , ℕ.zero ⟩ ≤ V ∘ ⟨ b , ℕ.zero ⟩
  base b = ≤-resp-≈ F (⟺ (U-pt b _))
    (⟺ (V-pt b _ ○ (refl⟩∘⟨ (⟨⟩-cong₂ refl (ℕ.+-zeroʳ _) ○ g-η)))) ≤-refl
  step : ∀ {E} (b : E ⇒ A ×ᶜ N) (n : E ⇒ N) → U ∘ ⟨ b , n ⟩ ≤ V ∘ ⟨ b , n ⟩ →
         U ∘ ⟨ b , ℕ.suc n ⟩ ≤ V ∘ ⟨ b , ℕ.suc n ⟩
  step {E} b n ih = ≤-resp-≈ F (H.+-identityʳ E _ ○ U-pt b n ○ ⟺ (U-pt b _))
    (⟺ (V-pt b _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _)) ○ psum-suc u _ _ ○ H.+-congʳ E (⟺ (V-pt b n))))
    (+-mono-≤ F ih (nn _ _))

------------------------------------------------------------------------
-- The indicator of zero: isz 0 = 1, isz (k + 1) = 0

isz : N ⇒ C
isz = ℕ.primrec {A = ⊤} 1# 0# ∘ ⟨ ! , id ⟩

isz-zero : isz ∘ ℕ.zero {Γ} ≈ 1#
isz-zero = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ) ○ ℕ.primrec-zero ! ○ ∘-1 !

isz-suc : ∀ (k : Γ ⇒ N) → isz ∘ ℕ.suc k ≈ 0#
isz-suc k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ) ○ ℕ.primrec-suc ! k ○ ∘-0 _

------------------------------------------------------------------------
-- Sums of summands that agree below the bound

private
  -- suc x ∸ d + x … along the diagonal
  sdn∸n : ∀ (d n : Γ ⇒ N) → ℕ.suc (d ℕ.+ n) ℕ.∸ n ≈ ℕ.suc d
  sdn∸n d n = ℕ.∸-cong (⟺ (ℕ.+-sucˡ d n)) refl ○ ℕ.+-∸ (ℕ.suc d) n

  dn∸d : ∀ (d n : Γ ⇒ N) → (d ℕ.+ n) ℕ.∸ d ≈ n
  dn∸d d n = ℕ.∸-cong (ℕ.+-comm d n) refl ○ ℕ.+-∸ n d

  sn∸sdn : ∀ (d n : Γ ⇒ N) → ℕ.suc n ℕ.∸ (ℕ.suc d ℕ.+ n) ≈ ℕ.zero
  sn∸sdn d n = ℕ.∸-cong refl (ℕ.+-sucˡ d n) ○ ℕ.suc-∸ n (d ℕ.+ n) ○ ℕ.∸-+ˡ-zero n d

  min-diag : ∀ (n : Γ ⇒ N) → n ℕ.∸ (n ℕ.∸ n) ≈ n
  min-diag n = ℕ.∸-cong refl (ℕ.∸-self n) ○ ℕ.∸-zeroʳ n

  -- naturality of the generic elements of A × (N × N)
  n₁ : ∀ {E} {a : E ⇒ A} {x y : E ⇒ N} → (π₁ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ x
  n₁ = pullʳ project₂ ○ project₁

  n₂ : ∀ {E} {a : E ⇒ A} {x y : E ⇒ N} → (π₂ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ y
  n₂ = pullʳ project₂ ○ project₂

  suc-cong : ∀ {x y : Γ ⇒ N} → x ≈ y → ℕ.suc x ≈ ℕ.suc y
  suc-cong p = refl⟩∘⟨ p

module _ {A} (u v : (A ×ᶜ N) ×ᶜ N ⇒ C)
  (eq : ∀ {Δ} (a : Δ ⇒ A) (i k : Δ ⇒ N) →
        u ∘ ⟨ ⟨ a , ℕ.suc k ℕ.+ i ⟩ , i ⟩ ≈ v ∘ ⟨ ⟨ a , ℕ.suc k ℕ.+ i ⟩ , i ⟩) where

  private
    -- the sum to min (m, x), at parameter p
    T : ∀ {Δ} (f : (A ×ᶜ N) ×ᶜ N ⇒ C) → Δ ⇒ A ×ᶜ N → Δ ⇒ N → Δ ⇒ N → Δ ⇒ C
    T f p x m = psum f ∘ ⟨ p , m ℕ.∸ (m ℕ.∸ x) ⟩

    χ : ∀ {Δ} → Δ ⇒ N → Δ ⇒ N → Δ ⇒ C
    χ x m = isz ∘ (ℕ.suc m ℕ.∸ x)

    sm∸x-nat : ∀ {E P} {a : E ⇒ P} {m x : E ⇒ N} →
               (ℕ.suc (π₁ ∘ π₂) ℕ.∸ (π₂ ∘ π₂)) ∘ ⟨ a , ⟨ m , x ⟩ ⟩ ≈ ℕ.suc m ℕ.∸ x
    sm∸x-nat = ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (ℕ.∘-suc _ _ ○ suc-cong n₁) n₂

    T-nat : ∀ (f : (A ×ᶜ N) ×ᶜ N ⇒ C) (s : ∀ {Δ} → Δ ⇒ N → Δ ⇒ N) →
            (∀ {E Δ} (g : E ⇒ Δ) (m : Δ ⇒ N) → s m ∘ g ≈ s (m ∘ g)) →
            (∀ {Δ} {m m′ : Δ ⇒ N} → m ≈ m′ → s m ≈ s m′) →
            ∀ {E} (a : E ⇒ A ×ᶜ N) (m x : E ⇒ N) →
            T f π₁ (π₂ ∘ π₂) (s (π₁ ∘ π₂)) ∘ ⟨ a , ⟨ m , x ⟩ ⟩ ≈ T f a x (s m)
    T-nat f s s∘ s-cong a m x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁
      (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (s∘ _ _ ○ s-cong n₁) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (s∘ _ _ ○ s-cong n₁) n₂)))

    -- the sums to min (m, x) grow by χ x m · f (p, m)
    T-suc : ∀ (f : (A ×ᶜ N) ×ᶜ N ⇒ C) {Δ} (p : Δ ⇒ A ×ᶜ N) (x m : Δ ⇒ N) →
            T f p x (ℕ.suc m) ≈ T f p x m + χ x m · f ∘ ⟨ p , m ⟩
    T-suc f p x m = ℕ.by-diag {A = A ×ᶜ N}
      (λ a m x → T f a x (ℕ.suc m)) (λ a m x → T f a x m + χ x m · f ∘ ⟨ a , m ⟩)
      (λ a m x → T-nat f ℕ.suc (λ g m → ℕ.∘-suc m g) suc-cong a m x)
      (λ {E} a m x → ∘-+ _ _ _ ○ H.+-cong E (T-nat f (λ m → m) (λ _ _ → refl) (λ q → q) a m x)
         (∘-· _ _ _ ○ H.*-cong E (assoc ○ (refl⟩∘⟨ sm∸x-nat)) (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ n₁))))
      (λ {E} a n d →
         (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong refl (sdn∸n d n) ○ ℕ.suc-∸ _ _ ○ dn∸d d n))
         ○ ⟺ (H.+-identityʳ E _)
         ○ H.+-cong E (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.∸-cong refl (ℕ.+-∸ d n) ○ dn∸d d n)))
             (⟺ (H.*-congʳ E ((refl⟩∘⟨ sdn∸n d n) ○ isz-suc d) ○ H.zeroˡ E _)))
      (λ {E} a n d →
         (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong refl (sn∸sdn d n) ○ ℕ.∸-zeroʳ _))
         ○ psum-suc f a n
         ○ H.+-cong E (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.∸-cong refl (ℕ.∸-+ˡ-zero n (ℕ.suc d)) ○ ℕ.∸-zeroʳ n)))
             (⟺ (H.*-congʳ E ((refl⟩∘⟨ sn∸sdn d n) ○ isz-zero) ○ H.*-identityˡ E _)))
      p m x

    -- below the bound u and v agree; above it χ vanishes
    χ-eq : ∀ {Δ} (a : Δ ⇒ A) (x m : Δ ⇒ N) →
           χ x m · u ∘ ⟨ ⟨ a , x ⟩ , m ⟩ ≈ χ x m · v ∘ ⟨ ⟨ a , x ⟩ , m ⟩
    χ-eq a x m = ℕ.by-diag {A = A}
      (λ a m x → χ x m · u ∘ ⟨ ⟨ a , x ⟩ , m ⟩) (λ a m x → χ x m · v ∘ ⟨ ⟨ a , x ⟩ , m ⟩)
      (nat u) (nat v)
      (λ {E} a n d → H.*-congʳ E ((refl⟩∘⟨ sdn∸n d n) ○ isz-suc d) ○ H.zeroˡ E _
                   ○ ⟺ (H.*-congʳ E ((refl⟩∘⟨ sdn∸n d n) ○ isz-suc d) ○ H.zeroˡ E _))
      (λ {E} a n d → H.*-congˡ E (eq a n d))
      a m x
      where
      nat : ∀ (f : (A ×ᶜ N) ×ᶜ N ⇒ C) {E} (a : E ⇒ A) (m x : E ⇒ N) →
            (χ (π₂ ∘ π₂) (π₁ ∘ π₂) · f ∘ ⟨ ⟨ π₁ , π₂ ∘ π₂ ⟩ , π₁ ∘ π₂ ⟩) ∘ ⟨ a , ⟨ m , x ⟩ ⟩ ≈
            χ x m · f ∘ ⟨ ⟨ a , x ⟩ , m ⟩
      nat f {E} a m x = ∘-· _ _ _ ○ H.*-cong E (assoc ○ (refl⟩∘⟨ sm∸x-nat))
        (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ n₂) n₁))

  psum-bounded : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) →
                 psum u ∘ ⟨ ⟨ a , n ⟩ , n ⟩ ≈ psum v ∘ ⟨ ⟨ a , n ⟩ , n ⟩
  psum-bounded a n =
    (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (min-diag n)))
    ○ ⟺ (S-pt u ⟨ a , n ⟩ n ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong refl (ℕ.∸-cong refl project₂))))
    ○ ≈-ind (S u) (S v) base step ⟨ a , n ⟩ n
    ○ S-pt v ⟨ a , n ⟩ n ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.∸-cong refl (ℕ.∸-cong refl project₂) ○ min-diag n))
    where
    S : (f : (A ×ᶜ N) ×ᶜ N ⇒ C) → (A ×ᶜ N) ×ᶜ N ⇒ C
    S f = psum f ∘ ⟨ π₁ , π₂ ℕ.∸ (π₂ ℕ.∸ π₂ ∘ π₁) ⟩
    S-pt : ∀ (f : (A ×ᶜ N) ×ᶜ N ⇒ C) {E} (b : E ⇒ A ×ᶜ N) (m : E ⇒ N) →
           S f ∘ ⟨ b , m ⟩ ≈ T f b (π₂ ∘ b) m
    S-pt f b m = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁
      (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong project₂ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong project₂ (pullʳ project₁))))
    base : ∀ {E} (b : E ⇒ A ×ᶜ N) → S u ∘ ⟨ b , ℕ.zero ⟩ ≈ S v ∘ ⟨ b , ℕ.zero ⟩
    base b = S-pt u b _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.zero-∸ _)) ○ psum-zero u b
      ○ ⟺ (S-pt v b _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.zero-∸ _)) ○ psum-zero v b)
    step : ∀ {E} (b : E ⇒ A ×ᶜ N) (m : E ⇒ N) → S u ∘ ⟨ b , m ⟩ ≈ S v ∘ ⟨ b , m ⟩ →
           S u ∘ ⟨ b , ℕ.suc m ⟩ ≈ S v ∘ ⟨ b , ℕ.suc m ⟩
    step {E} b m ih = S-pt u b _ ○ T-suc u b _ m
      ○ H.+-cong E (⟺ (S-pt u b m) ○ ih ○ S-pt v b m)
          (H.*-congˡ E (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ g-η) refl) ○ χ-eq (π₁ ∘ b) (π₂ ∘ b) m
           ○ H.*-congˡ E (refl⟩∘⟨ ⟨⟩-cong₂ g-η refl))
      ○ ⟺ (S-pt v b _ ○ T-suc v b _ m)
