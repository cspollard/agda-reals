{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Limits of series: sums and scalar multiples of convergent series
-- converge (series-+, series-scale), the terms of a convergent series
-- tend to 0 (series-vanish), and in a Cauchy-complete Archimedean field
-- the comparison test gives a limit (comparison-converges).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.SeriesLimits
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsCauchyComplete; IsArchimedean)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-resp; limit-+; limit-−; limit-const; limit-shift)
open import Categories.Object.Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Categories.Object.Reals.Analysis.Cauchy regular extensive pnno F using (CauchyModulus; cauchy-converges)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (psum; psum-suc; comparison)
open import Categories.Object.Reals.Analysis.Sums regular extensive pnno F M using (psum-+; psum-scale)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  -- a morphism out of Γ × N is its own value at the generic point
  at-η : ∀ {X} (f : Γ ×ᶜ N ⇒ X) → f ∘ ⟨ π₁ , π₂ ⟩ ≈ f
  at-η f = (refl⟩∘⟨ η) ○ identityʳ

------------------------------------------------------------------------
-- Sums and scalar multiples

series-+ : ∀ {u v : Γ ×ᶜ N ⇒ C} {s t : Γ ⇒ C} → Converges (psum u) s → Converges (psum v) t →
           Converges (psum (u + v)) (s + t)
series-+ {Γ} {u} {v} cu cv = limit-resp eq refl (limit-+ cu cv)
  where
  eq : psum u + psum v ≈ psum (u + v)
  eq = ⟺ (⟺ (at-η (psum (u + v))) ○ psum-+ u v π₁ π₂ ○ H.+-cong _ (at-η (psum u)) (at-η (psum v)))

series-scale : ∀ (c : Γ ⇒ C) {u : Γ ×ᶜ N ⇒ C} {s : Γ ⇒ C} → Converges (psum u) s →
               Converges (psum ((c ∘ π₁) · u)) (c · s)
series-scale {Γ} c {u} cu = limit-resp eq refl (limit-· (limit-const c) cu)
  where
  eq : (c ∘ π₁) · psum u ≈ psum ((c ∘ π₁) · u)
  eq = ⟺ (⟺ (at-η (psum ((c ∘ π₁) · u))) ○ psum-scale c u π₁ π₂ ○ H.*-congˡ _ (at-η (psum u)))

------------------------------------------------------------------------
-- The terms of a convergent series tend to 0

series-vanish : ∀ {u : Γ ×ᶜ N ⇒ C} {s : Γ ⇒ C} → Converges (psum u) s → Converges u 0#
series-vanish {Γ} {u} {s} cu =
  limit-resp eq (H.-‿inverseʳ Γ s) (limit-− (limit-shift ℕ.one cu) cu)
  where
  open RS (Γ ×ᶜ N)
  P : Γ ×ᶜ N ⇒ C
  P = psum u
  shifted : P ∘ ⟨ π₁ , (ℕ.one ∘ π₁) ℕ.+ π₂ ⟩ ≈ P + u
  shifted = (refl⟩∘⟨ ⟨⟩-cong₂ refl idx) ○ psum-suc u π₁ π₂ ○ H.+-cong _ (at-η P) (at-η u)
    where
    idx : (ℕ.one ∘ π₁) ℕ.+ π₂ ≈ ℕ.suc π₂
    idx = ℕ.+-cong (ℕ.∘-suc ℕ.zero π₁ ○ (refl⟩∘⟨ ℕ.∘-zero π₁)) refl ○ ℕ.+-sucˡ ℕ.zero π₂
        ○ (refl⟩∘⟨ ℕ.+-identityˡ π₂)
  eq : P ∘ ⟨ π₁ , (ℕ.one ∘ π₁) ℕ.+ π₂ ⟩ - P ≈ u
  eq = H.+-congʳ _ shifted ○ solve 2 (λ p a → (p :+ a) :- p := a) refl P u

------------------------------------------------------------------------
-- The comparison test with a limit

comparison-converges : IsCauchyComplete F → IsArchimedean F →
  ∀ {a b : Γ ×ᶜ N ⇒ C} {μ : Γ ×ᶜ N ⇒ N} →
  (∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (b ∘ ⟨ g , n ⟩) (a ∘ ⟨ g , n ⟩) 0#) →
  CauchyModulus (psum b) μ →
  Locally (λ k → Σ[ l ∈ _ ⇒ C ] Converges (psum a ∘ (k ⁂ id)) l)
comparison-converges cc arch {a} {b} dom cb = cauchy-converges cc arch (comparison {a = a} {b} dom cb)
