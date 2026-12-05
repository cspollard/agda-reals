{-# OPTIONS --without-K --allow-unsolved-metas #-}

------------------------------------------------------------------------
-- The sum of a power series is bounded and Lipschitz on |x| ≤ s < r,
-- hence continuous (M10).
--
-- With q r = s and (1 − q) ρ = 1:
--
--   |Σ cₙ xⁿ| ≤ K ρ                                    (sumOn-bound)
--
-- and, from xⁿ − yⁿ = (x − y) Σ_{i<n} xⁱ yⁿ⁻¹⁻ⁱ, |xⁿ − yⁿ| ≤ n sⁿ⁻¹ |x − y|
-- (pow-diff), so
--
--   |Σ cₙ xⁿ − Σ cₙ yⁿ| ≤ (K/r) (Σ n qⁿ⁻¹) |x − y| = (K/r) ρ² |x − y|
--
-- (sumOn-lipschitz), with (1 − q)² Σ_{i<n} i qⁱ⁻¹ ≤ 1 (dgeo-bound). The
-- clamp is 1-Lipschitz, so sumOn s is bounded and Lipschitz everywhere,
-- and continuous by Continuity.lipschitz-cont (sumOn-continuous). The
-- sum of an entire series is continuous (entireSum-continuous).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerSeriesContinuity
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open OF regular extensive using (cartesian)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F using (ι)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; pow)
open import Reals.Analysis.Continuity regular extensive pnno F M using (Continuous)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

------------------------------------------------------------------------
-- Powers

-- |xⁿ − yⁿ| ≤ n sⁿ⁻¹ δ for |x|, |y| ≤ s and |x − y| ≤ δ (written with
-- n + 1 to avoid n − 1)
pow-diff : ∀ {s δ x y : Δ ⇒ C} → W s x 0# → W s y 0# → W δ x y → (n : Δ ⇒ N) →
           W (ι ∘ ℕ.suc n · s ^ n · δ) (x ^ ℕ.suc n) (y ^ ℕ.suc n)
pow-diff = {!!}

-- (1 − q)² Σ_{i<n} (i + 1) qⁱ ≤ 1 for 0 ≤ q < 1
dgeo-bound : ∀ {q : Δ ⇒ C} → 0# ≤ q → q < 1# → (n : Δ ⇒ N) →
             (1# - q) · (1# - q) · psum (ι ∘ ℕ.suc π₂ · pow q) ∘ ⟨ id , n ⟩ ≤ 1#
dgeo-bound = {!!}

------------------------------------------------------------------------
-- Bounds and Lipschitz constants of the sum on |x| ≤ s

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F)
         {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r)
         (s : Γ ⇒ C) (0≤s : 0# ≤ s) (s<r : s < r) where

  private
    f : Γ ×ᶜ C ⇒ C
    f = sumOn R cc arch s 0≤s s<r

  sumOn-bound : Σ[ B ∈ Γ ⇒ C ] ∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → W (B ∘ g) (f ∘ ⟨ g , x ⟩) 0#
  sumOn-bound = {!!}

  sumOn-lipschitz : Σ[ L ∈ Γ ⇒ C ] ∀ {Δ} (g : Δ ⇒ Γ) {δ x y : Δ ⇒ C} → W δ x y →
                    W (δ · L ∘ g) (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩)
  sumOn-lipschitz = {!!}

  sumOn-continuous : Continuous f
  sumOn-continuous = {!!}

------------------------------------------------------------------------
-- Entire series: on |x| ≤ K take the radius K + 1, so the bound and
-- Lipschitz constant are morphisms of K.

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F)
         {c : Γ ×ᶜ N ⇒ C} (E : IsEntire c) where

  entireSum-continuous : Continuous (entireSum cc arch E)
  entireSum-continuous = {!!}
