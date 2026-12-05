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

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open OF regular extensive using (cartesian)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F using (1/[1+_])
open import Reals.Analysis.Limits regular extensive pnno F using (Converges)
open import Reals.Analysis.Continuity regular extensive pnno F M using (Continuous)
open import Reals.Analysis.Sums regular extensive pnno F M using (isz)
open import Reals.Analysis.Exp regular extensive pnno F M using (exp)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
open import Reals.Analysis.PowerSeriesContinuity regular extensive pnno F M using (entireSum-continuous)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  -- a coefficient sequence that does not depend on the stage
  κ : N ⇒ C → ⊤ ×ᶜ N ⇒ C
  κ c = c ∘ π₂

------------------------------------------------------------------------
-- exp

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  exp-entire : IsEntire (κ ifact)
  exp-entire = {!!}

  exp-sum : ∀ (x : Δ ⇒ C) → Converges (At (κ ifact) ! x) (exp cc arch ∘ x)
  exp-sum = {!!}

  exp-entireSum : entireSum cc arch exp-entire ≈ exp cc arch ∘ π₂
  exp-entireSum = {!!}

------------------------------------------------------------------------
-- The geometric series

geo-radius : IsRadius (1# {⊤ ×ᶜ N}) 1#
geo-radius = {!!}

geo-sum : IsArchimedean F → ∀ {s x ρ : Δ ⇒ C} → W s x 0# → s < 1# → (1# - x) · ρ ≈ 1# →
          Converges (At 1# ! x) ρ
geo-sum = {!!}

------------------------------------------------------------------------
-- cos and sin

-- (cosC n, sinC n) = (Re iⁿ, Im iⁿ) / n!
cs : N ⇒ C ×ᶜ C
cs = ℕ.primrec {A = ⊤} ⟨ 1# , 0# ⟩
       (⟨ - (π₂ ∘ π₂ ∘ π₂) , π₁ ∘ π₂ ∘ π₂ ⟩ ∘′ 1/[1+ π₁ ∘ π₂ ]) ∘ ⟨ ! , id ⟩
  where
  -- scale both components
  _∘′_ : ∀ {X} → X ⇒ C ×ᶜ C → X ⇒ C → X ⇒ C ×ᶜ C
  p ∘′ k = ⟨ π₁ ∘ p · k , π₂ ∘ p · k ⟩

cosC sinC : N ⇒ C
cosC = π₁ ∘ cs
sinC = π₂ ∘ cs

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  cos-entire : IsEntire (κ cosC)
  cos-entire = {!!}

  sin-entire : IsEntire (κ sinC)
  sin-entire = {!!}

  cos sin : C ⇒ C
  cos = entireSum cc arch cos-entire ∘ ⟨ ! , id ⟩
  sin = entireSum cc arch sin-entire ∘ ⟨ ! , id ⟩

  cos-sum : ∀ (x : Δ ⇒ C) → Converges (At (κ cosC) ! x) (cos ∘ x)
  cos-sum = {!!}

  sin-sum : ∀ (x : Δ ⇒ C) → Converges (At (κ sinC) ! x) (sin ∘ x)
  sin-sum = {!!}

  cos-continuous : Continuous {⊤} (cos ∘ π₂)
  cos-continuous = {!!}

  sin-continuous : Continuous {⊤} (sin ∘ π₂)
  sin-continuous = {!!}

------------------------------------------------------------------------
-- log (1 + x)

-- lnC 0 = 0, lnC (n + 1) = (−1)ⁿ / (n + 1)
lnC : N ⇒ C
lnC = (1# - isz) · (- 1#) ^ (ℕ.pred) · 1/[1+ ℕ.pred ]

log1p-radius : IsRadius (κ lnC) 1#
log1p-radius = {!!}

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  log1p : (s : ⊤ ⇒ C) → 0# ≤ s → s < 1# → C ⇒ C
  log1p s 0≤s s<1 = sumOn log1p-radius cc arch s 0≤s s<1 ∘ ⟨ ! , id ⟩

  log1p-sum : ∀ {s : ⊤ ⇒ C} (0≤s : 0# ≤ s) (s<1 : s < 1#) {x : Δ ⇒ C} → W (s ∘ !) x 0# →
              Converges (At (κ lnC) ! x) (log1p s 0≤s s<1 ∘ x)
  log1p-sum = {!!}
