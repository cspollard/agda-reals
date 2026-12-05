{-# OPTIONS --without-K --allow-unsolved-metas #-}

------------------------------------------------------------------------
-- Power series (M10): data, partial sums, convergence on |x| ≤ s < r.
--
-- A power series is a coefficient sequence c : Γ × N ⇒ F. A radius of
-- c is an r > 0 with a bound K such that |cₙ| rⁿ ≤ K for all n
-- (IsRadius): Cauchy–Hadamard in bounded form, with no lim sup.
--
-- The partial sums psumP c ((γ, x), n) = Σ_{i<n} cᵢ xⁱ are Series.psum
-- of pterm c ((γ, x), i) = cᵢ xⁱ, with xⁱ = Series.pow.
--
-- For |x| ≤ s < r the terms are dominated by K qⁿ, q = s/r < 1
-- (ps-dominated), so the comparison test against the geometric series
-- (Series.comparison, geo-cauchy) gives a Cauchy modulus, locally
-- (ps-cauchy), and Cauchy completeness a limit, locally (ps-local).
--
-- The sum is a morphism only on a closed disc: for 0 ≤ s < r, sumOn s
-- is the limit of the partial sums at the clamped point
-- clamp (−s) s x (as Continuity.ContinuousOn). The local limits are
-- unique, so they descend (Descent.limit-descend). At |x| ≤ s it is the
-- sum at x (sumOn-at), and it does not depend on s (sumOn-indep).
--
-- A series is entire (IsEntire) when every r > 0, at every stage, is a
-- radius; then the sum converges everywhere and is a morphism
-- entireSum : Γ × F ⇒ F, with no clamp.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerSeries
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Limits regular extensive pnno F using (Converges)
open import Reals.Analysis.Cauchy regular extensive pnno F using (CauchyModulus)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; pow)
open import Reals.Analysis.Continuity regular extensive pnno F M using (clamp)
open import Reals.Analysis.Within regular extensive pnno F using (ι)
open import Reals.Analysis.Exp regular extensive pnno F M using (term)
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

------------------------------------------------------------------------
-- Powers at a stage, terms and partial sums

infixr 8 _^_

-- xⁿ
_^_ : (x : Δ ⇒ C) (n : Δ ⇒ N) → Δ ⇒ C
x ^ n = pow x ∘ ⟨ id , n ⟩

-- pterm c ((γ, x), n) = cₙ xⁿ
pterm : (c : Γ ×ᶜ N ⇒ C) → (Γ ×ᶜ C) ×ᶜ N ⇒ C
pterm c = c ∘ (π₁ ⁂ id) · pow π₂

-- psumP c ((γ, x), n) = Σ_{i<n} cᵢ xⁱ
psumP : (c : Γ ×ᶜ N ⇒ C) → (Γ ×ᶜ C) ×ᶜ N ⇒ C
psumP c = psum (pterm c)

pterm-at : ∀ (c : Γ ×ᶜ N ⇒ C) (g : Δ ⇒ Γ) (x : Δ ⇒ C) (n : Δ ⇒ N) →
           pterm c ∘ ⟨ ⟨ g , x ⟩ , n ⟩ ≈ c ∘ ⟨ g , n ⟩ · x ^ n
pterm-at = {!!}

-- n! and 1/n!
fact : N ⇒ C
fact = ℕ.primrec {A = ⊤} 1# (π₂ ∘ π₂ · ι ∘ ℕ.suc (π₁ ∘ π₂)) ∘ ⟨ ! , id ⟩

ifact : N ⇒ C
ifact = term ∘ ⟨ 1# , id ⟩

fact-ifact : ∀ (n : Δ ⇒ N) → fact ∘ n · ifact ∘ n ≈ 1#
fact-ifact = {!!}

-- The partial sums at a point x of a stage g, as a sequence over Δ.
At : (c : Γ ×ᶜ N ⇒ C) (g : Δ ⇒ Γ) (x : Δ ⇒ C) → Δ ×ᶜ N ⇒ C
At c g x = psumP c ∘ (⟨ g , x ⟩ ⁂ id)

------------------------------------------------------------------------
-- Radii

record IsRadius {Γ} (c : Γ ×ᶜ N ⇒ C) (r : Γ ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkRadius
  field
    radius-pos : 0# < r
    bound      : Γ ⇒ C
    bounded    : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (bound ∘ g) (c ∘ ⟨ g , n ⟩ · (r ∘ g) ^ n) 0#

open IsRadius public

radius-stable : ∀ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (h : Δ ⇒ Γ) →
                IsRadius c r → IsRadius (c ∘ (h ⁂ id)) (r ∘ h)
radius-stable = {!!}

-- A smaller positive radius is a radius, with the same bound.
radius-mono : ∀ {c : Γ ×ᶜ N ⇒ C} {r r′ : Γ ⇒ C} → 0# < r′ → r′ ≤ r → IsRadius c r → IsRadius c r′
radius-mono = {!!}

radius-resp : ∀ {c c′ : Γ ×ᶜ N ⇒ C} {r r′ : Γ ⇒ C} → c ≈ c′ → r ≈ r′ → IsRadius c r → IsRadius c′ r′
radius-resp = {!!}

------------------------------------------------------------------------
-- Convergence inside the radius

module _ {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r) where

  -- |cₙ xⁿ| ≤ K qⁿ for |x| ≤ s and q r = s
  ps-dominated : ∀ (g : Δ ⇒ Γ) {s q x : Δ ⇒ C} → q · r ∘ g ≈ s → W s x 0# → (n : Δ ⇒ N) →
                 W (bound R ∘ g · q ^ n) (c ∘ ⟨ g , n ⟩ · x ^ n) 0#
  ps-dominated = {!!}

  ps-cauchy : IsArchimedean F → ∀ (g : Δ ⇒ Γ) {s x : Δ ⇒ C} → W s x 0# → s < r ∘ g →
              Locally (λ {E} (k : E ⇒ Δ) → Σ[ μ ∈ E ×ᶜ N ⇒ N ] CauchyModulus (At c (g ∘ k) (x ∘ k)) μ)
  ps-cauchy = {!!}

  module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

    ps-local : ∀ (g : Δ ⇒ Γ) {s x : Δ ⇒ C} → W s x 0# → s < r ∘ g →
               Locally (λ {E} (k : E ⇒ Δ) → Σ[ l ∈ E ⇒ C ] Converges (At c (g ∘ k) (x ∘ k)) l)
    ps-local = {!!}

    -- The sum on the closed disc |x| ≤ s
    module _ (s : Γ ⇒ C) (0≤s : 0# ≤ s) (s<r : s < r) where

      clampS : Γ ×ᶜ C ⇒ C
      clampS = clamp (- s) s

      opaque
        sumOn-exists : Σ[ f ∈ Γ ×ᶜ C ⇒ C ] Converges (psumP c ∘ (⟨ π₁ , clampS ⟩ ⁂ id)) f
        sumOn-exists = {!!}

      sumOn : Γ ×ᶜ C ⇒ C
      sumOn = proj₁ sumOn-exists

      sumOn-converges : Converges (psumP c ∘ (⟨ π₁ , clampS ⟩ ⁂ id)) sumOn
      sumOn-converges = proj₂ sumOn-exists

      sumOn-at : ∀ (g : Δ ⇒ Γ) {x : Δ ⇒ C} → W (s ∘ g) x 0# →
                 Converges (At c g x) (sumOn ∘ ⟨ g , x ⟩)
      sumOn-at = {!!}

    sumOn-indep : ∀ {s s′ : Γ ⇒ C} (0≤s : 0# ≤ s) (s<r : s < r) (0≤s′ : 0# ≤ s′) (s′<r : s′ < r)
                  (g : Δ ⇒ Γ) {x : Δ ⇒ C} → W (s ∘ g) x 0# → W (s′ ∘ g) x 0# →
                  sumOn s 0≤s s<r ∘ ⟨ g , x ⟩ ≈ sumOn s′ 0≤s′ s′<r ∘ ⟨ g , x ⟩
    sumOn-indep = {!!}

------------------------------------------------------------------------
-- Entire series

IsEntire : (c : Γ ×ᶜ N ⇒ C) → Set (o ⊔ ℓ ⊔ e)
IsEntire {Γ} c = ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ C) → 0# < r → IsRadius (c ∘ (g ⁂ id)) r

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) {c : Γ ×ᶜ N ⇒ C} (E : IsEntire c) where

  opaque
    entire-exists : Σ[ f ∈ Γ ×ᶜ C ⇒ C ] Converges (psumP c) f
    entire-exists = {!!}

  entireSum : Γ ×ᶜ C ⇒ C
  entireSum = proj₁ entire-exists

  entireSum-converges : Converges (psumP c) entireSum
  entireSum-converges = proj₂ entire-exists

  entireSum-at : ∀ (g : Δ ⇒ Γ) (x : Δ ⇒ C) → Converges (At c g x) (entireSum ∘ ⟨ g , x ⟩)
  entireSum-at = {!!}
