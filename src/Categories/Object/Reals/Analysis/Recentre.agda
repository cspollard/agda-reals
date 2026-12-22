{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Re-centring a power series: the Taylor expansion about a point
-- inside the radius.
--
-- With B (n, k) = C(n + k, k) = (n + k)! / (n! k!) (no truncation is
-- needed in this form), the coefficients of c re-expanded about a are
--
--   bₖ = Σₙ B (n, k) c_{n+k} aⁿ.
--
-- For |a| ≤ t < r the inner series converges: its terms are dominated
-- by K B (n, k) tⁿ / r^{n+k}, and Σₙ B (n, k) qⁿ = 1/(1 − q)^{k+1}
-- (recoeff-converges, through Descent like PowerSeries.sumOn). For
-- 0 < ρ with t + ρ < r the bₖ have radius ρ (recentre-radius):
--
--   |bₖ| ρᵏ ≤ Σₙ B (n, k) |c_{n+k}| tⁿ ρᵏ, and Σₖ of that is
--   Σ_m |c_m| (t + ρ)^m ≤ K / (1 − (t + ρ)/r).
--
-- For |x − a| ≤ ρ, Σₖ bₖ (x − a)ᵏ = Σₘ cₘ xᵐ (recentre): the double
-- series Σ_{n,k} B (n, k) c_{n+k} aⁿ (x − a)ᵏ is absolutely convergent,
-- dominated as in ExpAdd, and summing it along m = n + k gives
-- Σ cₘ (a + (x − a))ᵐ by the binomial theorem.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.Recentre
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open OF regular extensive using (cartesian)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsArchimedean; IsCauchyComplete)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F using (Converges)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (psum)
open import Categories.Object.Reals.Analysis.PowerSeries regular extensive pnno F M
open import Categories.Object.Reals.Analysis.Binom regular extensive pnno F M using (binom-zeroˡ; binom-zeroʳ; binom-pascal)
open import Categories.Object.Reals.Analysis.RecentreCore regular extensive pnno F M using (recoeff-exists′; radius′)
open import Categories.Object.Reals.Analysis.RecentreSum regular extensive pnno F M using (recentre′)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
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
-- Binomial coefficients

-- B (n, k) = C(n + k, k)
B : N ×ᶜ N ⇒ C
B = fact ∘ (π₁ ℕ.+ π₂) · ifact ∘ π₁ · ifact ∘ π₂

B-zeroˡ : ∀ (k : Δ ⇒ N) → B ∘ ⟨ ℕ.zero , k ⟩ ≈ 1#
B-zeroˡ = binom-zeroˡ

B-zeroʳ : ∀ (n : Δ ⇒ N) → B ∘ ⟨ n , ℕ.zero ⟩ ≈ 1#
B-zeroʳ = binom-zeroʳ

-- Pascal: B (n + 1, k + 1) = B (n, k + 1) + B (n + 1, k)
B-pascal : ∀ (n k : Δ ⇒ N) →
           B ∘ ⟨ ℕ.suc n , ℕ.suc k ⟩ ≈ B ∘ ⟨ n , ℕ.suc k ⟩ + B ∘ ⟨ ℕ.suc n , k ⟩
B-pascal = binom-pascal

------------------------------------------------------------------------
-- The re-centred coefficients

-- rterm c a ((γ, k), n) = B (n, k) c_{n+k} aⁿ
rterm : (c : Γ ×ᶜ N ⇒ C) (a : Γ ⇒ C) → (Γ ×ᶜ N) ×ᶜ N ⇒ C
rterm c a = B ∘ ⟨ π₂ , π₂ ∘ π₁ ⟩ · c ∘ ⟨ π₁ ∘ π₁ , π₂ ℕ.+ π₂ ∘ π₁ ⟩ · (a ∘ π₁ ∘ π₁) ^ π₂

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F)
         {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r)
         (a t : Γ ⇒ C) (|a|≤t : W t a 0#) (t<r : t < r) where

  opaque
    recoeff-exists : Σ[ b ∈ Γ ×ᶜ N ⇒ C ] Converges (psum (rterm c a)) b
    recoeff-exists = recoeff-exists′ R a t |a|≤t t<r cc arch

  recoeff : Γ ×ᶜ N ⇒ C
  recoeff = proj₁ recoeff-exists

  recoeff-converges : Converges (psum (rterm c a)) recoeff
  recoeff-converges = proj₂ recoeff-exists

  recentre-radius : ∀ {ρ : Γ ⇒ C} → 0# < ρ → t + ρ < r → IsRadius recoeff ρ
  recentre-radius = radius′ R a t |a|≤t t<r recoeff recoeff-converges

  -- Σₖ bₖ (x − a)ᵏ = Σₘ cₘ xᵐ for |x − a| ≤ ρ, t + ρ < r
  -- explicit: g, although it occurs in later types; implicit it checks 29% slower (6.3 s -> 8.1 s)
  -- because unification must solve it through `a ∘ g` and `t ∘ g`.
  recentre : ∀ (g : Δ ⇒ Γ) {ρ x l : Δ ⇒ C} → W ρ x (a ∘ g) → t ∘ g + ρ < r ∘ g →
             Converges (At c g x) l → Converges (At recoeff g (x - a ∘ g)) l
  recentre = recentre′ R a t |a|≤t t<r recoeff recoeff-converges arch
