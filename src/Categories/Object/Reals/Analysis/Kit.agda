{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shared proof kit for the analysis modules: small stage-level facts
-- that were repeated privately in many modules (0 ≤ x ∘ h, x − 0 ≈ x,
-- x ≤ s from Within s x 0, equality of sequences from equality at every
-- point, ...). Import with a `using` list. Helpers that need maxima are
-- in Categories.Object.Reals.Analysis.KitMax.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Analysis.Kit
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0≤-⇒≤; 0<1′; +-mono-≤; neg-≤)
open import Categories.Object.Reals.Specification regular extensive pnno using (Within; mkWithin)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
  using (within-resp; within-stable; ≤-stable)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; η)
  renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
  where open RS Γ

neg0 : - 0# {Γ} ≈ 0#
neg0 {Γ} = solve 1 (λ u → :- con (+ 0) := con (+ 0)) refl (0# {Γ})
  where open RS Γ

0≤1 : 0# {Γ} ≤ 1#
0≤1 = <⇒≤ (0<1′ F)

0≤∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ h
0≤∘ h p = ≤-resp-≈ F (∘-0 h) refl (≤-stable h p)

0<∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# < x → 0# < x ∘ h
0<∘ h p = <-resp-≈ (∘-0 h) refl (<-stable h p)

-- |y| ≤ y for 0 ≤ y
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

-- equality of sequences from equality at every point
ext : ∀ {A Y} {u v : A ×ᶜ N ⇒ Y} → (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩) → u ≈ v
ext p = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ p π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ

⁂-at : ∀ {A B Y} (f : B ×ᶜ N ⇒ Y) (p : A ⇒ B) (b : Δ ⇒ A) (n : Δ ⇒ N) →
       (f ∘ (p ⁂ id)) ∘ ⟨ b , n ⟩ ≈ f ∘ ⟨ p ∘ b , n ⟩
⁂-at f p b n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)
