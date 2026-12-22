{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- do-notation for first-order intuitionistic logic, in a Heyting
-- category: Do.Coherent, plus introduction and elimination of ⇒, ∀ and
-- ¬ in the shape of Agda's λ and application. A λ here takes the later
-- stage k too:
--
--   assume λ k p → …       proves ρ ⊪ φ ⇒ᶠ ψ
--   generalize λ k x → …   proves ρ ⊪ ∀ᶠ X φ
--   f · p                  modus ponens
--   h at b                 instantiation
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Do.Heyting
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive

open import Categories.Internal.Do.Coherent regular extensive public

open Category 𝒞

private variable
  Γ X : Obj
  Ξ : Ctx
  H : HeytingSubobjects

assume : {ρ : Env Γ Ξ} {φ ψ : Fmᴴ H Ξ} →
         (∀ {Δ} (k : Δ ⇒ Γ) → ρ ∘ᵉ k ⊪ φ → ρ ∘ᵉ k ⊪ ψ) → ρ ⊪ φ ⇒ᶠ ψ
assume h = proved λ k x → proof (h k (proved x))

infixl 5 _·_
_·_ : {ρ : Env Γ Ξ} {φ ψ : Fmᴴ H Ξ} → ρ ⊪ φ ⇒ᶠ ψ → ρ ⊪ φ → ρ ⊪ ψ
_·_ {φ = φ} {ψ} (proved f) (proved p) = proved (⊨-⇒-now φ ψ f p)

generalize : {ρ : Env Γ Ξ} {φ : Fmᴴ H (Ξ ▹ X)} →
             (∀ {Δ} (k : Δ ⇒ Γ) (b : Δ ⇒ X) → (ρ ∘ᵉ k , b) ⊪ φ) → ρ ⊪ ∀ᶠ X φ
generalize h = proved λ k b → proof (h k b)

infixl 5 _at_
_at_ : {ρ : Env Γ Ξ} {φ : Fmᴴ H (Ξ ▹ X)} → ρ ⊪ ∀ᶠ X φ → (b : Γ ⇒ X) → (ρ , b) ⊪ φ
_at_ {φ = φ} (proved h) b = proved (⊨-∀-now φ h b)

-- A refutation is a proof of the negation.
negate : {ρ : Env Γ Ξ} {φ : Fmᴴ H Ξ} → ρ ⊮ φ → ρ ⊪ ¬ᶠ φ
negate (proved r) = proved λ k x → refuteᴿ r k x
