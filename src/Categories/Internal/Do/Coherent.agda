{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- do-notation for coherent logic (⊤ ∧ ∃ ≐ ∨ ⊥), in a coherent
-- category. ∃ and ∨ share one notation: ◇ P says that P holds on a
-- cover of the stage, or on the two pieces of a binary cover. A bind
-- gives the new stage k and the evidence, and ∨ evidence is an ordinary
-- ⊎, so cases are Agda's own:
--
--   do k , h ← split d              -- d : ρ ⊪ φ ∨ᶠ ψ
--      case h of λ where
--        (inj₁ p) → …               -- the goal at stage k
--        (inj₂ q) → …
--
-- The rest of the block runs once per branch, and the two results glue.
-- Impossible branches are closed by exfalso.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Do.Coherent
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive

open import Categories.Internal.Do.Base regular extensive public hiding (obtain)
import Categories.Internal.Do.Base regular extensive as Base

open Category 𝒞
open HomReasoning
open Cover using (cover)
open BinaryCover using (e₁; e₂)

private variable
  Γ X : Obj
  Ξ : Ctx
  fr : Fragment
  p : Level

------------------------------------------------------------------------
-- Descent over a binary cover, for every goal

descend∨ : (g : Goal Γ) (b : BinaryCover Γ) → ⊢ g ↾ e₁ b → ⊢ g ↾ e₂ b → ⊢ g
descend∨ (holds ρ φ)   b (proved p) (proved q) = proved (⊨-glue φ b p q)
descend∨ (refutes ρ φ) b (proved r) (proved s) = proved (refute-glue (Sat-Stable φ ρ) b
  (mapᴿ (λ j x → ⊨-resp φ (≈ᵉ-sym (∘ᵉ-assoc ρ (e₁ b) j)) x) r)
  (mapᴿ (λ j x → ⊨-resp φ (≈ᵉ-sym (∘ᵉ-assoc ρ (e₂ b) j)) x) s))
descend∨ false         b (proved i) (proved j) = proved (initial-glue b i j)

------------------------------------------------------------------------
-- The notation

data ◇ {Γ : Obj} (P : ∀ {Δ} → Δ ⇒ Γ → Set p) : Set (o ⊔ ℓ ⊔ e ⊔ p) where
  one : (c : Cover Γ) → P (cover c) → ◇ P
  two : (b : BinaryCover Γ) → P (e₁ b) → P (e₂ b) → ◇ P

-- An existing Locally statement (an axiom, a library lemma).
choose : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Locally P → ◇ P
choose (c ▸ x) = one c x

infixl 1 _>>=_
_>>=_ : {g : Goal Γ} {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → ◇ P →
        (∀ {Δ} (kx : Σ[ k ∈ Δ ⇒ Γ ] P k) → ⊢ g ↾ proj₁ kx) → ⊢ g
_>>=_ {g = g} (one c x)   f = descend∃ g c (f (cover c , x))
_>>=_ {g = g} (two b x y) f = descend∨ g b (f (e₁ b , x)) (f (e₂ b , y))

------------------------------------------------------------------------
-- ∃ and ∨

obtain : {ρ : Env Γ Ξ} {φ : Formula fr (Ξ ▹ X)} → ρ ⊪ ∃ᶠ X φ →
         ◇ (λ {Δ} k → Σ[ b ∈ Δ ⇒ X ] ((ρ ∘ᵉ k , b) ⊪ φ))
obtain h = choose (Base.obtain h)

split : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ φ ∨ᶠ ψ →
        ◇ (λ k → (ρ ∘ᵉ k ⊪ φ) ⊎ (ρ ∘ᵉ k ⊪ ψ))
split (proved (b , p , q)) = two b (inj₁ (proved p)) (inj₂ (proved q))

inl : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ φ → ρ ⊪ φ ∨ᶠ ψ
inl {φ = φ} {ψ} (proved p) = proved (⊨-∨₁ φ ψ p)

inr : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ ψ → ρ ⊪ φ ∨ᶠ ψ
inr {φ = φ} {ψ} (proved q) = proved (⊨-∨₂ φ ψ q)
