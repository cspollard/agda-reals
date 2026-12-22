{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Two additions to ProofLang, both derived (soundness is unchanged):
--   * binders that name the new hypothesis (variables stay let-bound:
--     proof types compute on a variable, so it cannot be a lambda's);
--   * a block of two ∃ read with a single cover.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module ProofNamed {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; length)

open import Categories.Internal.Logic regular extensive using (Cover; Locally; _▸_; _⊙_)
open import Categories.Internal.Formula regular extensive
open import ProofLang regular extensive public

open Category 𝒞
open Cover using (cover)

-- The hypothesis at level n, in whatever list it is used (as var does
-- for variables).
Hyp : ℕ → Set (o ⊔ ℓ ⊔ e)
Hyp n = ∀ {Γ} {H : Hyps Γ} → H ⊢ atʰ H n

module _ {Γ : Ctx} {H : Hyps Γ} {G : Fm Γ} where

  useⁿ : (L : Lemma) (σ : Tms Γ (Lemma.ctx L)) → H ⊢ subᶠ ⌊ σ ⌋ (Lemma.ant L) →
         (Hyp (length H) → Proof Γ (subᶠ ⌊ σ ⌋ (Lemma.cons L) ∷ H) G) → Proof Γ H G
  useⁿ L σ p q = use L σ p (q (hyp (length H)))

  obtainⁿ : ∀ {X} {φ : Fm (Γ ▹ X)} → H ⊢ ∃ᶠ X φ →
            (Hyp (length H) → Proof (Γ ▹ X) (φ ∷ wkʰ H) (wkᶠ G)) → Proof Γ H G
  obtainⁿ d q = obtain d (q (hyp (length H)))

  casesⁿ : ∀ {φ ψ} → H ⊢ φ ∨ᶠ ψ →
           (Hyp (length H) → Proof Γ (φ ∷ H) G) → (Hyp (length H) → Proof Γ (ψ ∷ H) G) → Proof Γ H G
  casesⁿ d l r = cases d (l (hyp (length H))) (r (hyp (length H)))

-- ∃ x y. φ read with one cover, instead of two Locally.
∃₂-elim : ∀ {Γ Δ X Y} (φ : Fm (Γ ▹ X ▹ Y)) (ρ : Env Δ Γ) → ρ ⊨ ∃ᶠ X (∃ᶠ Y φ) →
          Locally (λ k → Σ[ a ∈ _ ⇒ X ] Σ[ b ∈ _ ⇒ Y ] (((ρ ∘ᵉ k , a) , b) ⊨ φ))
∃₂-elim φ ρ (c ▸ (a , (d ▸ (b , p)))) =
  c ⊙ d ▸ (a ∘ cover d , b , ⊨-resp φ ((∘ᵉ-assoc ρ (cover c) (cover d) , Equiv.refl) , Equiv.refl) p)

-- Soundness for a goal ∃ x y. φ, read with one cover.
sound∃₂ : ∀ {Γ Δ X Y} {H : Hyps Γ} {φ : Fm (Γ ▹ X ▹ Y)} → Proof Γ H (∃ᶠ X (∃ᶠ Y φ)) →
          (ρ : Env Δ Γ) → Holds ρ H →
          Locally (λ k → Σ[ a ∈ _ ⇒ X ] Σ[ b ∈ _ ⇒ Y ] (((ρ ∘ᵉ k , a) , b) ⊨ φ))
sound∃₂ {φ = φ} p ρ hs = ∃₂-elim φ ρ (soundness p ρ hs)
