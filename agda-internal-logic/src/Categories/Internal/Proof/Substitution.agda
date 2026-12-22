{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Substitution in coherent formulas, and its meaning: substituting is
-- evaluating the environment (sub→, sub←).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Substitution
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Data.Product.Base using (_×_; _,_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Internal.Logic regular extensive using (⊩-resp-≈; BinaryCover; mapᴸ)
open import Categories.Internal.Formula regular extensive

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian using (‵_; ‵!; _⊚_; ‵⟨_,_⟩)

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian) using (⟨⟩-cong₂)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Θ : Ctx
    X Y : Obj
    Δ Δ′ : Obj

------------------------------------------------------------------------
-- Substitution and weakening (definitions, needed to state the rules)

Sb : Ctx → Ctx → Set (o ⊔ ℓ)
Sb Γ Θ = ∀ {X} → Θ ∋ X → Tmᶠ Γ X

subᵗ : Sb Γ Θ → Tmᶠ Θ X → Tmᶠ Γ X
subᵗ σ (‵ x)      = σ x
subᵗ σ (‵! c)     = ‵! c
subᵗ σ (f ⊚ t)    = f ⊚ subᵗ σ t
subᵗ σ ‵⟨ s , t ⟩ = ‵⟨ subᵗ σ s , subᵗ σ t ⟩

liftˢ : Sb Γ Θ → Sb (Γ ▹ Y) (Θ ▹ Y)
liftˢ σ here      = v₀
liftˢ σ (there i) = wkᵗ (σ i)

subᶠ : Sb Γ Θ → Fm Θ → Fm Γ
subᶠ σ (t ∈ᶠ R) = subᵗ σ t ∈ᶠ R
subᶠ σ (s ≐ t)  = subᵗ σ s ≐ subᵗ σ t
subᶠ σ ⊤ᶠ       = ⊤ᶠ
subᶠ σ ⊥ᶠ       = ⊥ᶠ
subᶠ σ (φ ∧ᶠ ψ) = subᶠ σ φ ∧ᶠ subᶠ σ ψ
subᶠ σ (φ ∨ᶠ ψ) = subᶠ σ φ ∨ᶠ subᶠ σ ψ
subᶠ σ (∃ᶠ X φ) = ∃ᶠ X (subᶠ (liftˢ σ) φ)

wkᶠ : Fm Γ → Fm (Γ ▹ X)
wkᶠ = subᶠ (λ i → ‵ there i)

-- A tuple of terms, one for each variable of Θ.
Tms : Ctx → Ctx → Set (o ⊔ ℓ)
Tms Γ ∙       = 𝟙
Tms Γ (Θ ▹ X) = Tms Γ Θ × Tmᶠ Γ X

⌊_⌋ : Tms Γ Θ → Sb Γ Θ
⌊_⌋ {Θ = Θ ▹ X} (σ , t) here      = t
⌊_⌋ {Θ = Θ ▹ X} (σ , t) (there i) = ⌊ σ ⌋ i

-- The body of an ∃ at a term.
one : Tmᶠ Γ X → Sb Γ (Γ ▹ X)
one t here      = t
one t (there i) = ‵ i

_[_]₀ : Fm (Γ ▹ X) → Tmᶠ Γ X → Fm Γ
φ [ t ]₀ = subᶠ (one t) φ

------------------------------------------------------------------------
-- Substitution is evaluation of the environment

envˢ : Sb Γ Θ → Env Δ Γ → Env Δ Θ
envˢ {Θ = ∙}     σ ρ = tt
envˢ {Θ = Θ ▹ X} σ ρ = envˢ (λ i → σ (there i)) ρ , σ here ⟨ ρ ⟩ᵗ

private
  lookup-envˢ : (σ : Sb Γ Θ) (ρ : Env Δ Γ) (x : Θ ∋ X) → lookup (envˢ σ ρ) x ≈ σ x ⟨ ρ ⟩ᵗ
  lookup-envˢ σ ρ here      = Equiv.refl
  lookup-envˢ σ ρ (there x) = lookup-envˢ (λ i → σ (there i)) ρ x

sub-term : (σ : Sb Γ Θ) (ρ : Env Δ Γ) (t : Tmᶠ Θ X) → subᵗ σ t ⟨ ρ ⟩ᵗ ≈ t ⟨ envˢ σ ρ ⟩ᵗ
sub-term σ ρ (‵ x)      = ⟺ (lookup-envˢ σ ρ x)
sub-term σ ρ (‵! c)     = Equiv.refl
sub-term σ ρ (f ⊚ t)    = refl⟩∘⟨ sub-term σ ρ t
sub-term σ ρ ‵⟨ s , t ⟩ = ⟨⟩-cong₂ (sub-term σ ρ s) (sub-term σ ρ t)

private
  wk-term : (t : Tmᶠ Γ X) (ρ : Env Δ Γ) (b : Δ ⇒ Y) → wkᵗ t ⟨ ρ , b ⟩ᵗ ≈ t ⟨ ρ ⟩ᵗ
  wk-term (‵ x)      ρ b = Equiv.refl
  wk-term (‵! c)     ρ b = Equiv.refl
  wk-term (f ⊚ t)    ρ b = refl⟩∘⟨ wk-term t ρ b
  wk-term ‵⟨ s , t ⟩ ρ b = ⟨⟩-cong₂ (wk-term s ρ b) (wk-term t ρ b)

  envˢ-wk : (σ : Sb Γ Θ) (ρ : Env Δ Γ) (b : Δ ⇒ Y) →
            envˢ (λ i → wkᵗ (σ i)) (ρ , b) ≈ᵉ envˢ σ ρ
  envˢ-wk {Θ = ∙}     σ ρ b = tt
  envˢ-wk {Θ = Θ ▹ X} σ ρ b = envˢ-wk (λ i → σ (there i)) ρ b , wk-term (σ here) ρ b

envˢ-var : (ρ : Env Δ Γ) → envˢ (λ i → ‵ i) ρ ≈ᵉ ρ
envˢ-var {Γ = ∙}     ρ       = tt
envˢ-var {Γ = Γ ▹ X} (ρ , b) =
  ≈ᵉ-trans (envˢ-wk (λ i → ‵ i) ρ b) (envˢ-var ρ) , Equiv.refl

envˢ-∘ : (σ : Sb Γ Θ) (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) → envˢ σ (ρ ∘ᵉ k) ≈ᵉ envˢ σ ρ ∘ᵉ k
envˢ-∘ {Θ = ∙}     σ ρ k = tt
envˢ-∘ {Θ = Θ ▹ X} σ ρ k = envˢ-∘ (λ i → σ (there i)) ρ k , ⟺ (⟨⟩ᵗ-∘ (σ here) ρ k)

private
  envˢ-lift : (σ : Sb Γ Θ) (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) (b : Δ′ ⇒ Y) →
              envˢ (liftˢ {Y = Y} σ) (ρ ∘ᵉ k , b) ≈ᵉ (envˢ σ ρ ∘ᵉ k , b)
  envˢ-lift σ ρ k b = ≈ᵉ-trans (envˢ-wk σ (ρ ∘ᵉ k) b) (envˢ-∘ σ ρ k) , Equiv.refl

sub→ : (σ : Sb Γ Θ) (φ : Fm Θ) (ρ : Env Δ Γ) → ρ ⊨ subᶠ σ φ → envˢ σ ρ ⊨ φ
sub→ σ (t ∈ᶠ R) ρ p = ⊩-resp-≈ (sub-term σ ρ t) p
sub→ σ (s ≐ t)  ρ p = ⟺ (sub-term σ ρ s) ○ p ○ sub-term σ ρ t
sub→ σ ⊤ᶠ       ρ p = tt
sub→ σ ⊥ᶠ       ρ p = p
sub→ σ (φ ∧ᶠ ψ) ρ (p , q) = sub→ σ φ ρ p , sub→ σ ψ ρ q
sub→ σ (φ ∨ᶠ ψ) ρ (c , p , q) =
  c , ⊨-resp φ (envˢ-∘ σ ρ (e₁ c)) (sub→ σ φ (ρ ∘ᵉ e₁ c) p)
    , ⊨-resp ψ (envˢ-∘ σ ρ (e₂ c)) (sub→ σ ψ (ρ ∘ᵉ e₂ c) q)
sub→ σ (∃ᶠ X φ) ρ p = mapᴸ (λ k (b , q) →
  b , ⊨-resp φ (envˢ-lift σ ρ k b) (sub→ (liftˢ σ) φ (ρ ∘ᵉ k , b) q)) p

sub← : (σ : Sb Γ Θ) (φ : Fm Θ) (ρ : Env Δ Γ) → envˢ σ ρ ⊨ φ → ρ ⊨ subᶠ σ φ
sub← σ (t ∈ᶠ R) ρ p = ⊩-resp-≈ (⟺ (sub-term σ ρ t)) p
sub← σ (s ≐ t)  ρ p = sub-term σ ρ s ○ p ○ ⟺ (sub-term σ ρ t)
sub← σ ⊤ᶠ       ρ p = tt
sub← σ ⊥ᶠ       ρ p = p
sub← σ (φ ∧ᶠ ψ) ρ (p , q) = sub← σ φ ρ p , sub← σ ψ ρ q
sub← σ (φ ∨ᶠ ψ) ρ (c , p , q) =
  c , sub← σ φ (ρ ∘ᵉ e₁ c) (⊨-resp φ (≈ᵉ-sym (envˢ-∘ σ ρ (e₁ c))) p)
    , sub← σ ψ (ρ ∘ᵉ e₂ c) (⊨-resp ψ (≈ᵉ-sym (envˢ-∘ σ ρ (e₂ c))) q)
sub← σ (∃ᶠ X φ) ρ p = mapᴸ (λ k (b , q) →
  b , sub← (liftˢ σ) φ (ρ ∘ᵉ k , b) (⊨-resp φ (≈ᵉ-sym (envˢ-lift σ ρ k b)) q)) p

-- ... in particular for weakening.
private
  wk-env : (ρ : Env Δ Γ) (b : Δ ⇒ X) → envˢ (λ i → ‵ there i) (ρ , b) ≈ᵉ ρ
  wk-env ρ b = ≈ᵉ-trans (envˢ-wk (λ i → ‵ i) ρ b) (envˢ-var ρ)

wk→ : (φ : Fm Γ) (ρ : Env Δ Γ) (b : Δ ⇒ X) → ρ ⊨ φ → (ρ , b) ⊨ wkᶠ φ
wk→ φ ρ b p = sub← (λ i → ‵ there i) φ (ρ , b) (⊨-resp φ (≈ᵉ-sym (wk-env ρ b)) p)

wk← : (φ : Fm Γ) (ρ : Env Δ Γ) (b : Δ ⇒ X) → (ρ , b) ⊨ wkᶠ φ → ρ ⊨ φ
wk← φ ρ b p = ⊨-resp φ (wk-env ρ b) (sub→ (λ i → ‵ there i) φ (ρ , b) p)
