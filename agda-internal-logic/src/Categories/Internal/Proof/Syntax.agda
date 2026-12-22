{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Proofs in coherent logic, as trees with no stages in them. Soundness
-- (Categories.Internal.Proof.Soundness) reads a proof at every stage.
--
-- Hypotheses are numbered from the outside, like the variables of
-- Categories.Internal.Formula, so a number keeps its meaning under new
-- binders. Categories.Internal.Proof.Rules gives them Agda names.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Syntax
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)

open import Categories.Internal.Logic regular extensive using (Sub; _≤ₛ_)
open import Categories.Internal.Proof.Substitution regular extensive public
open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Internal.Formula regular extensive

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian using (‵_; ‵!; _⊚_; ‵⟨_,_⟩)

open Category 𝒞

private
  variable
    Γ Θ : Ctx
    X Y : Obj

------------------------------------------------------------------------
-- Hypotheses, numbered from the outside (the newest is at the head)

Hyps : Ctx → Set (o ⊔ ℓ ⊔ e)
Hyps Γ = List (Fm Γ)

atʰ : Hyps Γ → ℕ → Fm Γ
atʰ []      n = ⊤ᶠ
atʰ (φ ∷ H) n = if length H ≡ᵇ n then φ else atʰ H n

wkʰ : Hyps Γ → Hyps (Γ ▹ X)
wkʰ = map wkᶠ

------------------------------------------------------------------------
-- Lemmas: sequents already known to hold at every stage. This is how
-- axioms, earlier results and existing semantic proofs come in.

-- Stated as entailment of subobjects, so that one level serves every
-- formula; ⊨⇒entails (Theory.Semantics.Core) gets it from the reading at environments.
Valid : (ant cons : Fm Θ) → Set (ℓ ⊔ e)
Valid ant cons = ⟦ ant ⟧ᶠ ≤ₛ ⟦ cons ⟧ᶠ

record Lemma : Set (o ⊔ ℓ ⊔ e) where
  constructor lemma
  field
    ctx   : Ctx
    ant   : Fm ctx
    cons  : Fm ctx
    valid : Valid ant cons

------------------------------------------------------------------------
-- Evidence: what follows from the hypotheses with no case split and no
-- new variable

infix 2 _⊢_

data _⊢_ {Γ : Ctx} (H : Hyps Γ) : Fm Γ → Set (o ⊔ ℓ ⊔ e) where
  hyp   : (n : ℕ) → H ⊢ atʰ H n
  triv  : H ⊢ ⊤ᶠ
  _,,_  : ∀ {φ ψ} → H ⊢ φ → H ⊢ ψ → H ⊢ φ ∧ᶠ ψ
  fstᵖ  : ∀ {φ ψ} → H ⊢ φ ∧ᶠ ψ → H ⊢ φ
  sndᵖ  : ∀ {φ ψ} → H ⊢ φ ∧ᶠ ψ → H ⊢ ψ
  inl   : ∀ {φ ψ} → H ⊢ φ → H ⊢ φ ∨ᶠ ψ
  inr   : ∀ {φ ψ} → H ⊢ ψ → H ⊢ φ ∨ᶠ ψ
  give  : ∀ {φ : Fm (Γ ▹ X)} (t : Tmᶠ Γ X) → H ⊢ φ [ t ]₀ → H ⊢ ∃ᶠ X φ
  -- equality
  reflᵖ : {t : Tmᶠ Γ X} → H ⊢ t ≐ t
  symᵖ  : {s t : Tmᶠ Γ X} → H ⊢ s ≐ t → H ⊢ t ≐ s
  transᵖ : {s t u : Tmᶠ Γ X} → H ⊢ s ≐ t → H ⊢ t ≐ u → H ⊢ s ≐ u
  congᵖ : {s t : Tmᶠ Γ X} (f : X ⇒ Y) → H ⊢ s ≐ t → H ⊢ (f ⊚ s) ≐ (f ⊚ t)
  pairᵖ : {s s′ : Tmᶠ Γ X} {t t′ : Tmᶠ Γ Y} →
          H ⊢ s ≐ s′ → H ⊢ t ≐ t′ → H ⊢ ‵⟨ s , t ⟩ ≐ ‵⟨ s′ , t′ ⟩
  conv  : {s t : Tmᶠ Γ X} {R : Sub X} → H ⊢ s ≐ t → H ⊢ t ∈ᶠ R → H ⊢ s ∈ᶠ R
  -- an equation true in every environment (ring laws and the like)
  law   : {s t : Tmᶠ Γ X} → (∀ {Δ} (ρ : Env Δ Γ) → s ⟨ ρ ⟩ᵗ ≈ t ⟨ ρ ⟩ᵗ) → H ⊢ s ≐ t
  -- a lemma used forwards, when its conclusion is needed as evidence
  by    : (L : Lemma) (σ : Tms Γ (Lemma.ctx L)) →
          H ⊢ subᶠ ⌊ σ ⌋ (Lemma.ant L) → H ⊢ subᶠ ⌊ σ ⌋ (Lemma.cons L)

------------------------------------------------------------------------
-- Proofs: forward steps; only the leaves prove the goal

data Proof (Γ : Ctx) (H : Hyps Γ) (G : Fm Γ) : Set (o ⊔ ℓ ⊔ e) where
  done   : H ⊢ G → Proof Γ H G
  -- add a hypothesis
  have   : (φ : Fm Γ) → H ⊢ φ → Proof Γ (φ ∷ H) G → Proof Γ H G
  use    : (L : Lemma) (σ : Tms Γ (Lemma.ctx L)) → H ⊢ subᶠ ⌊ σ ⌋ (Lemma.ant L) →
           Proof Γ (subᶠ ⌊ σ ⌋ (Lemma.cons L) ∷ H) G → Proof Γ H G
  -- split a disjunction
  cases  : ∀ {φ ψ} → H ⊢ φ ∨ᶠ ψ → Proof Γ (φ ∷ H) G → Proof Γ (ψ ∷ H) G → Proof Γ H G
  -- name a witness: one new variable and one new hypothesis
  obtain : ∀ {X} {φ : Fm (Γ ▹ X)} → H ⊢ ∃ᶠ X φ →
           Proof (Γ ▹ X) (φ ∷ wkʰ H) (wkᶠ G) → Proof Γ H G
  absurd : H ⊢ ⊥ᶠ → Proof Γ H G
