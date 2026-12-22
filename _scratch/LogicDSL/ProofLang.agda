{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Prototype: a proof language for coherent logic over Formula.  A proof
-- is a tree with no stages in it; one soundness theorem reads it at
-- every stage.
--
-- Variables and hypotheses are numbered from the outside, so a number
-- keeps its meaning under new binders. Name them with let:
--     let n = var 0 ; h = 1 in …
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module ProofLang {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_) renaming (zero to 0ℓ)
open import Agda.Primitive using (Setω)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Function.Bundles using (module Equivalence)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length; map)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)

open import Categories.Internal.Logic regular extensive using (Sub; _≤ₛ_; ⊩-≤; ⊩-resp-≈; Cover; BinaryCover; _▸_; mapᴸ)
open import Categories.Internal.Formula regular extensive

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian using (Term; ‵_; ‵!; _⊚_; ‵⟨_,_⟩)

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Θ : Ctx
    X Y : Obj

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
-- formula; Semantics.⊨⇒entails gets it from the reading at environments.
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

------------------------------------------------------------------------
-- The one theorem

lvlʰ : Hyps Γ → Level
lvlʰ []      = 0ℓ
lvlʰ (φ ∷ H) = lvl φ ⊔ lvlʰ H

Holds : ∀ {Δ} → Env Δ Γ → (H : Hyps Γ) → Set (lvlʰ H)
Holds ρ []      = 𝟙
Holds ρ (φ ∷ H) = (ρ ⊨ φ) × Holds ρ H

-- In Setω because the level of ρ ⊨ G depends on G.
Soundness : Setω
Soundness = ∀ {Γ} {H : Hyps Γ} {G : Fm Γ} → Proof Γ H G →
            ∀ {Δ} (ρ : Env Δ Γ) → Holds ρ H → ρ ⊨ G

------------------------------------------------------------------------
-- Substitution is evaluation of the environment

envˢ : ∀ {Δ} → Sb Γ Θ → Env Δ Γ → Env Δ Θ
envˢ {Θ = ∙}     σ ρ = tt
envˢ {Θ = Θ ▹ X} σ ρ = envˢ (λ i → σ (there i)) ρ , σ here ⟨ ρ ⟩ᵗ

lookup-envˢ : ∀ {Δ} (σ : Sb Γ Θ) (ρ : Env Δ Γ) (x : Θ ∋ X) → lookup (envˢ σ ρ) x ≈ σ x ⟨ ρ ⟩ᵗ
lookup-envˢ σ ρ here      = Equiv.refl
lookup-envˢ σ ρ (there x) = lookup-envˢ (λ i → σ (there i)) ρ x

sub-term : ∀ {Δ} (σ : Sb Γ Θ) (ρ : Env Δ Γ) (t : Tmᶠ Θ X) → subᵗ σ t ⟨ ρ ⟩ᵗ ≈ t ⟨ envˢ σ ρ ⟩ᵗ
sub-term σ ρ (‵ x)      = ⟺ (lookup-envˢ σ ρ x)
sub-term σ ρ (‵! c)     = Equiv.refl
sub-term σ ρ (f ⊚ t)    = refl⟩∘⟨ sub-term σ ρ t
sub-term σ ρ ‵⟨ s , t ⟩ = ⟨⟩-cong₂ (sub-term σ ρ s) (sub-term σ ρ t)

wk-term : ∀ {Δ} (t : Tmᶠ Γ X) (ρ : Env Δ Γ) (b : Δ ⇒ Y) → wkᵗ t ⟨ ρ , b ⟩ᵗ ≈ t ⟨ ρ ⟩ᵗ
wk-term (‵ x)      ρ b = Equiv.refl
wk-term (‵! c)     ρ b = Equiv.refl
wk-term (f ⊚ t)    ρ b = refl⟩∘⟨ wk-term t ρ b
wk-term ‵⟨ s , t ⟩ ρ b = ⟨⟩-cong₂ (wk-term s ρ b) (wk-term t ρ b)

envˢ-wk : ∀ {Δ} (σ : Sb Γ Θ) (ρ : Env Δ Γ) (b : Δ ⇒ Y) →
          envˢ (λ i → wkᵗ (σ i)) (ρ , b) ≈ᵉ envˢ σ ρ
envˢ-wk {Θ = ∙}     σ ρ b = tt
envˢ-wk {Θ = Θ ▹ X} σ ρ b = envˢ-wk (λ i → σ (there i)) ρ b , wk-term (σ here) ρ b

envˢ-var : ∀ {Δ} (ρ : Env Δ Γ) → envˢ (λ i → ‵ i) ρ ≈ᵉ ρ
envˢ-var {Γ = ∙}     ρ       = tt
envˢ-var {Γ = Γ ▹ X} (ρ , b) =
  ≈ᵉ-trans (envˢ-wk (λ i → ‵ i) ρ b) (envˢ-var ρ) , Equiv.refl

envˢ-∘ : ∀ {Δ Δ′} (σ : Sb Γ Θ) (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) → envˢ σ (ρ ∘ᵉ k) ≈ᵉ envˢ σ ρ ∘ᵉ k
envˢ-∘ {Θ = ∙}     σ ρ k = tt
envˢ-∘ {Θ = Θ ▹ X} σ ρ k = envˢ-∘ (λ i → σ (there i)) ρ k , ⟺ (⟨⟩ᵗ-∘ (σ here) ρ k)

envˢ-lift : ∀ {Δ Δ′} (σ : Sb Γ Θ) (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) (b : Δ′ ⇒ Y) →
            envˢ (liftˢ {Y = Y} σ) (ρ ∘ᵉ k , b) ≈ᵉ (envˢ σ ρ ∘ᵉ k , b)
envˢ-lift σ ρ k b = ≈ᵉ-trans (envˢ-wk σ (ρ ∘ᵉ k) b) (envˢ-∘ σ ρ k) , Equiv.refl

sub→ : ∀ {Δ} (σ : Sb Γ Θ) (φ : Fm Θ) (ρ : Env Δ Γ) → ρ ⊨ subᶠ σ φ → envˢ σ ρ ⊨ φ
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

sub← : ∀ {Δ} (σ : Sb Γ Θ) (φ : Fm Θ) (ρ : Env Δ Γ) → envˢ σ ρ ⊨ φ → ρ ⊨ subᶠ σ φ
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

------------------------------------------------------------------------
-- Hypotheses

holds-atʰ : ∀ {Δ} (H : Hyps Γ) (ρ : Env Δ Γ) → Holds ρ H → (n : ℕ) → ρ ⊨ atʰ H n
holds-atʰ []      ρ _        n = tt
holds-atʰ (φ ∷ H) ρ (p , hs) n with length H ≡ᵇ n
... | true  = p
... | false = holds-atʰ H ρ hs n

holds-stable : ∀ {Δ Δ′} (H : Hyps Γ) {ρ : Env Δ Γ} (k : Δ′ ⇒ Δ) → Holds ρ H → Holds (ρ ∘ᵉ k) H
holds-stable []      k _        = tt
holds-stable (φ ∷ H) k (p , hs) = ⊨-stable φ k p , holds-stable H k hs

wk-env : ∀ {Δ} (ρ : Env Δ Γ) (b : Δ ⇒ X) → envˢ (λ i → ‵ there i) (ρ , b) ≈ᵉ ρ
wk-env ρ b = ≈ᵉ-trans (envˢ-wk (λ i → ‵ i) ρ b) (envˢ-var ρ)

wk→ : ∀ {Δ} (φ : Fm Γ) (ρ : Env Δ Γ) (b : Δ ⇒ X) → ρ ⊨ φ → (ρ , b) ⊨ wkᶠ φ
wk→ φ ρ b p = sub← (λ i → ‵ there i) φ (ρ , b) (⊨-resp φ (≈ᵉ-sym (wk-env ρ b)) p)

wk← : ∀ {Δ} (φ : Fm Γ) (ρ : Env Δ Γ) (b : Δ ⇒ X) → (ρ , b) ⊨ wkᶠ φ → ρ ⊨ φ
wk← φ ρ b p = ⊨-resp φ (wk-env ρ b) (sub→ (λ i → ‵ there i) φ (ρ , b) p)

holds-wk : ∀ {Δ} (H : Hyps Γ) (ρ : Env Δ Γ) (b : Δ ⇒ X) → Holds ρ H → Holds (ρ , b) (wkʰ H)
holds-wk []      ρ b _        = tt
holds-wk (φ ∷ H) ρ b (p , hs) = wk→ φ ρ b p , holds-wk H ρ b hs

------------------------------------------------------------------------
-- Soundness

apply : ∀ {Δ} (L : Lemma) (σ : Tms Γ (Lemma.ctx L)) (ρ : Env Δ Γ) →
        ρ ⊨ subᶠ ⌊ σ ⌋ (Lemma.ant L) → ρ ⊨ subᶠ ⌊ σ ⌋ (Lemma.cons L)
apply (lemma Θ a c v) σ ρ p =
  sub← ⌊ σ ⌋ c ρ (to (sound c ρ′) (⊩-≤ v (from (sound a ρ′) (sub→ ⌊ σ ⌋ a ρ p))))
  where ρ′ = envˢ ⌊ σ ⌋ ρ

evidence : ∀ {Δ} {H : Hyps Γ} {G : Fm Γ} → H ⊢ G → (ρ : Env Δ Γ) → Holds ρ H → ρ ⊨ G
evidence {H = H} (hyp n) ρ hs = holds-atʰ H ρ hs n
evidence triv          ρ hs = tt
evidence (p ,, q)      ρ hs = evidence p ρ hs , evidence q ρ hs
evidence (fstᵖ p)      ρ hs = proj₁ (evidence p ρ hs)
evidence (sndᵖ p)      ρ hs = proj₂ (evidence p ρ hs)
evidence (inl {φ} {ψ} p) ρ hs = ⊨-∨₁ φ ψ (evidence p ρ hs)
evidence (inr {φ} {ψ} p) ρ hs = ⊨-∨₂ φ ψ (evidence p ρ hs)
evidence (give {φ = φ} t p) ρ hs =
  ⊨-∃-intro φ (t ⟨ ρ ⟩ᵗ)
    (⊨-resp φ (envˢ-var ρ , Equiv.refl) (sub→ (one t) φ ρ (evidence p ρ hs)))
evidence reflᵖ         ρ hs = Equiv.refl
evidence (symᵖ p)      ρ hs = ⟺ (evidence p ρ hs)
evidence (transᵖ p q)  ρ hs = evidence p ρ hs ○ evidence q ρ hs
evidence (congᵖ f p)   ρ hs = refl⟩∘⟨ evidence p ρ hs
evidence (pairᵖ p q)   ρ hs = ⟨⟩-cong₂ (evidence p ρ hs) (evidence q ρ hs)
evidence (conv e p)    ρ hs = ⊩-resp-≈ (⟺ (evidence e ρ hs)) (evidence p ρ hs)
evidence (law h)       ρ hs = h ρ
evidence (by L σ p)    ρ hs = apply L σ ρ (evidence p ρ hs)

soundness : Soundness
soundness (done p)        ρ hs = evidence p ρ hs
soundness (have φ p q)    ρ hs = soundness q ρ (evidence p ρ hs , hs)
soundness (use L σ p q)   ρ hs = soundness q ρ (apply L σ ρ (evidence p ρ hs) , hs)
soundness {H = H} {G = G} (cases d l r) ρ hs =
  let c , a , b = evidence d ρ hs
  in ⊨-glue G c (soundness l (ρ ∘ᵉ e₁ c) (a , holds-stable H (e₁ c) hs))
                (soundness r (ρ ∘ᵉ e₂ c) (b , holds-stable H (e₂ c) hs))
soundness {H = H} {G = G} (obtain d q) ρ hs with evidence d ρ hs
... | c ▸ (b , p) = ⊨-local G c
  (wk← G (ρ ∘ᵉ cover c) b
    (soundness q (ρ ∘ᵉ cover c , b) (p , holds-wk H (ρ ∘ᵉ cover c) b (holds-stable H (cover c) hs))))
soundness {G = G} (absurd p) ρ hs = ⊨-initial G (evidence p ρ hs)

------------------------------------------------------------------------
-- Two proofs written in the language, and what soundness gives for one.

module Examples {A B : Obj} (P Q : Sub A) (R : Sub B) (f : A ⇒ B)
                (f-maps : Valid {Θ = ∙ ▹ A} (v₀ ∈ᶠ P) ((f ⊚ v₀) ∈ᶠ R)) where

  -- ∃ x. P x ∨ Q x  ⊢  (∃ y. Q y) ∨ (∃ z. P z)
  swap : Proof ∙ (∃ᶠ A ((v₀ ∈ᶠ P) ∨ᶠ (v₀ ∈ᶠ Q)) ∷ [])
                 (∃ᶠ A (v₀ ∈ᶠ Q) ∨ᶠ ∃ᶠ A (v₀ ∈ᶠ P))
  swap =
    obtain (hyp 0) let x = var 0 in
    cases (hyp 1)
      (done (inr (give x (hyp 2))))
      (done (inl (give x (hyp 2))))

  image : Lemma
  image = lemma (∙ ▹ A) (v₀ ∈ᶠ P) ((f ⊚ v₀) ∈ᶠ R) f-maps

  -- ∃ x. P x  ⊢  ∃ y. R y
  push : Proof ∙ (∃ᶠ A (v₀ ∈ᶠ P) ∷ []) (∃ᶠ B (v₀ ∈ᶠ R))
  push =
    obtain (hyp 0) let x = var 0 in
    use image (_ , x) (hyp 1)
      (done (give (f ⊚ x) (hyp 2)))

  -- Read back into 𝒞: at any stage with an x in P there is, locally,
  -- a y in R.  (An empty environment does not determine its stage, so
  -- the stage is given.)
  push-sound : ∀ {Δ} (ρ : Env Δ ∙) →
               _⊨_ {Δ = Δ} {Γ = ∙} ρ (∃ᶠ {fr = coherent} A (v₀ ∈ᶠ P)) →
               _⊨_ {Δ = Δ} {Γ = ∙} ρ (∃ᶠ {fr = coherent} B (v₀ ∈ᶠ R))
  push-sound ρ h = soundness push {Δ = _} ρ (h , tt)
