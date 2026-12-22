{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Proofs as do-blocks, with lemmas used as functions.
--
--   above : Theorem (∙ ▹ C ▹ C) (λ x y → ant x y ⟹ cons x y)
--   above = suppose λ h → do
--     let x = var 0 ; y = var 1
--     h₁ ← get lemma x y h         -- terms, then the premise
--     h₂ ← find (get other y h₁)   -- it concludes ∃ n. …
--     let n = var 2
--     h₃ ← get third x n h₂
--     done h₃
--
-- get adds a lemma's conclusion to the hypotheses; find and find₂ also
-- open one or two ∃ at its head. Terms and hypothesis names stay valid
-- in every later context.
-- Statements name their variables; element-level proofs of lemmas take
-- one element per variable.  Everything is derived from
-- Proof.Syntax and Proof.Soundness.
--
-- Open this module or Categories.Internal.Do.*, not both: they share
-- names (obtain, give, inl, inr, absurd, _>>=_).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Rules
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_)
open import Data.Bool.Base using (true; if_then_else_)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; pred; _≡ᵇ_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong)

open import Categories.Internal.Logic regular extensive using (Cover; Locally; _▸_; _⊙_)
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Theory.Semantics.Core regular extensive using (⊨⇒entails)
import Categories.Internal.Proof.Syntax regular extensive as Syntax
open import Categories.Internal.Proof.Syntax regular extensive public hiding (cases)
open import Categories.Internal.Proof.Soundness regular extensive public

open Category 𝒞
open Cover using (cover)

private
  variable
    Γ Θ : Ctx
    a : Level

------------------------------------------------------------------------
-- The hypothesis at level n, in whatever list it is used

Hyp : ℕ → Set (o ⊔ ℓ ⊔ e)
Hyp n = ∀ {Γ} {H : Hyps Γ} → H ⊢ atʰ H n

private
  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  newest : {H : Hyps Γ} {φ : Fm Γ} → (φ ∷ H) ⊢ φ
  newest {H = H} {φ} = subst ((φ ∷ H) ⊢_)
    (cong (if_then φ else atʰ H (length H)) (≡ᵇ-refl (length H))) (hyp (length H))

-- A case split ends a block: each branch proves the goal, with its
-- disjunct as a new hypothesis.
cases : {H : Hyps Γ} {G φ ψ : Fm Γ} → H ⊢ φ ∨ᶠ ψ →
        (Hyp (length H) → Proof Γ (φ ∷ H) G) → (Hyp (length H) → Proof Γ (ψ ∷ H) G) → Proof Γ H G
cases d l r = Syntax.cases d (l (hyp _)) (r (hyp _))

------------------------------------------------------------------------
-- Actions: what a line of a do-block does to the context.  The new
-- context is written in the type, never computed from the lemma: a
-- computed one is carried inside every later formula, and checking time
-- grows exponentially with the length of the proof.

record Action {Γ} (H : Hyps Γ) {Γ′} (H′ : Hyps Γ′) (w : Fm Γ → Fm Γ′) : Set (o ⊔ ℓ ⊔ e) where
  constructor action
  field run : ∀ {G} → Proof Γ′ H′ (w G) → Proof Γ H G

open Action

infixl 1 _>>=_

_>>=_ : ∀ {Γ Γ′} {H : Hyps Γ} {H′ : Hyps Γ′} {w G} → Action H H′ w →
        (Hyp (pred (length H′)) → Proof Γ′ H′ (w G)) → Proof Γ H G
a >>= q = run a (q (hyp _))

-- Open an ∃ that a lemma concluded: one new variable.
find : ∀ {Γ X} {H : Hyps Γ} {φ : Fm (Γ ▹ X)} → Action H (∃ᶠ X φ ∷ H) (λ G → G) →
       Action H (φ ∷ wkʰ (∃ᶠ X φ ∷ H)) wkᶠ
find a = action λ q → run a (obtain newest q)

-- ... and two.
find₂ : ∀ {Γ X Y} {H : Hyps Γ} {φ : Fm (Γ ▹ X ▹ Y)} → Action H (∃ᶠ X (∃ᶠ Y φ) ∷ H) (λ G → G) →
        Action H (φ ∷ wkʰ (∃ᶠ Y φ ∷ wkʰ (∃ᶠ X (∃ᶠ Y φ) ∷ H))) (λ G → wkᶠ (wkᶠ G))
find₂ a = action λ q → run a (obtain newest (obtain newest q))

-- One argument per variable of Θ: Tmᶠ Γ X₁ → … → R
Curried : (Γ Θ : Ctx) → (Tms Γ Θ → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
Curried Γ ∙       K = K tt
Curried Γ (Θ ▹ X) K = Curried Γ Θ (λ σ → (t : Tmᶠ Γ X) → K (σ , t))

curried : ∀ Θ {K : Tms Γ Θ → Set (o ⊔ ℓ ⊔ e)} → ((σ : Tms Γ Θ) → K σ) → Curried Γ Θ K
curried ∙       f = f tt
curried (Θ ▹ X) f = curried Θ (λ σ t → f (σ , t))

get : {H : Hyps Γ} (L : Lemma) →
      Curried Γ (Lemma.ctx L) (λ σ → H ⊢ subᶠ ⌊ σ ⌋ (Lemma.ant L) →
                                     Action H (subᶠ ⌊ σ ⌋ (Lemma.cons L) ∷ H) (λ G → G))
get L = curried (Lemma.ctx L) (λ σ p → action (use L σ p))

------------------------------------------------------------------------
-- Statements with named variables

infix 1 _⟹_

record Sequent (Θ : Ctx) : Set (o ⊔ ℓ ⊔ e) where
  constructor _⟹_
  field ante succ : Fm Θ

open Sequent public

Named : Ctx → Ctx → Set (o ⊔ ℓ ⊔ e) → Set (o ⊔ ℓ ⊔ e)
Named Γ Θ R = Curried Γ Θ (λ _ → R)

private
  uncurried : ∀ Θ {R} → Named Γ Θ R → Tms Γ Θ → R
  uncurried ∙       r _       = r
  uncurried (Θ ▹ X) f (σ , t) = uncurried Θ {Tmᶠ _ X → _} f σ t

  wkˢ : ∀ {X} Θ → Tms Γ Θ → Tms (Γ ▹ X) Θ
  wkˢ ∙       _       = tt
  wkˢ (Θ ▹ Y) (σ , t) = wkˢ Θ σ , wkᵗ t

  variables : ∀ Θ → Tms Θ Θ
  variables ∙       = tt
  variables (Θ ▹ X) = wkˢ Θ (variables Θ) , v₀

_at-variables : ∀ {Θ} → Named Θ Θ (Sequent Θ) → Sequent Θ
_at-variables {Θ} s = uncurried Θ s (variables Θ)

-- One element per variable: (x₁ : Δ ⇒ X₁) → … → K ρ
levelᵉ : Ctx → Level → Level
levelᵉ ∙       a = a
levelᵉ (Θ ▹ X) a = levelᵉ Θ (ℓ ⊔ a)

Elements : ∀ {Δ} (Θ : Ctx) → (Env Δ Θ → Set a) → Set (levelᵉ Θ a)
Elements         ∙       K = K tt
Elements {Δ = Δ} (Θ ▹ X) K = Elements Θ (λ ρ → (x : Δ ⇒ X) → K (ρ , x))

private
  elements : ∀ {Δ} Θ {K : Env Δ Θ → Set a} → Elements Θ K → (ρ : Env Δ Θ) → K ρ
  elements ∙       f _       = f
  elements (Θ ▹ X) f (ρ , x) = elements Θ f ρ x

  -- the inverse of elements
  tabulate : ∀ {Δ} Θ {K : Env Δ Θ → Set a} → ((ρ : Env Δ Θ) → K ρ) → Elements Θ K
  tabulate ∙       f = f tt
  tabulate (Θ ▹ X) f = tabulate Θ (λ ρ x → f (ρ , x))

-- A lemma proved at elements.
fact : ∀ Θ (s : Named Θ Θ (Sequent Θ)) →
       let q = s at-variables in
       (∀ {Δ} → Elements {Δ = Δ} Θ (λ ρ → ρ ⊨ ante q → ρ ⊨ succ q)) → Lemma
fact Θ s h = lemma Θ (ante q) (succ q) (⊨⇒entails (ante q) (succ q) (elements Θ h))
  where q = s at-variables

-- A theorem: its conclusion, supposing its antecedent. A data type, so
-- that the statement is inferred wherever the theorem is used.
data Theorem (Θ : Ctx) (s : Named Θ Θ (Sequent Θ)) : Set (o ⊔ ℓ ⊔ e) where
  suppose : (Hyp 0 → Proof Θ (ante (s at-variables) ∷ []) (succ (s at-variables))) → Theorem Θ s

derivation : ∀ {Θ s} → Theorem Θ s → Proof Θ (ante (s at-variables) ∷ []) (succ (s at-variables))
derivation (suppose p) = p (hyp 0)

theorem : ∀ {Θ s} → Theorem Θ s → Lemma
theorem {Θ} {s} t = lemma Θ (ante q) (succ q)
  (⊨⇒entails (ante q) (succ q) (λ ρ h → soundness (derivation t) ρ (h , tt)))
  where q = s at-variables

-- A theorem read at elements, one per variable: what a module exports.
at-elements : ∀ {Θ s} → Theorem Θ s → ∀ {Δ} → Elements {Δ = Δ} Θ (λ ρ →
              ρ ⊨ ante (s at-variables) → ρ ⊨ succ (s at-variables))
at-elements {Θ} t = tabulate Θ (λ ρ h → soundness (derivation t) ρ (h , tt))

-- Two ∃s, read on one cover. Defined here rather than in Soundness:
-- re-exported from there, matching on its result took over a minute.
∃₂-elim : ∀ {Δ X Y} (φ : Fm (Γ ▹ X ▹ Y)) (ρ : Env Δ Γ) → ρ ⊨ ∃ᶠ X (∃ᶠ Y φ) →
          Locally (λ k → Σ[ x ∈ _ ⇒ X ] Σ[ y ∈ _ ⇒ Y ] (((ρ ∘ᵉ k , x) , y) ⊨ φ))
∃₂-elim φ ρ (c ▸ (x , (d ▸ (y , p)))) =
  c ⊙ d ▸ (x ∘ cover d , y , ⊨-resp φ ((∘ᵉ-assoc ρ (cover c) (cover d) , Equiv.refl) , Equiv.refl) p)

sound∃₂ : ∀ {Δ X Y} {H : Hyps Γ} {φ : Fm (Γ ▹ X ▹ Y)} → Proof Γ H (∃ᶠ X (∃ᶠ Y φ)) →
          (ρ : Env Δ Γ) → Holds ρ H →
          Locally (λ k → Σ[ x ∈ _ ⇒ X ] Σ[ y ∈ _ ⇒ Y ] (((ρ ∘ᵉ k , x) , y) ⊨ φ))
sound∃₂ {φ = φ} p ρ hs = ∃₂-elim φ ρ (soundness p ρ hs)
