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
-- A statement is a function of terms in any context, so that the type of
-- get L t … is L's statement at those terms, as written; write ∃ in a
-- statement with ∃ˢ. fact and theorem take a proof of Natural (applying
-- the statement is substituting in it), which is always refl.
-- Element-level proofs of lemmas take one element per variable.
-- Everything is derived from Proof.Syntax and Proof.Soundness.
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
open import Data.List.Base using (length)
-- Re-exported so that hypothesis lists print as φ ∷ ψ ∷ [].
open import Data.List.Base using ([]; _∷_) public
open import Data.Nat.Base using (ℕ; zero; suc; pred; _≡ᵇ_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; cong-app)

open import Categories.Internal.Logic regular extensive using (Cover; Locally; _▸_; _⊙_)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Internal.Term
  (FinitelyComplete.cartesian (Regular.finitely-complete regular)) using (‵_)
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Theory.Semantics.Core regular extensive using (⊨⇒entails)
import Categories.Internal.Proof.Syntax regular extensive as Syntax
open import Categories.Internal.Proof.Syntax regular extensive public
  hiding (cases; Lemma; lemma)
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

-- One element per variable: (x₁ : Δ ⇒ X₁) → … → K ρ
levelᵉ : Ctx → Level → Level
levelᵉ ∙       a = a
levelᵉ (Θ ▹ X) a = levelᵉ Θ (ℓ ⊔ a)

Elements : ∀ {Δ} (Θ : Ctx) → (Env Δ Θ → Set a) → Set (levelᵉ Θ a)
Elements         ∙       K = K tt
Elements {Δ = Δ} (Θ ▹ X) K = Elements Θ (λ ρ → (x : Δ ⇒ X) → K (ρ , x))

------------------------------------------------------------------------
-- Statements: functions of terms, in any context

infix 1 _⟹_
data Sequent (Γ : Ctx) : Set (o ⊔ ℓ ⊔ e) where
  _⟹_ : Fm Γ → Fm Γ → Sequent Γ

ante succ : Sequent Γ → Fm Γ
ante (a ⟹ b) = a
succ (a ⟹ b) = b

-- Tmᶠ Γ X₁ → … → R
Named : Ctx → Ctx → Set (o ⊔ ℓ ⊔ e) → Set (o ⊔ ℓ ⊔ e)
Named Γ ∙       R = R
Named Γ (Θ ▹ X) R = Named Γ Θ (Tmᶠ Γ X → R)

Statement : Ctx → Set (o ⊔ ℓ ⊔ e)
Statement Θ = ∀ {Γ} → Named Γ Θ (Sequent Γ)

-- ∃ in a statement: the bound variable is a term of the larger context.
infix 3 ∃ˢ
∃ˢ : ∀ X → (Tmᶠ (Γ ▹ X) X → Fm (Γ ▹ X)) → Fm Γ
∃ˢ X φ = ∃ᶠ X (φ v₀)
syntax ∃ˢ X (λ x → φ) = ∃ˢ[ x ∶ X ] φ

private
  apply : ∀ Θ {R} → Named Γ Θ R → Tms Γ Θ → R
  apply ∙       r _       = r
  apply (Θ ▹ X) f (σ , t) = apply Θ f σ t

  renamed : ∀ Θ → (∀ {Y} → Θ ∋ Y → Γ ∋ Y) → Tms Γ Θ
  renamed ∙       r = tt
  renamed (Θ ▹ X) r = renamed Θ (λ i → r (there i)) , ‵ r here

  subˢ : ∀ {Θ} → Tms Γ Θ → Sequent Θ → Sequent Γ
  subˢ σ (a ⟹ b) = subᶠ ⌊ σ ⌋ a ⟹ subᶠ ⌊ σ ⌋ b

-- The statement at its variables
sequent : ∀ Θ → Statement Θ → Sequent Θ
sequent Θ s = apply Θ s (renamed Θ (λ i → i))

-- Applying a statement to terms is substituting them for its variables.
Natural : ∀ Θ → Statement Θ → Set (o ⊔ ℓ ⊔ e)
Natural Θ s = _≡_ {A = ∀ Γ → Tms Γ Θ → Sequent Γ}
  (λ Γ σ → subˢ σ (sequent Θ s)) (λ Γ σ → apply Θ s σ)

------------------------------------------------------------------------
-- Types computed from a statement. They pass the statement along and
-- apply it, so that what is left is the formula as it was written.

-- (t₁ : Tmᶠ Γ X₁) → … → K (s t₁ …)
ForTerms : ∀ Θ {R} → Named Γ Θ R → (R → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
ForTerms         ∙       s K = K s
ForTerms {Γ = Γ} (Θ ▹ X) s K = ForTerms Θ s (λ f → (t : Tmᶠ Γ X) → K (f t))

-- K (s x₁ …), at the variables
AtVariables : ∀ Θ {R} → (∀ {Y} → Θ ∋ Y → Γ ∋ Y) → Named Γ Θ R →
              (R → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
AtVariables ∙       r s K = K s
AtVariables (Θ ▹ X) r s K = AtVariables Θ (λ i → r (there i)) s (λ f → K (f (‵ r here)))

Step : Hyps Γ → Sequent Γ → Set (o ⊔ ℓ ⊔ e)
Step H (a ⟹ b) = H ⊢ a → Action H (b ∷ H) (λ G → G)

Suppose : Sequent Γ → Set (o ⊔ ℓ ⊔ e)
Suppose {Γ} (a ⟹ b) = Hyp 0 → Proof Γ (a ∷ []) b

private
  for-terms : ∀ Θ {R} (s : Named Γ Θ R) K → (∀ σ → K (apply Θ s σ)) → ForTerms Θ s K
  for-terms ∙       s K f = f tt
  for-terms (Θ ▹ X) s K f = for-terms Θ s _ (λ σ t → f (σ , t))

  at-variables⁻ : ∀ Θ {R} (r : ∀ {Y} → Θ ∋ Y → Γ ∋ Y) (s : Named Γ Θ R) K →
                  AtVariables Θ r s K → K (apply Θ s (renamed Θ r))
  at-variables⁻ ∙       r s K p = p
  at-variables⁻ (Θ ▹ X) r s K p = at-variables⁻ Θ (λ i → r (there i)) s _ p

  elements : ∀ {Δ} Θ {K : Env Δ Θ → Set a} → Elements Θ K → (ρ : Env Δ Θ) → K ρ
  elements ∙       f _       = f
  elements (Θ ▹ X) f (ρ , x) = elements Θ f ρ x

  -- the inverse of elements
  tabulate : ∀ {Δ} Θ {K : Env Δ Θ → Set a} → ((ρ : Env Δ Θ) → K ρ) → Elements Θ K
  tabulate ∙       f = f tt
  tabulate (Θ ▹ X) f = tabulate Θ (λ ρ x → f (ρ , x))

------------------------------------------------------------------------
-- Lemmas

record Lemma : Set (o ⊔ ℓ ⊔ e) where
  constructor mk
  field
    ctx       : Ctx
    statement : Statement ctx
    natural   : Natural ctx statement
    valid     : Valid (ante (sequent ctx statement)) (succ (sequent ctx statement))

get : {H : Hyps Γ} (L : Lemma) → ForTerms (Lemma.ctx L) (Lemma.statement L) (Step H)
get {Γ = Γ} {H} (mk Θ s n v) = for-terms Θ s (Step H) λ σ →
  subst (Step H) (cong-app (cong-app n Γ) σ) (step (sequent Θ s) v σ)
  where
  step : ∀ q → Valid (ante q) (succ q) → (σ : Tms Γ Θ) → Step H (subˢ σ q)
  step (a ⟹ b) v σ p = action (use (Syntax.lemma Θ a b v) σ p)

-- A lemma proved at elements.
fact : ∀ Θ (s : Statement Θ) → Natural Θ s →
       (∀ {Δ} → Elements {Δ = Δ} Θ (λ ρ → ρ ⊨ ante (sequent Θ s) → ρ ⊨ succ (sequent Θ s))) →
       Lemma
fact Θ s n h = mk Θ s n
  (⊨⇒entails (ante (sequent Θ s)) (succ (sequent Θ s)) (elements Θ h))

-- A theorem: its conclusion, supposing its antecedent. A data type, so
-- that the statement is inferred wherever the theorem is used.
data Theorem (Θ : Ctx) (s : Statement Θ) : Set (o ⊔ ℓ ⊔ e) where
  suppose : AtVariables Θ (λ i → i) s Suppose → Theorem Θ s

derivation : ∀ {Θ} {s : Statement Θ} → Theorem Θ s →
             Proof Θ (ante (sequent Θ s) ∷ []) (succ (sequent Θ s))
derivation {Θ} {s} (suppose p) = go (sequent Θ s) (at-variables⁻ Θ (λ i → i) s Suppose p)
  where
  go : ∀ q → Suppose q → Proof Θ (ante q ∷ []) (succ q)
  go (a ⟹ b) f = f (hyp 0)

theorem : ∀ {Θ} {s : Statement Θ} → Theorem Θ s → Natural Θ s → Lemma
theorem {Θ} {s} t n = mk Θ s n (⊨⇒entails (ante (sequent Θ s)) (succ (sequent Θ s))
  (λ ρ h → soundness (derivation t) ρ (h , tt)))

-- A theorem read at elements, one per variable: what a module exports.
at-elements : ∀ {Θ} {s : Statement Θ} → Theorem Θ s → ∀ {Δ} → Elements {Δ = Δ} Θ (λ ρ →
              ρ ⊨ ante (sequent Θ s) → ρ ⊨ succ (sequent Θ s))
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
