{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Formulas as syntax: the coherent and Heyting fragments of the
-- internal language (Johnstone, Elephant D1.1–D1.2; Mac Lane–Moerdijk
-- VI.5–7).
--
-- A context is a list of objects, and a formula φ : Fm Γ is built from
-- atoms t ∈ᶠ R (R a subobject), equations s ≐ t, ⊤ᶠ ⊥ᶠ ∧ᶠ ∨ᶠ and ∃ᶠ, over
-- terms whose leaves are typed de Bruijn variables. Given Heyting
-- subobjects H, a formula φ : Fmᴴ H Γ may also use ⇒ᶠ, ¬ᶠ and ∀ᶠ; the
-- fragment is an index of Formula, and carries H, so neither reading
-- below takes H as an argument. A formula has two readings:
--
--   ⟦ φ ⟧ᶠ : Sub ⟦ Γ ⟧ᶜ          a subobject, built from ^* ∧ₛ ∨ₛ ∃ₛ ⇨ₛ ∀ₛ
--   ρ ⊨ φ                       an Agda type, for an environment ρ of
--                               generalised elements at a stage Δ: ×
--                               for ∧, a binary cover for ∨, Locally Σ
--                               for ∃, and for ⇒ and ∀ functions over
--                               later stages (Kripke–Joyal, unfolded)
--
-- and one theorem relates them, for every formula:
--
--   sound φ ρ : ⟦ ρ ⟧ᵉ ⊩ ⟦ φ ⟧ᶠ ⇔ ρ ⊨ φ
--
-- ⊨ computes on concrete formulas and environments: an atom at ρ is the
-- forcing statement with the variables replaced by the elements of ρ,
-- e.g. ⌜ q ⌝ + ε n < x ∘ ⟨ g , n ⟩, with no equations. So a predicate
-- is written once, as a formula, and its forcing lemma (the φ-⇔ lemmas)
-- is an instance of sound. Stability and descent along covers hold for
-- every formula (⊨-stable, ⊨-local); ⊨-⇒-now and ⊨-∀-now use ⇒ and ∀
-- at the current stage, and ⊨-resp moves along equal environments (≈ᵉ).
--
-- The context ∙ ▹ X is X itself, and Γ ▹ Y ▹ X is ⟦ Γ ▹ Y ⟧ᶜ × X, so the
-- context ∙ ▹ A ▹ B is A × B and the environment ((tt , a) , b) is the
-- pair ⟨ a , b ⟩, definitionally.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Formula
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_) renaming (zero to 0ℓ)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian using (Term; ‵_; ‵!; _⊚_; ‵⟨_,_⟩; ⟦_⟧⟨_⟩; ⟦⟧⟨⟩-∘; ⟦⟧⟨⟩-cong)

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (!; !-unique₂) renaming (⊤ to ⊤ᶜ)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

------------------------------------------------------------------------
-- Contexts, variables, and their objects

infixl 5 _▹_
infix  4 _∋_

data Ctx : Set o where
  ∙   : Ctx
  _▹_ : Ctx → Obj → Ctx

data _∋_ : Ctx → Obj → Set o where
  here  : ∀ {Γ X} → Γ ▹ X ∋ X
  there : ∀ {Γ X Y} → Γ ∋ X → Γ ▹ Y ∋ X

private
  variable
    Γ : Ctx
    Δ Δ′ X Y : Obj

-- Terms in context Γ.
Tmᶠ : Ctx → Obj → Set (o ⊔ ℓ)
Tmᶠ Γ = Term (Γ ∋_)

-- The innermost variables.
v₀ : Tmᶠ (Γ ▹ X) X
v₀ = ‵ here

v₁ : Tmᶠ (Γ ▹ X ▹ Y) X
v₁ = ‵ there here

v₂ : ∀ {Z} → Tmᶠ (Γ ▹ X ▹ Y ▹ Z) X
v₂ = ‵ there (there here)

------------------------------------------------------------------------
-- Variables by level, for named binders
--
-- A variable counted from the outside of the context (a de Bruijn
-- level) keeps its number as binders are added inside it, so the
-- variable bound at level n is one term at every larger context Δ,
-- with Δ found by unification from where it is used: var n {Δ} is the
-- variable at index len Δ ∸ suc n. On a concrete context this computes
-- to the usual ‵ there (… here), of the bound type. (Out of range, the
-- type is ⊤ and the term a constant; no well-scoped use reaches that.)

len : Ctx → ℕ
len ∙       = zero
len (Γ ▹ X) = suc (len Γ)

-- Weakening a term: shift every variable past a new innermost one.
wkᵗ : Tmᶠ Γ X → Tmᶠ (Γ ▹ Y) X
wkᵗ (‵ x)        = ‵ there x
wkᵗ (‵! c)       = ‵! c
wkᵗ (f ⊚ t)      = f ⊚ wkᵗ t
wkᵗ ‵⟨ s , t ⟩   = ‵⟨ wkᵗ s , wkᵗ t ⟩

private
  -- The type at, and the variable at, an index from the inside.
  tyAt : Ctx → ℕ → Obj
  tyAt ∙       _       = ⊤ᶜ
  tyAt (Γ ▹ X) zero    = X
  tyAt (Γ ▹ X) (suc i) = tyAt Γ i

  vAt : ∀ Γ i → Tmᶠ Γ (tyAt Γ i)
  vAt ∙       _       = ‵! id
  vAt (Γ ▹ X) zero    = ‵ here
  vAt (Γ ▹ X) (suc i) = wkᵗ (vAt Γ i)

-- The variable at level n, in whatever context it is used.
Var : ℕ → Set (o ⊔ ℓ)
Var n = ∀ {Δ} → Tmᶠ Δ (tyAt Δ (len Δ ∸ suc n))

var : ∀ n → Var n
var n {Δ} = vAt Δ (len Δ ∸ suc n)

⟦_⟧ᶜ : Ctx → Obj
⟦ ∙ ⟧ᶜ         = ⊤ᶜ
⟦ ∙ ▹ X ⟧ᶜ     = X
⟦ Γ ▹ Y ▹ X ⟧ᶜ = ⟦ Γ ▹ Y ⟧ᶜ ×ᶜ X

-- ⟦ Γ ▹ X ⟧ᶜ is a product of ⟦ Γ ⟧ᶜ and X. ⟦_⟧ᶜ is not injective, so
-- the context is an explicit argument.
wk : ∀ Γ → ⟦ Γ ▹ X ⟧ᶜ ⇒ ⟦ Γ ⟧ᶜ
wk ∙       = !
wk (Γ ▹ Y) = π₁

top : ∀ Γ → ⟦ Γ ▹ X ⟧ᶜ ⇒ X
top ∙       = id
top (Γ ▹ Y) = π₂

pair : ∀ Γ → Δ ⇒ ⟦ Γ ⟧ᶜ → Δ ⇒ X → Δ ⇒ ⟦ Γ ▹ X ⟧ᶜ
pair ∙       a b = b
pair (Γ ▹ Y) a b = ⟨ a , b ⟩

private
  wk-pair : ∀ Γ {a : Δ ⇒ ⟦ Γ ⟧ᶜ} {b : Δ ⇒ X} → wk Γ ∘ pair Γ a b ≈ a
  wk-pair ∙       = !-unique₂
  wk-pair (Γ ▹ Y) = project₁

  top-pair : ∀ Γ {a : Δ ⇒ ⟦ Γ ⟧ᶜ} {b : Δ ⇒ X} → top Γ ∘ pair Γ a b ≈ b
  top-pair ∙       = identityˡ
  top-pair (Γ ▹ Y) = project₂

  pair-η : ∀ Γ {c : Δ ⇒ ⟦ Γ ▹ X ⟧ᶜ} → pair Γ (wk Γ ∘ c) (top Γ ∘ c) ≈ c
  pair-η ∙       = identityˡ
  pair-η (Γ ▹ Y) = g-η

  pair-cong : ∀ Γ {a a′ : Δ ⇒ ⟦ Γ ⟧ᶜ} {b b′ : Δ ⇒ X} → a ≈ a′ → b ≈ b′ → pair Γ a b ≈ pair Γ a′ b′
  pair-cong ∙       p q = q
  pair-cong (Γ ▹ Y) p q = ⟨⟩-cong₂ p q

  pair∘ : ∀ Γ {a : Δ ⇒ ⟦ Γ ⟧ᶜ} {b : Δ ⇒ X} (k : Δ′ ⇒ Δ) → pair Γ a b ∘ k ≈ pair Γ (a ∘ k) (b ∘ k)
  pair∘ ∙       k = Equiv.refl
  pair∘ (Γ ▹ Y) k = ⟨⟩∘

------------------------------------------------------------------------
-- Environments: a generalised element at stage Δ for each variable.

Env : Obj → Ctx → Set ℓ
Env Δ ∙       = 𝟙
Env Δ (Γ ▹ X) = Env Δ Γ × (Δ ⇒ X)

lookup : Env Δ Γ → ∀ {X} → Γ ∋ X → Δ ⇒ X
lookup (ρ , b) here      = b
lookup (ρ , b) (there i) = lookup ρ i

infixl 9 _∘ᵉ_
_∘ᵉ_ : Env Δ Γ → Δ′ ⇒ Δ → Env Δ′ Γ
_∘ᵉ_ {Γ = ∙}     _       k = tt
_∘ᵉ_ {Γ = Γ ▹ X} (ρ , b) k = ρ ∘ᵉ k , b ∘ k

-- The environment as one morphism into the context.
⟦_⟧ᵉ : Env Δ Γ → Δ ⇒ ⟦ Γ ⟧ᶜ
⟦_⟧ᵉ {Γ = ∙}     _       = !
⟦_⟧ᵉ {Γ = Γ ▹ X} (ρ , b) = pair Γ ⟦ ρ ⟧ᵉ b

-- The generic environment: the variables as projections.
idᵉ : Env ⟦ Γ ⟧ᶜ Γ
idᵉ {∙}     = tt
idᵉ {Γ ▹ X} = idᵉ {Γ} ∘ᵉ wk Γ , top Γ

-- A term as a morphism out of its context, and at an environment.
⟦_⟧ᵗ : Tmᶠ Γ X → ⟦ Γ ⟧ᶜ ⇒ X
⟦ t ⟧ᵗ = ⟦ t ⟧⟨ lookup idᵉ ⟩

infix 10 _⟨_⟩ᵗ
_⟨_⟩ᵗ : Tmᶠ Γ X → Env Δ Γ → Δ ⇒ X
t ⟨ ρ ⟩ᵗ = ⟦ t ⟧⟨ lookup ρ ⟩

private
  lookup-∘ : (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) (i : Γ ∋ X) → lookup (ρ ∘ᵉ k) i ≈ lookup ρ i ∘ k
  lookup-∘ (ρ , b) k here      = Equiv.refl
  lookup-∘ (ρ , b) k (there i) = lookup-∘ ρ k i

-- Restricting an environment is composing its morphism.
env-∘ : (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) → ⟦ ρ ⟧ᵉ ∘ k ≈ ⟦ ρ ∘ᵉ k ⟧ᵉ
env-∘ {Γ = ∙}     _       k = !-unique₂
env-∘ {Γ = Γ ▹ X} (ρ , b) k = pair∘ Γ k ○ pair-cong Γ (env-∘ ρ k) Equiv.refl

-- An element over ρ ∘ᵉ k in the extended context is a pair.
private
  pair-split : ∀ Γ (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) (b : Δ′ ⇒ ⟦ Γ ▹ X ⟧ᶜ) → wk Γ ∘ b ≈ ⟦ ρ ⟧ᵉ ∘ k →
               b ≈ pair Γ ⟦ ρ ∘ᵉ k ⟧ᵉ (top Γ ∘ b)
  pair-split Γ ρ k b eq = ⟺ (pair-η Γ) ○ pair-cong Γ (eq ○ env-∘ ρ k) Equiv.refl

  lookup-id : (i : Γ ∋ X) (ρ : Env Δ Γ) → lookup idᵉ i ∘ ⟦ ρ ⟧ᵉ ≈ lookup ρ i
  lookup-id {Γ ▹ X} here      (ρ , b) = top-pair Γ
  lookup-id {Γ ▹ Y} (there i) (ρ , b) = begin
    lookup (idᵉ ∘ᵉ wk Γ) i ∘ pair Γ ⟦ ρ ⟧ᵉ b   ≈⟨ lookup-∘ idᵉ (wk Γ) i ⟩∘⟨refl ⟩
    (lookup idᵉ i ∘ wk Γ) ∘ pair Γ ⟦ ρ ⟧ᵉ b    ≈⟨ assoc ○ (refl⟩∘⟨ wk-pair Γ) ⟩
    lookup idᵉ i ∘ ⟦ ρ ⟧ᵉ                  ≈⟨ lookup-id i ρ ⟩
    lookup ρ i                             ∎

-- Substitution: the term at the generic environment, composed with ρ,
-- is the term at ρ.
⟦⟧ᵗ-env : (t : Tmᶠ Γ X) (ρ : Env Δ Γ) → ⟦ t ⟧ᵗ ∘ ⟦ ρ ⟧ᵉ ≈ t ⟨ ρ ⟩ᵗ
⟦⟧ᵗ-env t ρ = ⟦⟧⟨⟩-∘ t ⟦ ρ ⟧ᵉ ○ ⟦⟧⟨⟩-cong t (λ i → lookup-id i ρ)

-- Restricting the environment restricts the term.
⟨⟩ᵗ-∘ : (t : Tmᶠ Γ X) (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) → t ⟨ ρ ⟩ᵗ ∘ k ≈ t ⟨ ρ ∘ᵉ k ⟩ᵗ
⟨⟩ᵗ-∘ t ρ k = ⟦⟧⟨⟩-∘ t k ○ ⟦⟧⟨⟩-cong t (λ i → Equiv.sym (lookup-∘ ρ k i))

------------------------------------------------------------------------
-- Formulas

infix  5 _∈ᶠ_ _≐_
infixr 4.5 _∧ᶠ_
infixr 4 _∨ᶠ_

infixr 3.8 _⇒ᶠ_

-- The fragment a formula lives in: coherent formulas make sense in any
-- regular extensive category; ∀ and ⇒ need the Heyting structure H,
-- which the index carries, so a formula knows how to interpret itself.
data Fragment : Set (o ⊔ ℓ ⊔ e) where
  coherent : Fragment
  heyting  : HeytingSubobjects → Fragment

private
  variable
    fr : Fragment

data Formula : Fragment → Ctx → Set (o ⊔ ℓ ⊔ e) where
  _∈ᶠ_      : Tmᶠ Γ X → Sub X → Formula fr Γ
  _≐_       : Tmᶠ Γ X → Tmᶠ Γ X → Formula fr Γ
  ⊤ᶠ ⊥ᶠ     : Formula fr Γ
  _∧ᶠ_ _∨ᶠ_ : Formula fr Γ → Formula fr Γ → Formula fr Γ
  ∃ᶠ        : (X : Obj) → Formula fr (Γ ▹ X) → Formula fr Γ
  _⇒ᶠ_      : ∀ {H} → Formula (heyting H) Γ → Formula (heyting H) Γ → Formula (heyting H) Γ
  ∀ᶠ        : ∀ {H} (X : Obj) → Formula (heyting H) (Γ ▹ X) → Formula (heyting H) Γ

-- Coherent formulas, and Heyting formulas over H.
Fm : Ctx → Set (o ⊔ ℓ ⊔ e)
Fm = Formula coherent

Fmᴴ : HeytingSubobjects → Ctx → Set (o ⊔ ℓ ⊔ e)
Fmᴴ H = Formula (heyting H)

infix 3.8 ¬ᶠ_
¬ᶠ_ : ∀ {H} → Fmᴴ H Γ → Fmᴴ H Γ
¬ᶠ φ = φ ⇒ᶠ ⊥ᶠ

infix 3.7 _⇔ᶠ_
_⇔ᶠ_ : ∀ {H} → Fmᴴ H Γ → Fmᴴ H Γ → Fmᴴ H Γ
φ ⇔ᶠ ψ = (φ ⇒ᶠ ψ) ∧ᶠ (ψ ⇒ᶠ φ)

-- Named binders: the body is an Agda function of the bound variable,
-- so formulas are written with names, Λᶠ[ c ∶ PP ] ∀ᶠ[ q ∶ ℚ ] q ∈L c,
-- and elaborate to the de Bruijn syntax above (definitionally: v₀, v₁ …).
-- Λᶠ names the innermost variable of the context itself.
∃ⁿ : (X : Obj) → (Var (len Γ) → Formula fr (Γ ▹ X)) → Formula fr Γ
∃ⁿ {Γ = Γ} X φ = ∃ᶠ X (φ (var (len Γ)))

∀ⁿ : ∀ {H} (X : Obj) → (Var (len Γ) → Fmᴴ H (Γ ▹ X)) → Fmᴴ H Γ
∀ⁿ {Γ = Γ} X φ = ∀ᶠ X (φ (var (len Γ)))

Λⁿ : (X : Obj) → (Var (len Γ) → Formula fr (Γ ▹ X)) → Formula fr (Γ ▹ X)
Λⁿ {Γ = Γ} X φ = φ (var (len Γ))

infix 3 ∃ⁿ ∀ⁿ Λⁿ
syntax ∃ⁿ X (λ x → φ) = ∃ᶠ[ x ∶ X ] φ
syntax ∀ⁿ X (λ x → φ) = ∀ᶠ[ x ∶ X ] φ
syntax Λⁿ X (λ x → φ) = Λᶠ[ x ∶ X ] φ

private
  module HP = HeytingSubobjects-Properties

-- The subobject a formula denotes.
⟦_⟧ᶠ : Formula fr Γ → Sub ⟦ Γ ⟧ᶜ
⟦ t ∈ᶠ R ⟧ᶠ   = ⟦ t ⟧ᵗ ^* R
⟦ s ≐ t ⟧ᶠ    = ⟨ ⟦ s ⟧ᵗ , ⟦ t ⟧ᵗ ⟩ ^* Eqₛ _
⟦ ⊤ᶠ ⟧ᶠ       = ⊤ₛ
⟦ ⊥ᶠ ⟧ᶠ       = ⊥ₛ
⟦ φ ∧ᶠ ψ ⟧ᶠ   = ⟦ φ ⟧ᶠ ∧ₛ ⟦ ψ ⟧ᶠ
⟦ φ ∨ᶠ ψ ⟧ᶠ   = ⟦ φ ⟧ᶠ ∨ₛ ⟦ ψ ⟧ᶠ
⟦_⟧ᶠ {Γ = Γ} (∃ᶠ X φ) = ∃ₛ (wk Γ) ⟦ φ ⟧ᶠ
⟦ _⇒ᶠ_ {H = H} φ ψ ⟧ᶠ = HP._⇨ₛ_ H ⟦ φ ⟧ᶠ ⟦ ψ ⟧ᶠ
⟦_⟧ᶠ {Γ = Γ} (∀ᶠ {H = H} X φ) = HeytingSubobjects.∀ₛ H (wk Γ) ⟦ φ ⟧ᶠ

-- The universe level of the Kripke reading, so that atoms need no Lift.
lvl : Formula fr Γ → Level
lvl (_ ∈ᶠ _) = ℓ ⊔ e
lvl (_ ≐ _)  = e
lvl ⊤ᶠ       = 0ℓ
lvl ⊥ᶠ       = o ⊔ ℓ ⊔ e
lvl (φ ∧ᶠ ψ) = lvl φ ⊔ lvl ψ
lvl (φ ∨ᶠ ψ) = o ⊔ ℓ ⊔ e ⊔ lvl φ ⊔ lvl ψ
lvl (∃ᶠ X φ) = o ⊔ ℓ ⊔ e ⊔ lvl φ
lvl (φ ⇒ᶠ ψ) = o ⊔ ℓ ⊔ lvl φ ⊔ lvl ψ
lvl (∀ᶠ X φ) = o ⊔ ℓ ⊔ lvl φ

-- The Kripke–Joyal reading at an environment.
infix 3.5 _⊨_
_⊨_ : Env Δ Γ → (φ : Formula fr Γ) → Set (lvl φ)
ρ ⊨ t ∈ᶠ R           = t ⟨ ρ ⟩ᵗ ⊩ R
ρ ⊨ s ≐ t            = s ⟨ ρ ⟩ᵗ ≈ t ⟨ ρ ⟩ᵗ
ρ ⊨ ⊤ᶠ               = 𝟙
_⊨_ {Δ = Δ} ρ ⊥ᶠ         = IsInitial Δ
ρ ⊨ φ ∧ᶠ ψ           = (ρ ⊨ φ) × (ρ ⊨ ψ)
_⊨_ {Δ = Δ} ρ (φ ∨ᶠ ψ)   = Σ[ c ∈ BinaryCover Δ ] ((ρ ∘ᵉ e₁ c ⊨ φ) × (ρ ∘ᵉ e₂ c ⊨ ψ))
ρ ⊨ ∃ᶠ X φ           = Locally (λ {Δ′} k → Σ[ b ∈ Δ′ ⇒ X ] ((ρ ∘ᵉ k , b) ⊨ φ))
_⊨_ {Δ = Δ} ρ (φ ⇒ᶠ ψ)   = ∀ {Δ′} (k : Δ′ ⇒ Δ) → ρ ∘ᵉ k ⊨ φ → ρ ∘ᵉ k ⊨ ψ
_⊨_ {Δ = Δ} ρ (∀ᶠ X φ)   = ∀ {Δ′} (k : Δ′ ⇒ Δ) (b : Δ′ ⇒ X) → (ρ ∘ᵉ k , b) ⊨ φ

------------------------------------------------------------------------
-- Soundness: forcing the denotation is the Kripke reading.

sound : (φ : Formula fr Γ) (ρ : Env Δ Γ) → ⟦ ρ ⟧ᵉ ⊩ ⟦ φ ⟧ᶠ ⇔ ρ ⊨ φ
sound (t ∈ᶠ R) ρ = mk⇔
  (λ p → ⊩-resp-≈ (⟦⟧ᵗ-env t ρ) (to (⊩-^* ⟦ t ⟧ᵗ {R}) p))
  (λ p → from (⊩-^* ⟦ t ⟧ᵗ {R}) (⊩-resp-≈ (⟺ (⟦⟧ᵗ-env t ρ)) p))
sound (s ≐ t) ρ = mk⇔
  (λ p → to ⊩-Eq (⊩-resp-≈ eq (to (⊩-^* ⟨ ⟦ s ⟧ᵗ , ⟦ t ⟧ᵗ ⟩ {Eqₛ _}) p)))
  (λ p → from (⊩-^* ⟨ ⟦ s ⟧ᵗ , ⟦ t ⟧ᵗ ⟩ {Eqₛ _}) (⊩-resp-≈ (⟺ eq) (from ⊩-Eq p)))
  where
  eq : ⟨ ⟦ s ⟧ᵗ , ⟦ t ⟧ᵗ ⟩ ∘ ⟦ ρ ⟧ᵉ ≈ ⟨ s ⟨ ρ ⟩ᵗ , t ⟨ ρ ⟩ᵗ ⟩
  eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (⟦⟧ᵗ-env s ρ) (⟦⟧ᵗ-env t ρ)
sound ⊤ᶠ ρ = mk⇔ (λ _ → tt) (λ _ → ⊩-⊤)
sound ⊥ᶠ ρ = ⊩-⊥
sound (φ ∧ᶠ ψ) ρ = mk⇔
  (λ p → let (a , b) = to (⊩-∧ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}) p in to (sound φ ρ) a , to (sound ψ ρ) b)
  (λ (a , b) → from (⊩-∧ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}) (from (sound φ ρ) a , from (sound ψ ρ) b))
sound (φ ∨ᶠ ψ) ρ = mk⇔
  (λ p → let (c , l , r) = to (⊩-∨ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}) p
         in c , to (sound φ (ρ ∘ᵉ e₁ c)) (⊩-resp-≈ (env-∘ ρ (e₁ c)) l)
              , to (sound ψ (ρ ∘ᵉ e₂ c)) (⊩-resp-≈ (env-∘ ρ (e₂ c)) r))
  (λ (c , l , r) → from (⊩-∨ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ})
         (c , ⊩-resp-≈ (⟺ (env-∘ ρ (e₁ c))) (from (sound φ (ρ ∘ᵉ e₁ c)) l)
            , ⊩-resp-≈ (⟺ (env-∘ ρ (e₂ c))) (from (sound ψ (ρ ∘ᵉ e₂ c)) r)))
sound {Γ = Γ} {Δ = Δ} (∃ᶠ X φ) ρ = mk⇔
  (λ p → mapᴸ fwd (⊩-∃-elim (wk Γ) {⟦ φ ⟧ᶠ} p))
  (λ p → ⊩-∃-introᴸ (wk Γ) {⟦ φ ⟧ᶠ} (mapᴸ bwd p))
  where
  fwd : ∀ {Δ′} (k : Δ′ ⇒ Δ) → Σ[ b ∈ Δ′ ⇒ ⟦ Γ ▹ X ⟧ᶜ ] (wk Γ ∘ b ≈ ⟦ ρ ⟧ᵉ ∘ k × b ⊩ ⟦ φ ⟧ᶠ) →
        Σ[ b ∈ Δ′ ⇒ X ] ((ρ ∘ᵉ k , b) ⊨ φ)
  fwd k (b , eq , bφ) = top Γ ∘ b , to (sound φ (ρ ∘ᵉ k , top Γ ∘ b)) (⊩-resp-≈ (pair-split Γ ρ k b eq) bφ)
  bwd : ∀ {Δ′} (k : Δ′ ⇒ Δ) → Σ[ b ∈ Δ′ ⇒ X ] ((ρ ∘ᵉ k , b) ⊨ φ) →
        Σ[ b ∈ Δ′ ⇒ ⟦ Γ ▹ X ⟧ᶜ ] (wk Γ ∘ b ≈ ⟦ ρ ⟧ᵉ ∘ k × b ⊩ ⟦ φ ⟧ᶠ)
  bwd k (b , p) = pair Γ ⟦ ρ ∘ᵉ k ⟧ᵉ b , (wk-pair Γ ○ ⟺ (env-∘ ρ k)) , from (sound φ (ρ ∘ᵉ k , b)) p
sound (_⇒ᶠ_ {H = H} φ ψ) ρ = mk⇔
  (λ p {_} k x → to (sound ψ (ρ ∘ᵉ k)) (⊩-resp-≈ (env-∘ ρ k)
     (to (HP.⊩-⇨ H {a = ⟦ ρ ⟧ᵉ} {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}) p k
       (⊩-resp-≈ (⟺ (env-∘ ρ k)) (from (sound φ (ρ ∘ᵉ k)) x)))))
  (λ h → from (HP.⊩-⇨ H {a = ⟦ ρ ⟧ᵉ} {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}) λ {_} k x →
     ⊩-resp-≈ (⟺ (env-∘ ρ k)) (from (sound ψ (ρ ∘ᵉ k))
       (h k (to (sound φ (ρ ∘ᵉ k)) (⊩-resp-≈ (env-∘ ρ k) x)))))
sound {Γ = Γ} {Δ = Δ} (∀ᶠ {H = H} X φ) ρ = mk⇔
  (λ p {_} k b → to (sound φ (ρ ∘ᵉ k , b))
     (to (HP.⊩-∀ H {a = ⟦ ρ ⟧ᵉ} (wk Γ) {⟦ φ ⟧ᶠ}) p k (pair Γ ⟦ ρ ∘ᵉ k ⟧ᵉ b) (wk-pair Γ ○ ⟺ (env-∘ ρ k))))
  (λ h → from (HP.⊩-∀ H {a = ⟦ ρ ⟧ᵉ} (wk Γ) {⟦ φ ⟧ᶠ}) λ {_} k b eq →
     ⊩-resp-≈ (⟺ (pair-split Γ ρ k b eq)) (from (sound φ (ρ ∘ᵉ k , top Γ ∘ b)) (h k (top Γ ∘ b))))

------------------------------------------------------------------------
-- Consequences for every formula

-- The Kripke reading is stable under restriction and local.
⊨-stable : (φ : Formula fr Γ) {ρ : Env Δ Γ} (k : Δ′ ⇒ Δ) → ρ ⊨ φ → ρ ∘ᵉ k ⊨ φ
⊨-stable φ {ρ} k p =
  to (sound φ (ρ ∘ᵉ k)) (⊩-resp-≈ (env-∘ ρ k) (⊩-stable {φ = ⟦ φ ⟧ᶠ} k (from (sound φ ρ) p)))

⊨-local : (φ : Formula fr Γ) {ρ : Env Δ Γ} (c : Cover Δ) → ρ ∘ᵉ cover c ⊨ φ → ρ ⊨ φ
⊨-local φ {ρ} c p =
  to (sound φ ρ) (⊩-local {φ = ⟦ φ ⟧ᶠ} c (⊩-resp-≈ (⟺ (env-∘ ρ (cover c))) (from (sound φ (ρ ∘ᵉ cover c)) p)))

-- ... and glues over the two pieces of a binary cover.
⊨-glue : (φ : Formula fr Γ) {ρ : Env Δ Γ} (c : BinaryCover Δ) →
         ρ ∘ᵉ e₁ c ⊨ φ → ρ ∘ᵉ e₂ c ⊨ φ → ρ ⊨ φ
⊨-glue φ {ρ} c p q = to (sound φ ρ) (⊩-glue {φ = ⟦ φ ⟧ᶠ} c
  (⊩-resp-≈ (⟺ (env-∘ ρ (e₁ c))) (from (sound φ (ρ ∘ᵉ e₁ c)) p))
  (⊩-resp-≈ (⟺ (env-∘ ρ (e₂ c))) (from (sound φ (ρ ∘ᵉ e₂ c)) q)))

⊨-descends : (φ : Formula fr Γ) {ρ : Env Δ Γ} → Descends (λ k → ρ ∘ᵉ k ⊨ φ) (ρ ⊨ φ)
⊨-descends φ = ⊨-local φ

-- Introducing ∃ with a witness at the stage itself. φ is explicit: ⊨
-- computes on φ, so it cannot be inferred from ρ ⊨ ∃ᶠ X φ.
⊨-∃-intro : (φ : Formula fr (Γ ▹ X)) {ρ : Env Δ Γ} (b : Δ ⇒ X) → (ρ , b) ⊨ φ → ρ ⊨ ∃ᶠ X φ
⊨-∃-intro {Γ = Γ} φ {ρ} b p = to (sound (∃ᶠ _ φ) ρ)
  (⊩-resp-≈ (wk-pair Γ) (⊩-∃-intro (wk Γ) {⟦ φ ⟧ᶠ} (from (sound φ (ρ , b)) p)))

-- Eliminating ∃ : the witness is a Locally value, so it can be used
-- directly in do-blocks (open Locally-do). The inverse of ⊨-∃-intro; φ is
-- explicit for the same reason.
⊨-∃-elim : (φ : Formula fr (Γ ▹ X)) (ρ : Env Δ Γ) → ⟦ ρ ⟧ᵉ ⊩ ⟦ ∃ᶠ X φ ⟧ᶠ →
           Locally (λ {Δ′} k → Σ[ b ∈ Δ′ ⇒ X ] ((ρ ∘ᵉ k , b) ⊨ φ))
⊨-∃-elim φ ρ = to (sound (∃ᶠ _ φ) ρ)

-- Every formula holds at an initial stage.
⊨-initial : (φ : Formula fr Γ) {ρ : Env Δ Γ} → IsInitial Δ → ρ ⊨ φ
⊨-initial φ {ρ} i = to (sound φ ρ) (⊩-initial {φ = ⟦ φ ⟧ᶠ} i)

-- Introducing ∨ with one disjunct at the stage itself.
⊨-∨₁ : (φ ψ : Formula fr Γ) {ρ : Env Δ Γ} → ρ ⊨ φ → ρ ⊨ φ ∨ᶠ ψ
⊨-∨₁ φ ψ {ρ} p = to (sound (φ ∨ᶠ ψ) ρ) (⊩-∨₁ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ} (from (sound φ ρ) p))

⊨-∨₂ : (φ ψ : Formula fr Γ) {ρ : Env Δ Γ} → ρ ⊨ ψ → ρ ⊨ φ ∨ᶠ ψ
⊨-∨₂ φ ψ {ρ} p = to (sound (φ ∨ᶠ ψ) ρ) (⊩-∨₂ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ} (from (sound ψ ρ) p))

------------------------------------------------------------------------
-- Equal environments, and using ⇒ and ∀ at the current stage

infix 4 _≈ᵉ_
_≈ᵉ_ : Env Δ Γ → Env Δ Γ → Set e
_≈ᵉ_ {Γ = ∙}     _       _       = 𝟙
_≈ᵉ_ {Γ = Γ ▹ X} ρ σ = proj₁ ρ ≈ᵉ proj₁ σ × proj₂ ρ ≈ proj₂ σ

≈ᵉ-sym : {ρ σ : Env Δ Γ} → ρ ≈ᵉ σ → σ ≈ᵉ ρ
≈ᵉ-sym {Γ = ∙}     _       = tt
≈ᵉ-sym {Γ = Γ ▹ X} (p , q) = ≈ᵉ-sym p , Equiv.sym q

≈ᵉ-refl : {ρ : Env Δ Γ} → ρ ≈ᵉ ρ
≈ᵉ-refl {Γ = ∙}     = tt
≈ᵉ-refl {Γ = Γ ▹ X} = ≈ᵉ-refl , Equiv.refl

≈ᵉ-trans : {ρ σ τ : Env Δ Γ} → ρ ≈ᵉ σ → σ ≈ᵉ τ → ρ ≈ᵉ τ
≈ᵉ-trans {Γ = ∙}     _       _       = tt
≈ᵉ-trans {Γ = Γ ▹ X} (p , q) (p′ , q′) = ≈ᵉ-trans p p′ , Equiv.trans q q′

-- Restriction respects equality of environments and of maps.
∘ᵉ-cong : {ρ σ : Env Δ Γ} {k k′ : Δ′ ⇒ Δ} → ρ ≈ᵉ σ → k ≈ k′ → ρ ∘ᵉ k ≈ᵉ σ ∘ᵉ k′
∘ᵉ-cong {Γ = ∙}     _       _  = tt
∘ᵉ-cong {Γ = Γ ▹ X} (p , q) eq = ∘ᵉ-cong p eq , ∘-resp-≈ q eq

-- Restricting along id, and along a composite.
∘ᵉ-identity : (ρ : Env Δ Γ) → ρ ∘ᵉ id ≈ᵉ ρ
∘ᵉ-identity {Γ = ∙}     _       = tt
∘ᵉ-identity {Γ = Γ ▹ X} (ρ , b) = ∘ᵉ-identity ρ , identityʳ

∘ᵉ-assoc : (ρ : Env Δ Γ) (k : Δ′ ⇒ Δ) {Δ″ : Obj} (j : Δ″ ⇒ Δ′) → ρ ∘ᵉ k ∘ᵉ j ≈ᵉ ρ ∘ᵉ (k ∘ j)
∘ᵉ-assoc {Γ = ∙}     _       k j = tt
∘ᵉ-assoc {Γ = Γ ▹ X} (ρ , b) k j = ∘ᵉ-assoc ρ k j , assoc

-- Equal environments have equal morphisms.
⟦⟧ᵉ-cong : {ρ σ : Env Δ Γ} → ρ ≈ᵉ σ → ⟦ ρ ⟧ᵉ ≈ ⟦ σ ⟧ᵉ
⟦⟧ᵉ-cong {Γ = ∙}     _       = !-unique₂
⟦⟧ᵉ-cong {Γ = Γ ▹ X} (p , q) = pair-cong Γ (⟦⟧ᵉ-cong p) q

-- The Kripke reading respects equality of environments.
⊨-resp : (φ : Formula fr Γ) {ρ σ : Env Δ Γ} → ρ ≈ᵉ σ → ρ ⊨ φ → σ ⊨ φ
⊨-resp φ {ρ} {σ} eq p = to (sound φ σ) (⊩-resp-≈ (⟦⟧ᵉ-cong eq) (from (sound φ ρ) p))

-- Implication and ∀ at the current stage.
⊨-⇒-now : ∀ {H} (φ ψ : Fmᴴ H Γ) {ρ : Env Δ Γ} → ρ ⊨ φ ⇒ᶠ ψ → ρ ⊨ φ → ρ ⊨ ψ
⊨-⇒-now φ ψ {ρ} h x = ⊨-resp ψ (∘ᵉ-identity ρ) (h id (⊨-resp φ (≈ᵉ-sym (∘ᵉ-identity ρ)) x))

⊨-∀-now : ∀ {H} (φ : Fmᴴ H (Γ ▹ X)) {ρ : Env Δ Γ} → ρ ⊨ ∀ᶠ X φ → (b : Δ ⇒ X) → (ρ , b) ⊨ φ
⊨-∀-now φ {ρ} h b = ⊨-resp φ (∘ᵉ-identity ρ , Equiv.refl) (h id b)

------------------------------------------------------------------------
-- Comprehension: ⟪ φ ⟫ is the object of environments satisfying φ,
-- the domain of ⟦ φ ⟧ᶠ. A map k into it is a named context with a
-- hypothesis: each variable is a term at ρ⟪ φ ⟫ ∘ᵉ k, and φ holds there
-- (⟪⟫-holds). An environment satisfying φ gives such a map (⟪⟫-intro),
-- and the terms at ρ⟪ φ ⟫ restrict along it to the terms at ρ (⟪⟫-β).

⟦idᵉ⟧ᵉ : ⟦ idᵉ {Γ} ⟧ᵉ ≈ id
⟦idᵉ⟧ᵉ {∙}     = !-unique₂
⟦idᵉ⟧ᵉ {Γ ▹ X} = begin
  pair Γ ⟦ idᵉ {Γ} ∘ᵉ wk {X = X} Γ ⟧ᵉ (top Γ)   ≈⟨ pair-cong Γ (⟺ (env-∘ (idᵉ {Γ}) (wk Γ)) ○ (⟦idᵉ⟧ᵉ {Γ} ⟩∘⟨refl) ○ identityˡ ○ ⟺ identityʳ)
                                                  (⟺ identityʳ) ⟩
  pair Γ (wk Γ ∘ id) (top Γ ∘ id)   ≈⟨ pair-η Γ ⟩
  id                                ∎

-- The generic environment restricted along m is m.
⟦idᵉ∘ᵉ⟧ᵉ : ∀ Γ (m : Δ ⇒ ⟦ Γ ⟧ᶜ) → ⟦ idᵉ {Γ} ∘ᵉ m ⟧ᵉ ≈ m
⟦idᵉ∘ᵉ⟧ᵉ Γ m = ⟺ (env-∘ (idᵉ {Γ}) m) ○ (⟦idᵉ⟧ᵉ {Γ} ⟩∘⟨refl) ○ identityˡ

⟪_⟫ : Formula fr Γ → Obj
⟪ φ ⟫ = domₛ ⟦ φ ⟧ᶠ

ρ⟪_⟫ : (φ : Formula fr Γ) → Env ⟪ φ ⟫ Γ
ρ⟪_⟫ {Γ = Γ} φ = idᵉ {Γ} ∘ᵉ ιₛ ⟦ φ ⟧ᶠ

⟪⟫-holds : (φ : Formula fr Γ) (k : Δ ⇒ ⟪ φ ⟫) → ρ⟪ φ ⟫ ∘ᵉ k ⊨ φ
⟪⟫-holds {Γ = Γ} φ k = to (sound φ (ρ⟪ φ ⟫ ∘ᵉ k))
  (⊩-resp-≈ ((⟺ (⟦idᵉ∘ᵉ⟧ᵉ Γ (ιₛ ⟦ φ ⟧ᶠ)) ⟩∘⟨refl) ○ env-∘ ρ⟪ φ ⟫ k) (⊩-stable k (⊩-ι ⟦ φ ⟧ᶠ)))

⟪⟫-intro : (φ : Formula fr Γ) (ρ : Env Δ Γ) → ρ ⊨ φ → Δ ⇒ ⟪ φ ⟫
⟪⟫-intro φ ρ p = _⊩_.witness (from (sound φ ρ) p)

⟪⟫-β : (φ : Formula fr Γ) (ρ : Env Δ Γ) (p : ρ ⊨ φ) (t : Tmᶠ Γ X) →
       t ⟨ ρ⟪ φ ⟫ ⟩ᵗ ∘ ⟪⟫-intro φ ρ p ≈ t ⟨ ρ ⟩ᵗ
⟪⟫-β {Γ = Γ} φ ρ p t = begin
  t ⟨ idᵉ {Γ} ∘ᵉ ιₛ ⟦ φ ⟧ᶠ ⟩ᵗ ∘ w     ≈⟨ ⟺ (⟨⟩ᵗ-∘ t (idᵉ {Γ}) (ιₛ ⟦ φ ⟧ᶠ)) ⟩∘⟨refl ⟩
  (⟦ t ⟧ᵗ ∘ ιₛ ⟦ φ ⟧ᶠ) ∘ w        ≈⟨ assoc ○ (refl⟩∘⟨ _⊩_.factors h) ⟩
  ⟦ t ⟧ᵗ ∘ ⟦ ρ ⟧ᵉ                 ≈⟨ ⟦⟧ᵗ-env t ρ ⟩
  t ⟨ ρ ⟩ᵗ                        ∎
  where
  h = from (sound φ ρ) p
  w = _⊩_.witness h

-- The generic environment at ⟦ ρ ⟧ᵉ is ρ.
idᵉ-∘ᵉ : (ρ : Env Δ Γ) → idᵉ {Γ} ∘ᵉ ⟦ ρ ⟧ᵉ ≈ᵉ ρ
idᵉ-∘ᵉ {Γ = ∙}     _       = tt
idᵉ-∘ᵉ {Γ = Γ ▹ X} (ρ , b) =
    ≈ᵉ-trans (∘ᵉ-assoc (idᵉ {Γ}) (wk Γ) (pair Γ ⟦ ρ ⟧ᵉ b))
      (≈ᵉ-trans (∘ᵉ-cong (≈ᵉ-refl {ρ = idᵉ {Γ}}) (wk-pair Γ)) (idᵉ-∘ᵉ ρ))
  , top-pair Γ

-- The environment ρ⟪ φ ⟫ restricts along ⟪⟫-intro to ρ.
⟪⟫-βᵉ : (φ : Formula fr Γ) (ρ : Env Δ Γ) (p : ρ ⊨ φ) → ρ⟪ φ ⟫ ∘ᵉ ⟪⟫-intro φ ρ p ≈ᵉ ρ
⟪⟫-βᵉ {Γ = Γ} φ ρ p =
  ≈ᵉ-trans (∘ᵉ-assoc (idᵉ {Γ}) (ιₛ ⟦ φ ⟧ᶠ) (⟪⟫-intro φ ρ p))
    (≈ᵉ-trans (∘ᵉ-cong (≈ᵉ-refl {ρ = idᵉ {Γ}}) (_⊩_.factors (from (sound φ ρ) p))) (idᵉ-∘ᵉ ρ))
