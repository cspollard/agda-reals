{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The implementation of the proof language with named binders. Users
-- import Categories.Internal.Proof.Named, which re-exports this module
-- without what only the translation, the lines of a do-block and prove
-- need. See there for the description.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Named.Core
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Nat.Base using (ℕ; _≡ᵇ_) renaming (suc to sucⁿ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)

open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Internal.Logic regular extensive using (Sub)

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian using (Term; ‵_; ‵!; _⊚_; ‵⟨_,_⟩)
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Proof.Syntax regular extensive using (Hyps; Proof; _⊢_; wkʰ)
import Categories.Internal.Proof.Syntax regular extensive as S
open import Categories.Internal.Proof.Substitution regular extensive using (subᶠ; wkᶠ; ⌊_⌋; _[_]₀)
import Categories.Internal.Proof.Rules regular extensive as R
open import Categories.Internal.Proof.Soundness regular extensive using (soundness)
open import Categories.Internal.Theory.Semantics.Core regular extensive
  using (⊨⇒entails; entails⇒⊨)

open Category 𝒞
open Terminal (Cartesian.terminal cartesian) using () renaming (⊤ to ⊤ᶜ)

private
  variable
    X Y : Obj
    a b c : Level

  c₂ : Level
  c₂ = o ⊔ ℓ ⊔ e

------------------------------------------------------------------------
-- Checked values: an A, given that two nested pairs are equal. Phase 1
-- of the translation (and each statement) collects one such pair.

private
  -- Pairs and unit as data, not records: at a record type conversion
  -- compares projection by projection, evaluating each side again for
  -- each; at a data type it evaluates each side once and compares the
  -- constructor's arguments.
  data _⊗_ {a b} (A : Set a) (B : Set b) : Set (a ⊔ b) where
    _&_ : A → B → A ⊗ B

  infixr 4 _&_

  data One {c} : Set c where
    one : One

  left : ∀ {a b} {A : Set a} {B : Set b} → A ⊗ B → A
  left (x & _) = x

  right : ∀ {a b} {A : Set a} {B : Set b} → A ⊗ B → B
  right (_ & y) = y

  record Chk (c : Level) {a} (A : Set a) : Set (suc c ⊔ a) where
    field
      Cs  : Set c
      lhs : Cs
      rhs : Cs
      out : lhs ≡ rhs → A

  open Chk

  pureC : {A : Set a} → A → Chk c A
  pureC x = record { Cs = One ; lhs = one ; rhs = one ; out = λ _ → x }

  mapC : {A : Set a} {B : Set b} → (A → B) → Chk c A → Chk c B
  mapC f x = record { Cs = Cs x ; lhs = lhs x ; rhs = rhs x ; out = λ p → f (out x p) }

  -- The halves of a pair's check. Functions of the two checked values,
  -- not cong proj₁ in place: cong's implicit arguments are the whole
  -- products, so proofs passed down a traversal would double at each
  -- node, and checking would be exponential in the length of a proof.
  πˡ : {A : Set a} {B : Set b} (x : Chk c A) (y : Chk c B) →
       _≡_ {A = Cs x ⊗ Cs y} (lhs x & lhs y) (rhs x & rhs y) → lhs x ≡ rhs x
  πˡ x y p = cong left p

  πʳ : {A : Set a} {B : Set b} (x : Chk c A) (y : Chk c B) →
       _≡_ {A = Cs x ⊗ Cs y} (lhs x & lhs y) (rhs x & rhs y) → lhs y ≡ rhs y
  πʳ x y p = cong right p

  zipC : ∀ {d} {A : Set a} {B : Set b} {D : Set d} → (A → B → D) → Chk c A → Chk c B → Chk c D
  zipC f x y = record
    { Cs = Cs x ⊗ Cs y ; lhs = lhs x & lhs y ; rhs = rhs x & rhs y
    ; out = λ p → f (out x (πˡ x y p)) (out y (πʳ x y p)) }

  ask : {A : Set c} (x y : A) → Chk c (x ≡ y)
  ask {A = A} x y = record { Cs = A ; lhs = x ; rhs = y ; out = λ p → p }

------------------------------------------------------------------------
-- 1. Terms and formulas

-- A variable: a level, with the type it claims to have.
record V (X : Obj) : Set where
  constructor level
  field number : ℕ

Tmⱽ : Obj → Set (o ⊔ ℓ)
Tmⱽ = Term V

infix  5 _∈ⱽ_ _≐ⱽ_
infixr 4.5 _∧ⱽ_
infixr 4 _∨ⱽ_

-- No context: the body of ∃ is a function of a term, so that a witness
-- can be put in by application.
data Fmⱽ : Set (o ⊔ ℓ ⊔ e) where
  _∈ⱽ_      : Tmⱽ X → Sub X → Fmⱽ
  _≐ⱽ_      : Tmⱽ X → Tmⱽ X → Fmⱽ
  ⊤ⱽ ⊥ⱽ     : Fmⱽ
  _∧ⱽ_ _∨ⱽ_ : Fmⱽ → Fmⱽ → Fmⱽ
  ∃ⱽ        : (X : Obj) → (Tmⱽ X → Fmⱽ) → Fmⱽ

infix 3 ∃ⱽ
syntax ∃ⱽ X (λ x → φ) = ∃[ x ∶ X ] φ

-- The type at, and the variable at, a level.
private
  tyL : Ctx → ℕ → Obj
  tyL ∙       n = ⊤ᶜ
  tyL (Γ ▹ X) n = if n ≡ᵇ len Γ then X else tyL Γ n

  pick : ∀ {Γ X Y} (b : Bool) → Tmᶠ Γ X → Tmᶠ Γ Y → Tmᶠ Γ (if b then X else Y)
  pick true  s t = s
  pick false s t = t

  vL : ∀ Γ n → Tmᶠ Γ (tyL Γ n)
  vL ∙       n = ‵! id
  vL (Γ ▹ X) n = pick (n ≡ᵇ len Γ) v₀ (wkᵗ (vL Γ n))

  readᵗ : ∀ Γ → Tmⱽ X → Chk o (Tmᶠ Γ X)
  readᵗ {X} Γ (‵ level n) = mapC (λ p → subst (Tmᶠ Γ) (sym p) (vL Γ n)) (ask X (tyL Γ n))
  readᵗ Γ (‵! k)          = pureC (‵! k)
  readᵗ Γ (f ⊚ t)         = mapC (f ⊚_) (readᵗ Γ t)
  readᵗ Γ ‵⟨ s , t ⟩      = zipC ‵⟨_,_⟩ (readᵗ Γ s) (readᵗ Γ t)

  fresh : ∀ Γ → Tmⱽ X
  fresh Γ = ‵ level (len Γ)

  readF : Fmⱽ → ∀ Γ → Chk o (Fm Γ)
  readF (t ∈ⱽ A)  Γ = mapC (_∈ᶠ A) (readᵗ Γ t)
  readF (s ≐ⱽ t)  Γ = zipC _≐_ (readᵗ Γ s) (readᵗ Γ t)
  readF ⊤ⱽ        Γ = pureC ⊤ᶠ
  readF ⊥ⱽ        Γ = pureC ⊥ᶠ
  readF (φ ∧ⱽ ψ)  Γ = zipC _∧ᶠ_ (readF φ Γ) (readF ψ Γ)
  readF (φ ∨ⱽ ψ)  Γ = zipC _∨ᶠ_ (readF φ Γ) (readF ψ Γ)
  readF (∃ⱽ X φ)  Γ = mapC (∃ᶠ X) (readF (φ (fresh Γ)) (Γ ▹ X))

-- Reading a formula in a context. Claims φ Γ is a nested product with
-- one Obj for each occurrence of a variable: claimed lists the types the
-- variables claim, held the types Γ has at their levels.
Claims : Fmⱽ → Ctx → Set o
Claims φ Γ = Chk.Cs (readF φ Γ)

claimed held : ∀ φ Γ → Claims φ Γ
claimed φ Γ = Chk.lhs (readF φ Γ)
held    φ Γ = Chk.rhs (readF φ Γ)

Typed : Fmⱽ → Ctx → Set o
Typed φ Γ = claimed φ Γ ≡ held φ Γ

read : ∀ φ Γ → Typed φ Γ → Fm Γ
read φ Γ ty = Chk.out (readF φ Γ) ty

------------------------------------------------------------------------
-- 2. Statements and lemmas

infix 1 _⟹_
data Sequentⱽ : Set (o ⊔ ℓ ⊔ e) where
  _⟹_ : Fmⱽ → Fmⱽ → Sequentⱽ

anteⱽ succⱽ : Sequentⱽ → Fmⱽ
anteⱽ (φ ⟹ ψ) = φ
succⱽ (φ ⟹ ψ) = ψ

-- Tmⱽ X₁ → … → R
Named : Ctx → Set (o ⊔ ℓ ⊔ e) → Set (o ⊔ ℓ ⊔ e)
Named ∙       R = R
Named (Θ ▹ X) R = Named Θ (Tmⱽ X → R)

Statement : Ctx → Set (o ⊔ ℓ ⊔ e)
Statement Θ = Named Θ Sequentⱽ

-- One term for each variable of Θ
Tmsⱽ : Ctx → Set (o ⊔ ℓ)
Tmsⱽ ∙       = ⊤
Tmsⱽ (Θ ▹ X) = Tmsⱽ Θ × Tmⱽ X

private
  atᴳ : ∀ Θ {R : Set (o ⊔ ℓ ⊔ e)} → Named Θ R → Tmsⱽ Θ → R
  atᴳ ∙       r _        = r
  atᴳ (Θ ▹ X) f (ts , t) = atᴳ Θ f ts t

  vars : ∀ Θ → Tmsⱽ Θ
  vars ∙       = tt
  vars (Θ ▹ X) = vars Θ , fresh Θ

  readTs : ∀ Γ Θ → Tmsⱽ Θ → Chk o (S.Tms Γ Θ)
  readTs Γ ∙       _        = pureC tt
  readTs Γ (Θ ▹ X) (ts , t) = zipC _,_ (readTs Γ Θ ts) (readᵗ Γ t)

at : ∀ Θ → Statement Θ → Tmsⱽ Θ → Sequentⱽ
at Θ s ts = atᴳ Θ s ts

private
  atVars : ∀ Θ → Statement Θ → Sequentⱽ
  atVars Θ s = at Θ s (vars Θ)

  readS′ : ∀ Θ → Statement Θ → Chk o (R.Sequent Θ)
  readS′ Θ s = zipC R._⟹_ (readF (anteⱽ (atVars Θ s)) Θ) (readF (succⱽ (atVars Θ s)) Θ)

-- The statement at the variables of Θ, read in Θ.
TypedS : ∀ Θ → Statement Θ → Set o
TypedS Θ s = Chk.lhs (readS′ Θ s) ≡ Chk.rhs (readS′ Θ s)

readS : ∀ Θ (s : Statement Θ) → TypedS Θ s → R.Sequent Θ
readS Θ s ty = Chk.out (readS′ Θ s) ty

-- A lemma of Proof.Syntax, with its statement restated.
record Lemma : Set (o ⊔ ℓ ⊔ e) where
  constructor restate
  field
    old   : S.Lemma
    stmt  : Statement (S.Lemma.ctx old)
    typed : TypedS (S.Lemma.ctx old) stmt
    same  : readS (S.Lemma.ctx old) stmt typed ≡ (S.Lemma.ant old R.⟹ S.Lemma.cons old)

-- Lemmas of Proof.Rules come in by this: restate (core L) statement.
core : R.Lemma → S.Lemma
core (R.mk Θ s n v) = S.lemma Θ (R.ante (R.sequent Θ s)) (R.succ (R.sequent Θ s)) v

inst : (L : Lemma) → Tmsⱽ (S.Lemma.ctx (Lemma.old L)) → Sequentⱽ
inst L = at (S.Lemma.ctx (Lemma.old L)) (Lemma.stmt L)

------------------------------------------------------------------------
-- 3. Evidence and proofs

infix 2 ⊢ⱽ_
data ⊢ⱽ_ : Fmⱽ → Set (o ⊔ ℓ ⊔ e)

private
  ForTermsᴳ : ∀ Θ {R : Set (o ⊔ ℓ ⊔ e)} → Named Θ R → (R → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
  ForTermsᴳ ∙       s K = K s
  ForTermsᴳ (Θ ▹ X) s K = ForTermsᴳ Θ s (λ f → (t : Tmⱽ X) → K (f t))

-- (t₁ : Tmⱽ X₁) → … → K (s t₁ …)
ForTerms : ∀ Θ → Statement Θ → (Sequentⱽ → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
ForTerms Θ s K = ForTermsᴳ Θ s K

private
  ForTermsⁱᴳ : ∀ Θ {R : Set (o ⊔ ℓ ⊔ e)} → Named Θ R → (R → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
  ForTermsⁱᴳ ∙       s K = K s
  ForTermsⁱᴳ (Θ ▹ X) s K = ForTermsⁱᴳ Θ s (λ f → {t : Tmⱽ X} → K (f t))

-- {t₁ : Tmⱽ X₁} → … → K (s t₁ …)
ForTermsⁱ : ∀ Θ → Statement Θ → (Sequentⱽ → Set (o ⊔ ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
ForTermsⁱ Θ s K = ForTermsⁱᴳ Θ s K

data ⊢ⱽ_ where
  -- used by compile only: hypothesis number n
  hyp   : ℕ → ∀ {φ} → ⊢ⱽ φ
  triv  : ⊢ⱽ ⊤ⱽ
  _,,_  : ∀ {φ ψ} → ⊢ⱽ φ → ⊢ⱽ ψ → ⊢ⱽ φ ∧ⱽ ψ
  fstᵖ  : ∀ {φ ψ} → ⊢ⱽ φ ∧ⱽ ψ → ⊢ⱽ φ
  sndᵖ  : ∀ {φ ψ} → ⊢ⱽ φ ∧ⱽ ψ → ⊢ⱽ ψ
  inl   : ∀ {φ ψ} → ⊢ⱽ φ → ⊢ⱽ φ ∨ⱽ ψ
  inr   : ∀ {φ ψ} → ⊢ⱽ ψ → ⊢ⱽ φ ∨ⱽ ψ
  give  : ∀ {φ : Tmⱽ X → Fmⱽ} (t : Tmⱽ X) → ⊢ⱽ φ t → ⊢ⱽ ∃ⱽ X φ
  reflᵖ : {t : Tmⱽ X} → ⊢ⱽ t ≐ⱽ t
  symᵖ  : {s t : Tmⱽ X} → ⊢ⱽ s ≐ⱽ t → ⊢ⱽ t ≐ⱽ s
  transᵖ : {s t u : Tmⱽ X} → ⊢ⱽ s ≐ⱽ t → ⊢ⱽ t ≐ⱽ u → ⊢ⱽ s ≐ⱽ u
  by    : (L : Lemma) (ts : Tmsⱽ (S.Lemma.ctx (Lemma.old L))) → ⊢ⱽ anteⱽ (inst L ts) →
          ⊢ⱽ succⱽ (inst L ts)
  conv  : {s t : Tmⱽ X} {A : Sub X} → ⊢ⱽ s ≐ⱽ t → ⊢ⱽ t ∈ⱽ A → ⊢ⱽ s ∈ⱽ A
  congᵖ : {s t : Tmⱽ X} (f : X ⇒ Y) → ⊢ⱽ s ≐ⱽ t → ⊢ⱽ (f ⊚ s) ≐ⱽ (f ⊚ t)
  pairᵖ : {s s′ : Tmⱽ X} {t t′ : Tmⱽ Y} →
          ⊢ⱽ s ≐ⱽ s′ → ⊢ⱽ t ≐ⱽ t′ → ⊢ⱽ ‵⟨ s , t ⟩ ≐ⱽ ‵⟨ s′ , t′ ⟩

data Pf (G : Fmⱽ) : Set (o ⊔ ℓ ⊔ e) where
  done   : ⊢ⱽ G → Pf G
  cases  : ∀ {φ ψ} → ⊢ⱽ φ ∨ⱽ ψ → (⊢ⱽ φ → Pf G) → (⊢ⱽ ψ → Pf G) → Pf G
  obtain : ∀ {φ : Tmⱽ X → Fmⱽ} → ⊢ⱽ ∃ⱽ X φ → ((x : Tmⱽ X) → ⊢ⱽ φ x → Pf G) → Pf G
  absurd : ⊢ⱽ ⊥ⱽ → Pf G
  -- user-facing form: get
  use    : (L : Lemma) (ts : Tmsⱽ (S.Lemma.ctx (Lemma.old L))) → ⊢ⱽ anteⱽ (inst L ts) →
           (⊢ⱽ succⱽ (inst L ts) → Pf G) → Pf G

-- A line of a do-block that yields an A: a predicate transformer.
Line : Set (o ⊔ ℓ ⊔ e) → Set (o ⊔ ℓ ⊔ e)
Line A = ∀ {G} → (A → Pf G) → Pf G

infixl 1 _>>=_
_>>=_ : ∀ {A G} → Line A → (A → Pf G) → Pf G
a >>= k = a k

Step : Sequentⱽ → Set (o ⊔ ℓ ⊔ e)
Step (φ ⟹ ψ) = ⊢ⱽ φ → Line (⊢ⱽ ψ)

private
  for-termsⁱ : ∀ Θ {R} (s : Named Θ R) K → (∀ ts → K (atᴳ Θ s ts)) → ForTermsⁱᴳ Θ s K
  for-termsⁱ ∙       s K f = f tt
  for-termsⁱ (Θ ▹ X) s K f = for-termsⁱ Θ s _ (λ ts {t} → f (ts , t))

  for-terms⁻ : ∀ Θ {R} (s : Named Θ R) K → ForTermsᴳ Θ s K → ∀ ts → K (atᴳ Θ s ts)
  for-terms⁻ ∙       s K f _        = f
  for-terms⁻ (Θ ▹ X) s K f (ts , t) = for-terms⁻ Θ s _ f ts t

  step : ∀ q → (∀ {G} → ⊢ⱽ anteⱽ q → (⊢ⱽ succⱽ q → Pf G) → Pf G) → Step q
  step (φ ⟹ ψ) f = λ h k → f h k

get : (L : Lemma) → ForTermsⁱ (S.Lemma.ctx (Lemma.old L)) (Lemma.stmt L) Step
get L = for-termsⁱ (S.Lemma.ctx (Lemma.old L)) (Lemma.stmt L) Step
  (λ ts → step (inst L ts) (use L ts))

-- An equation fact (antecedent ⊤ⱽ) as evidence.
Equation : Sequentⱽ → Set (o ⊔ ℓ ⊔ e)
Equation (⊤ⱽ ⟹ ψ) = ⊢ⱽ ψ
Equation (_  ⟹ _) = One

private
  equation : ∀ q → (⊢ⱽ anteⱽ q → ⊢ⱽ succⱽ q) → Equation q
  equation (⊤ⱽ       ⟹ ψ) f = f triv
  equation ((_ ∈ⱽ _) ⟹ ψ) f = one
  equation ((_ ≐ⱽ _) ⟹ ψ) f = one
  equation (⊥ⱽ       ⟹ ψ) f = one
  equation ((_ ∧ⱽ _) ⟹ ψ) f = one
  equation ((_ ∨ⱽ _) ⟹ ψ) f = one
  equation (∃ⱽ _ _   ⟹ ψ) f = one

eq : (L : Lemma) → ForTermsⁱ (S.Lemma.ctx (Lemma.old L)) (Lemma.stmt L) Equation
eq L = for-termsⁱ (S.Lemma.ctx (Lemma.old L)) (Lemma.stmt L) Equation
  (λ ts → equation (inst L ts) (by L ts))

-- The evidence for φ, with every ∧ at its head a pair, to be taken
-- apart by pattern matching. Rebuild a conjunction with _,,_.
Parts : Fmⱽ → Set (o ⊔ ℓ ⊔ e)
Parts (φ ∧ⱽ ψ)  = Parts φ × Parts ψ
Parts (t ∈ⱽ A)  = ⊢ⱽ t ∈ⱽ A
Parts (s ≐ⱽ t)  = ⊢ⱽ s ≐ⱽ t
Parts ⊤ⱽ        = ⊢ⱽ ⊤ⱽ
Parts ⊥ⱽ        = ⊢ⱽ ⊥ⱽ
Parts (φ ∨ⱽ ψ)  = ⊢ⱽ φ ∨ⱽ ψ
Parts (∃ⱽ X φ)  = ⊢ⱽ ∃ⱽ X φ

private
  apart : ∀ φ → ⊢ⱽ φ → Parts φ
  apart (φ ∧ⱽ ψ)  d = apart φ (fstᵖ d) , apart ψ (sndᵖ d)
  apart (t ∈ⱽ A)  d = d
  apart (s ≐ⱽ t)  d = d
  apart ⊤ⱽ        d = d
  apart ⊥ⱽ        d = d
  apart (φ ∨ⱽ ψ)  d = d
  apart (∃ⱽ X φ)  d = d

-- for evidence from get or a branch of cases
parts : ∀ {φ} → ⊢ⱽ φ → Line (Parts φ)
parts {φ} d k = k (apart φ d)

-- a witness, with its property in parts
find : ∀ {φ : Tmⱽ X → Fmⱽ} → Line (⊢ⱽ ∃ⱽ X φ) → Line (Σ[ x ∈ Tmⱽ X ] Parts (φ x))
find {φ = φ} a k = a (λ h → obtain h (λ x p → k (x , apart (φ x) p)))

------------------------------------------------------------------------
-- 4. Theorems

-- the premise arrives in parts
Suppose : Sequentⱽ → Set (o ⊔ ℓ ⊔ e)
Suppose (φ ⟹ ψ) = Parts φ → Pf ψ

-- (x₁ : Tmⱽ X₁) … → Parts antecedent → Pf conclusion
data Theorem (Θ : Ctx) (s : Statement Θ) : Set (o ⊔ ℓ ⊔ e) where
  suppose : ForTerms Θ s Suppose → Theorem Θ s

------------------------------------------------------------------------
-- The translation. Phase 1 reads what the proof mentions into first-order
-- data (Raw). Phase 2 is given the hypotheses and the goal, computes the
-- core formula each piece of evidence proves, and compares it with the
-- formula a rule needs, where one is needed.

private
  -- What phase 1 produces: the proof with every variable and formula it
  -- mentions read. Phase 2 works on this first-order data only.
  data Evid (Γ : Ctx) : Set c₂ where
    hypᵉ   : ℕ → Evid Γ
    trivᵉ  : Evid Γ
    pairᵉ  : Evid Γ → Evid Γ → Evid Γ
    fstᵉ sndᵉ : Evid Γ → Evid Γ
    inlᵉ inrᵉ : Fm Γ → Evid Γ → Evid Γ
    giveᵉ  : ∀ {X} → Tmᶠ Γ X → Fm (Γ ▹ X) → Evid Γ → Evid Γ
    reflᵉ  : ∀ {X} → Tmᶠ Γ X → Evid Γ
    symᵉ   : ∀ {X} → Tmᶠ Γ X → Tmᶠ Γ X → Evid Γ → Evid Γ
    transᵉ : ∀ {X} → Tmᶠ Γ X → Tmᶠ Γ X → Tmᶠ Γ X → Evid Γ → Evid Γ → Evid Γ
    byᵉ    : (L : S.Lemma) → S.Tms Γ (S.Lemma.ctx L) → Evid Γ → Evid Γ
    convᵉ  : ∀ {X} → Tmᶠ Γ X → Tmᶠ Γ X → Sub X → Evid Γ → Evid Γ → Evid Γ
    congᵉ  : ∀ {X Y} → X ⇒ Y → Tmᶠ Γ X → Tmᶠ Γ X → Evid Γ → Evid Γ
    -- equality of pairs (pairᵉ is the evidence of a conjunction)
    eqpairᵉ : ∀ {X Y} → Tmᶠ Γ X → Tmᶠ Γ X → Tmᶠ Γ Y → Tmᶠ Γ Y → Evid Γ → Evid Γ → Evid Γ

  data Raw (Γ : Ctx) : Set c₂ where
    doneᵖ   : Evid Γ → Raw Γ
    casesᵖ  : (α β : Fm Γ) → Evid Γ → Raw Γ → Raw Γ → Raw Γ
    obtainᵖ : ∀ {X} → Fm (Γ ▹ X) → Evid Γ → Raw (Γ ▹ X) → Raw Γ
    absurdᵖ : Evid Γ → Raw Γ
    useᵖ    : (L : S.Lemma) → S.Tms Γ (S.Lemma.ctx L) → Evid Γ → Raw Γ → Raw Γ

  ----------------------------------------------------------------------
  -- phase 1

  evid : ∀ {φ} → ⊢ⱽ φ → ∀ Γ → Chk o (Evid Γ)
  evid (hyp n)     Γ = pureC (hypᵉ n)
  evid triv        Γ = pureC trivᵉ
  evid (d ,, d′)   Γ = zipC pairᵉ (evid d Γ) (evid d′ Γ)
  evid (fstᵖ d)    Γ = mapC fstᵉ (evid d Γ)
  evid (sndᵖ d)    Γ = mapC sndᵉ (evid d Γ)
  evid (inl {ψ = ψ} d) Γ = zipC inlᵉ (readF ψ Γ) (evid d Γ)
  evid (inr {φ = φ} d) Γ = zipC inrᵉ (readF φ Γ) (evid d Γ)
  evid (give {X = X} {φ} t d) Γ =
    zipC (λ (t′ , Φ) → giveᵉ t′ Φ) (zipC _,_ (readᵗ Γ t) (readF (φ (fresh Γ)) (Γ ▹ X))) (evid d Γ)
  evid (reflᵖ {t = t}) Γ = mapC reflᵉ (readᵗ Γ t)
  evid (symᵖ {s = s} {t} d) Γ =
    zipC (λ (s′ , t′) → symᵉ s′ t′) (zipC _,_ (readᵗ Γ s) (readᵗ Γ t)) (evid d Γ)
  evid (transᵖ {s = s} {t} {u} d d′) Γ =
    zipC (λ (s′ , t′ , u′) (x , y) → transᵉ s′ t′ u′ x y)
      (zipC _,_ (readᵗ Γ s) (zipC _,_ (readᵗ Γ t) (readᵗ Γ u)))
      (zipC _,_ (evid d Γ) (evid d′ Γ))
  evid (by L ts d) Γ =
    zipC (byᵉ (Lemma.old L)) (readTs Γ (S.Lemma.ctx (Lemma.old L)) ts) (evid d Γ)
  evid (conv {s = s} {t} {A} d d′) Γ =
    zipC (λ (s′ , t′) (x , y) → convᵉ s′ t′ A x y)
      (zipC _,_ (readᵗ Γ s) (readᵗ Γ t)) (zipC _,_ (evid d Γ) (evid d′ Γ))
  evid (congᵖ {s = s} {t} f d) Γ =
    zipC (λ (s′ , t′) → congᵉ f s′ t′) (zipC _,_ (readᵗ Γ s) (readᵗ Γ t)) (evid d Γ)
  evid (pairᵖ {s = s} {s′} {t} {t′} d d′) Γ =
    zipC (λ ((u , u′) , (w , w′)) (x , y) → eqpairᵉ u u′ w w′ x y)
      (zipC _,_ (zipC _,_ (readᵗ Γ s) (readᵗ Γ s′)) (zipC _,_ (readᵗ Γ t) (readᵗ Γ t′)))
      (zipC _,_ (evid d Γ) (evid d′ Γ))

  -- h is the number of hypotheses, so the number of the next one
  proof : ∀ {G} → Pf G → ∀ Γ → ℕ → Chk o (Raw Γ)
  proof (done d) Γ h = mapC doneᵖ (evid d Γ)
  proof (cases {φ} {ψ} d l r) Γ h =
    zipC (λ ((α , β) , x) (y , z) → casesᵖ α β x y z)
      (zipC _,_ (zipC _,_ (readF φ Γ) (readF ψ Γ)) (evid d Γ))
      (zipC _,_ (proof (l (hyp h)) Γ (sucⁿ h)) (proof (r (hyp h)) Γ (sucⁿ h)))
  proof (obtain {X = X} {φ} d k) Γ h =
    zipC (λ (Φ , x) → obtainᵖ Φ x)
      (zipC _,_ (readF (φ (fresh Γ)) (Γ ▹ X)) (evid d Γ))
      (proof (k (fresh Γ) (hyp h)) (Γ ▹ X) (sucⁿ h))
  proof (absurd d) Γ h = mapC absurdᵖ (evid d Γ)
  proof (use L ts d k) Γ h =
    zipC (λ (σ , x) → useᵖ (Lemma.old L) σ x)
      (zipC _,_ (readTs Γ (S.Lemma.ctx (Lemma.old L)) ts) (evid d Γ))
      (proof (k (hyp h)) Γ (sucⁿ h))

  ----------------------------------------------------------------------
  -- phase 2

  -- Phase 2 infers: the formula a piece of evidence proves is computed
  -- from the context, and compared only where a rule needs a given one.

  -- The conjuncts of a formula; ⊤ᶠ if it is not a conjunction, so that
  -- inference is total. A wrong use fails a later comparison.
  conjˡ conjʳ : ∀ {Γ} → Fm Γ → Fm Γ
  conjˡ (φ ∧ᶠ ψ) = φ
  conjˡ _        = ⊤ᶠ
  conjʳ (φ ∧ᶠ ψ) = ψ
  conjʳ _        = ⊤ᶠ

  projˡ : ∀ {Γ} {H : Hyps Γ} (α : Fm Γ) → H ⊢ α → H ⊢ conjˡ α
  projˡ (φ ∧ᶠ ψ) d = S.fstᵖ d
  projˡ (t ∈ᶠ A) _ = S.triv
  projˡ (s ≐ t)  _ = S.triv
  projˡ ⊤ᶠ       _ = S.triv
  projˡ ⊥ᶠ       _ = S.triv
  projˡ (φ ∨ᶠ ψ) _ = S.triv
  projˡ (∃ᶠ X φ) _ = S.triv

  projʳ : ∀ {Γ} {H : Hyps Γ} (α : Fm Γ) → H ⊢ α → H ⊢ conjʳ α
  projʳ (φ ∧ᶠ ψ) d = S.sndᵖ d
  projʳ (t ∈ᶠ A) _ = S.triv
  projʳ (s ≐ t)  _ = S.triv
  projʳ ⊤ᶠ       _ = S.triv
  projʳ ⊥ᶠ       _ = S.triv
  projʳ (φ ∨ᶠ ψ) _ = S.triv
  projʳ (∃ᶠ X φ) _ = S.triv

  -- the formula a piece of evidence proves
  fm : ∀ {Γ} → Hyps Γ → Evid Γ → Fm Γ
  fm H (hypᵉ n)        = S.atʰ H n
  fm H trivᵉ           = ⊤ᶠ
  fm H (pairᵉ x y)     = fm H x ∧ᶠ fm H y
  fm H (fstᵉ x)        = conjˡ (fm H x)
  fm H (sndᵉ x)        = conjʳ (fm H x)
  fm H (inlᵉ β x)      = fm H x ∨ᶠ β
  fm H (inrᵉ α x)      = α ∨ᶠ fm H x
  fm H (giveᵉ t Φ x)   = ∃ᶠ _ Φ
  fm H (reflᵉ t)       = t ≐ t
  fm H (symᵉ s t x)    = t ≐ s
  fm H (transᵉ s t u x y) = s ≐ u
  fm H (byᵉ L σ x)     = subᶠ ⌊ σ ⌋ (S.Lemma.cons L)
  fm H (convᵉ s t A x y) = s ∈ᶠ A
  fm H (congᵉ f s t x)    = (f ⊚ s) ≐ (f ⊚ t)
  fm H (eqpairᵉ s s′ t t′ x y) = ‵⟨ s , t ⟩ ≐ ‵⟨ s′ , t′ ⟩

  -- What phase 2 compares: at every place where a rule needs a formula,
  -- the formula the evidence proves (side true) and the one needed (side
  -- false). The two are trees shaped like the proof, indexed by it, so
  -- that neither their types nor the comparison need any computing
  -- beyond the trees themselves.

  data Cmpᵉ {Γ : Ctx} : Evid Γ → Set c₂ where
    hypᶜ   : ∀ {n} → Cmpᵉ (hypᵉ n)
    trivᶜ  : Cmpᵉ trivᵉ
    pairᶜ  : ∀ {x y} → Cmpᵉ x → Cmpᵉ y → Cmpᵉ (pairᵉ x y)
    fstᶜ   : ∀ {x} → Cmpᵉ x → Cmpᵉ (fstᵉ x)
    sndᶜ   : ∀ {x} → Cmpᵉ x → Cmpᵉ (sndᵉ x)
    inlᶜ   : ∀ {β x} → Cmpᵉ x → Cmpᵉ (inlᵉ β x)
    inrᶜ   : ∀ {α x} → Cmpᵉ x → Cmpᵉ (inrᵉ α x)
    giveᶜ  : ∀ {X} {t : Tmᶠ Γ X} {Φ x} → Fm Γ → Cmpᵉ x → Cmpᵉ (giveᵉ t Φ x)
    reflᶜ  : ∀ {X} {t : Tmᶠ Γ X} → Cmpᵉ (reflᵉ t)
    symᶜ   : ∀ {X} {s t : Tmᶠ Γ X} {x} → Fm Γ → Cmpᵉ x → Cmpᵉ (symᵉ s t x)
    transᶜ : ∀ {X} {s t u : Tmᶠ Γ X} {x y} → Fm Γ → Fm Γ → Cmpᵉ x → Cmpᵉ y →
             Cmpᵉ (transᵉ s t u x y)
    byᶜ    : ∀ {L σ x} → Fm Γ → Cmpᵉ x → Cmpᵉ (byᵉ L σ x)
    convᶜ  : ∀ {X} {s t : Tmᶠ Γ X} {A x y} → Fm Γ → Fm Γ → Cmpᵉ x → Cmpᵉ y →
             Cmpᵉ (convᵉ s t A x y)
    congᶜ  : ∀ {X Y} {f : X ⇒ Y} {s t x} → Fm Γ → Cmpᵉ x → Cmpᵉ (congᵉ f s t x)
    eqpairᶜ : ∀ {X Y} {s s′ : Tmᶠ Γ X} {t t′ : Tmᶠ Γ Y} {x y} → Fm Γ → Fm Γ → Cmpᵉ x → Cmpᵉ y →
             Cmpᵉ (eqpairᵉ s s′ t t′ x y)

  data Cmpᵖ : (Γ : Ctx) → Raw Γ → Set c₂ where
    doneᶜ   : ∀ {Γ x} → Fm Γ → Cmpᵉ x → Cmpᵖ Γ (doneᵖ x)
    casesᶜ  : ∀ {Γ α β x l r} → Fm Γ → Cmpᵉ x → Cmpᵖ Γ l → Cmpᵖ Γ r →
              Cmpᵖ Γ (casesᵖ α β x l r)
    obtainᶜ : ∀ {Γ X Φ x k} → Fm Γ → Cmpᵉ x → Cmpᵖ (Γ ▹ X) k → Cmpᵖ Γ (obtainᵖ Φ x k)
    absurdᶜ : ∀ {Γ x} → Fm Γ → Cmpᵉ x → Cmpᵖ Γ (absurdᵖ x)
    useᶜ    : ∀ {Γ L σ x k} → Fm Γ → Cmpᵉ x → Cmpᵖ Γ k → Cmpᵖ Γ (useᵖ L σ x k)

  side : ∀ {Γ} → Bool → Fm Γ → Fm Γ → Fm Γ
  side true  α χ = α
  side false α χ = χ

  cmpᵉ : ∀ {Γ} → Bool → Hyps Γ → (x : Evid Γ) → Cmpᵉ x
  cmpᵉ b H (hypᵉ n)      = hypᶜ
  cmpᵉ b H trivᵉ         = trivᶜ
  cmpᵉ b H (pairᵉ x y)   = pairᶜ (cmpᵉ b H x) (cmpᵉ b H y)
  cmpᵉ b H (fstᵉ x)      = fstᶜ (cmpᵉ b H x)
  cmpᵉ b H (sndᵉ x)      = sndᶜ (cmpᵉ b H x)
  cmpᵉ b H (inlᵉ β x)    = inlᶜ (cmpᵉ b H x)
  cmpᵉ b H (inrᵉ α x)    = inrᶜ (cmpᵉ b H x)
  cmpᵉ b H (giveᵉ t Φ x) = giveᶜ (side b (fm H x) (Φ [ t ]₀)) (cmpᵉ b H x)
  cmpᵉ b H (reflᵉ t)     = reflᶜ
  cmpᵉ b H (symᵉ s t x)  = symᶜ (side b (fm H x) (s ≐ t)) (cmpᵉ b H x)
  cmpᵉ b H (transᵉ s t u x y) =
    transᶜ (side b (fm H x) (s ≐ t)) (side b (fm H y) (t ≐ u)) (cmpᵉ b H x) (cmpᵉ b H y)
  cmpᵉ b H (byᵉ L σ x)   = byᶜ (side b (fm H x) (subᶠ ⌊ σ ⌋ (S.Lemma.ant L))) (cmpᵉ b H x)
  cmpᵉ b H (convᵉ s t A x y) =
    convᶜ (side b (fm H x) (s ≐ t)) (side b (fm H y) (t ∈ᶠ A)) (cmpᵉ b H x) (cmpᵉ b H y)
  cmpᵉ b H (congᵉ f s t x)    = congᶜ (side b (fm H x) (s ≐ t)) (cmpᵉ b H x)
  cmpᵉ b H (eqpairᵉ s s′ t t′ x y) =
    eqpairᶜ (side b (fm H x) (s ≐ s′)) (side b (fm H y) (t ≐ t′)) (cmpᵉ b H x) (cmpᵉ b H y)

  cmpᵖ : ∀ {Γ} → Bool → Hyps Γ → Fm Γ → (r : Raw Γ) → Cmpᵖ Γ r
  cmpᵖ b H χ (doneᵖ x)          = doneᶜ (side b (fm H x) χ) (cmpᵉ b H x)
  cmpᵖ b H χ (casesᵖ α β x l r) =
    casesᶜ (side b (fm H x) (α ∨ᶠ β)) (cmpᵉ b H x) (cmpᵖ b (α ∷ H) χ l) (cmpᵖ b (β ∷ H) χ r)
  cmpᵖ b H χ (obtainᵖ Φ x k)    =
    obtainᶜ (side b (fm H x) (∃ᶠ _ Φ)) (cmpᵉ b H x) (cmpᵖ b (Φ ∷ wkʰ H) (wkᶠ χ) k)
  cmpᵖ b H χ (absurdᵖ x)        = absurdᶜ (side b (fm H x) ⊥ᶠ) (cmpᵉ b H x)
  cmpᵖ b H χ (useᵖ L σ x k)     =
    useᶜ (side b (fm H x) (subᶠ ⌊ σ ⌋ (S.Lemma.ant L))) (cmpᵉ b H x)
      (cmpᵖ b (subᶠ ⌊ σ ⌋ (S.Lemma.cons L) ∷ H) χ k)

  -- The two sides, and their equality taken apart node by node.
  Agreeᵉ : ∀ {Γ} → Hyps Γ → Evid Γ → Set c₂
  Agreeᵉ H x = cmpᵉ true H x ≡ cmpᵉ false H x

  Agreeᵖ : ∀ {Γ} → Hyps Γ → Fm Γ → Raw Γ → Set c₂
  Agreeᵖ H χ r = cmpᵖ true H χ r ≡ cmpᵖ false H χ r

  pair₁ : ∀ {Γ x y} → Cmpᵉ {Γ} (pairᵉ x y) → Cmpᵉ x
  pair₁ (pairᶜ c _) = c
  pair₂ : ∀ {Γ x y} → Cmpᵉ {Γ} (pairᵉ x y) → Cmpᵉ y
  pair₂ (pairᶜ _ c) = c
  fst₁ : ∀ {Γ x} → Cmpᵉ {Γ} (fstᵉ x) → Cmpᵉ x
  fst₁ (fstᶜ c) = c
  snd₁ : ∀ {Γ x} → Cmpᵉ {Γ} (sndᵉ x) → Cmpᵉ x
  snd₁ (sndᶜ c) = c
  inl₁ : ∀ {Γ β x} → Cmpᵉ {Γ} (inlᵉ β x) → Cmpᵉ x
  inl₁ (inlᶜ c) = c
  inr₁ : ∀ {Γ α x} → Cmpᵉ {Γ} (inrᵉ α x) → Cmpᵉ x
  inr₁ (inrᶜ c) = c
  give₀ : ∀ {Γ X} {t : Tmᶠ Γ X} {Φ x} → Cmpᵉ (giveᵉ t Φ x) → Fm Γ
  give₀ (giveᶜ φ _) = φ
  give₁ : ∀ {Γ X} {t : Tmᶠ Γ X} {Φ x} → Cmpᵉ (giveᵉ t Φ x) → Cmpᵉ x
  give₁ (giveᶜ _ c) = c
  sym₀ : ∀ {Γ X} {s t : Tmᶠ Γ X} {x} → Cmpᵉ (symᵉ s t x) → Fm Γ
  sym₀ (symᶜ φ _) = φ
  sym₁ : ∀ {Γ X} {s t : Tmᶠ Γ X} {x} → Cmpᵉ (symᵉ s t x) → Cmpᵉ x
  sym₁ (symᶜ _ c) = c
  trans₀ trans₀′ : ∀ {Γ X} {s t u : Tmᶠ Γ X} {x y} → Cmpᵉ (transᵉ s t u x y) → Fm Γ
  trans₀  (transᶜ φ _ _ _) = φ
  trans₀′ (transᶜ _ φ _ _) = φ
  trans₁ : ∀ {Γ X} {s t u : Tmᶠ Γ X} {x y} → Cmpᵉ (transᵉ s t u x y) → Cmpᵉ x
  trans₁ (transᶜ _ _ c _) = c
  trans₂ : ∀ {Γ X} {s t u : Tmᶠ Γ X} {x y} → Cmpᵉ (transᵉ s t u x y) → Cmpᵉ y
  trans₂ (transᶜ _ _ _ c) = c
  by₀ : ∀ {Γ L σ x} → Cmpᵉ {Γ} (byᵉ L σ x) → Fm Γ
  by₀ (byᶜ φ _) = φ
  by₁ : ∀ {Γ L σ x} → Cmpᵉ {Γ} (byᵉ L σ x) → Cmpᵉ x
  by₁ (byᶜ _ c) = c
  conv₀ conv₀′ : ∀ {Γ X} {s t : Tmᶠ Γ X} {A x y} → Cmpᵉ (convᵉ s t A x y) → Fm Γ
  conv₀  (convᶜ φ _ _ _) = φ
  conv₀′ (convᶜ _ φ _ _) = φ
  conv₁ : ∀ {Γ X} {s t : Tmᶠ Γ X} {A x y} → Cmpᵉ (convᵉ s t A x y) → Cmpᵉ x
  conv₁ (convᶜ _ _ c _) = c
  conv₂ : ∀ {Γ X} {s t : Tmᶠ Γ X} {A x y} → Cmpᵉ (convᵉ s t A x y) → Cmpᵉ y
  conv₂ (convᶜ _ _ _ c) = c
  cong₀ : ∀ {Γ X Y} {f : X ⇒ Y} {s t x} → Cmpᵉ {Γ} (congᵉ f s t x) → Fm Γ
  cong₀ (congᶜ φ _) = φ
  cong₁ : ∀ {Γ X Y} {f : X ⇒ Y} {s t x} → Cmpᵉ {Γ} (congᵉ f s t x) → Cmpᵉ x
  cong₁ (congᶜ _ c) = c
  eqpair₀ eqpair₀′ : ∀ {Γ X Y} {s s′ : Tmᶠ Γ X} {t t′ : Tmᶠ Γ Y} {x y} →
                     Cmpᵉ (eqpairᵉ s s′ t t′ x y) → Fm Γ
  eqpair₀  (eqpairᶜ φ _ _ _) = φ
  eqpair₀′ (eqpairᶜ _ φ _ _) = φ
  eqpair₁ : ∀ {Γ X Y} {s s′ : Tmᶠ Γ X} {t t′ : Tmᶠ Γ Y} {x y} →
            Cmpᵉ (eqpairᵉ s s′ t t′ x y) → Cmpᵉ x
  eqpair₁ (eqpairᶜ _ _ c _) = c
  eqpair₂ : ∀ {Γ X Y} {s s′ : Tmᶠ Γ X} {t t′ : Tmᶠ Γ Y} {x y} →
            Cmpᵉ (eqpairᵉ s s′ t t′ x y) → Cmpᵉ y
  eqpair₂ (eqpairᶜ _ _ _ c) = c

  -- evidence of α is evidence of χ, if they are equal
  as : ∀ {Γ} {H : Hyps Γ} {α χ : Fm Γ} → H ⊢ α → α ≡ χ → H ⊢ χ
  as {H = H} d p = subst (H ⊢_) p d

  check : ∀ {Γ} (H : Hyps Γ) (x : Evid Γ) → Agreeᵉ H x → H ⊢ fm H x
  check H (hypᵉ n)      p = S.hyp n
  check H trivᵉ         p = S.triv
  check H (pairᵉ x y)   p = check H x (cong pair₁ p) S.,, check H y (cong pair₂ p)
  check H (fstᵉ x)      p = projˡ (fm H x) (check H x (cong fst₁ p))
  check H (sndᵉ x)      p = projʳ (fm H x) (check H x (cong snd₁ p))
  check H (inlᵉ β x)    p = S.inl (check H x (cong inl₁ p))
  check H (inrᵉ α x)    p = S.inr (check H x (cong inr₁ p))
  check H (giveᵉ t Φ x) p =
    S.give {φ = Φ} t (as (check H x (cong give₁ p)) (cong give₀ p))
  check H (reflᵉ t)     p = S.reflᵖ
  check H (symᵉ s t x)  p = S.symᵖ (as (check H x (cong sym₁ p)) (cong sym₀ p))
  check H (transᵉ s t u x y) p =
    S.transᵖ (as (check H x (cong trans₁ p)) (cong trans₀ p))
             (as (check H y (cong trans₂ p)) (cong trans₀′ p))
  check H (byᵉ L σ x)   p = S.by L σ (as (check H x (cong by₁ p)) (cong by₀ p))
  check H (convᵉ s t A x y) p =
    S.conv (as (check H x (cong conv₁ p)) (cong conv₀ p))
           (as (check H y (cong conv₂ p)) (cong conv₀′ p))
  check H (congᵉ f s t x) p = S.congᵖ f (as (check H x (cong cong₁ p)) (cong cong₀ p))
  check H (eqpairᵉ s s′ t t′ x y) p =
    S.pairᵖ (as (check H x (cong eqpair₁ p)) (cong eqpair₀ p))
            (as (check H y (cong eqpair₂ p)) (cong eqpair₀′ p))

  done₀ : ∀ {Γ x} → Cmpᵖ Γ (doneᵖ x) → Fm Γ
  done₀ (doneᶜ φ _) = φ
  done₁ : ∀ {Γ x} → Cmpᵖ Γ (doneᵖ x) → Cmpᵉ x
  done₁ (doneᶜ _ c) = c
  cases₀ : ∀ {Γ α β x l r} → Cmpᵖ Γ (casesᵖ α β x l r) → Fm Γ
  cases₀ (casesᶜ φ _ _ _) = φ
  cases₁ : ∀ {Γ α β x l r} → Cmpᵖ Γ (casesᵖ α β x l r) → Cmpᵉ x
  cases₁ (casesᶜ _ c _ _) = c
  cases₂ : ∀ {Γ α β x l r} → Cmpᵖ Γ (casesᵖ α β x l r) → Cmpᵖ Γ l
  cases₂ (casesᶜ _ _ c _) = c
  cases₃ : ∀ {Γ α β x l r} → Cmpᵖ Γ (casesᵖ α β x l r) → Cmpᵖ Γ r
  cases₃ (casesᶜ _ _ _ c) = c
  obtain₀ : ∀ {Γ X Φ x} {k : Raw (Γ ▹ X)} → Cmpᵖ Γ (obtainᵖ Φ x k) → Fm Γ
  obtain₀ (obtainᶜ φ _ _) = φ
  obtain₁ : ∀ {Γ X Φ x} {k : Raw (Γ ▹ X)} → Cmpᵖ Γ (obtainᵖ Φ x k) → Cmpᵉ x
  obtain₁ (obtainᶜ _ c _) = c
  obtain₂ : ∀ {Γ X Φ x} {k : Raw (Γ ▹ X)} → Cmpᵖ Γ (obtainᵖ Φ x k) → Cmpᵖ (Γ ▹ X) k
  obtain₂ (obtainᶜ _ _ c) = c
  absurd₀ : ∀ {Γ x} → Cmpᵖ Γ (absurdᵖ x) → Fm Γ
  absurd₀ (absurdᶜ φ _) = φ
  absurd₁ : ∀ {Γ x} → Cmpᵖ Γ (absurdᵖ x) → Cmpᵉ x
  absurd₁ (absurdᶜ _ c) = c
  use₀ : ∀ {Γ L σ x k} → Cmpᵖ Γ (useᵖ L σ x k) → Fm Γ
  use₀ (useᶜ φ _ _) = φ
  use₁ : ∀ {Γ L σ x k} → Cmpᵖ Γ (useᵖ L σ x k) → Cmpᵉ x
  use₁ (useᶜ _ c _) = c
  use₂ : ∀ {Γ L σ x k} → Cmpᵖ Γ (useᵖ L σ x k) → Cmpᵖ Γ k
  use₂ (useᶜ _ _ c) = c

  checkP : ∀ {Γ} (H : Hyps Γ) (χ : Fm Γ) (r : Raw Γ) → Agreeᵖ H χ r → Proof Γ H χ
  checkP H χ (doneᵖ x)          p = S.done (as (check H x (cong done₁ p)) (cong done₀ p))
  checkP H χ (casesᵖ α β x l r) p =
    S.cases (as (check H x (cong cases₁ p)) (cong cases₀ p))
      (checkP (α ∷ H) χ l (cong cases₂ p)) (checkP (β ∷ H) χ r (cong cases₃ p))
  checkP H χ (obtainᵖ Φ x k)    p =
    S.obtain (as (check H x (cong obtain₁ p)) (cong obtain₀ p))
      (checkP (Φ ∷ wkʰ H) (wkᶠ χ) k (cong obtain₂ p))
  checkP H χ (absurdᵖ x)        p = S.absurd (as (check H x (cong absurd₁ p)) (cong absurd₀ p))
  checkP H χ (useᵖ L σ x k)     p =
    S.use L σ (as (check H x (cong use₁ p)) (cong use₀ p))
      (checkP (subᶠ ⌊ σ ⌋ (S.Lemma.cons L) ∷ H) χ k (cong use₂ p))

  body : ∀ Θ (s : Statement Θ) → Theorem Θ s → Pf (succⱽ (atVars Θ s))
  body Θ s (suppose f) = go (atVars Θ s) (for-terms⁻ Θ s Suppose f (vars Θ))
    where
    go : ∀ q → Suppose q → Pf (succⱽ q)
    go (φ ⟹ ψ) g = g (apart φ (hyp 0))

  translate : ∀ {Θ s} → Theorem Θ s → Chk o (Raw Θ)
  translate {Θ} {s} t = proof (body Θ s t) Θ 1

-- What is checked when a proof is translated, each by one refl:
-- WellTyped: every variable has the type it claims, in every formula used;
-- WellUsed: wherever a rule needs a given formula (the goal, a premise
-- of a lemma, a witness, what is opened or split), the evidence, read
-- off the context, proves it.
WellTyped : ∀ {Θ s} → Theorem Θ s → Set o
WellTyped t = Chk.lhs (translate t) ≡ Chk.rhs (translate t)

private
  -- the translated proof
  raw : ∀ {Θ s} (t : Theorem Θ s) → WellTyped t → Raw Θ
  raw t ty = Chk.out (translate t) ty

WellUsed : ∀ {Θ s} (t : Theorem Θ s) (st : TypedS Θ s) → WellTyped t → Set (o ⊔ ℓ ⊔ e)
WellUsed {Θ} {s} t st ty =
  Agreeᵖ (R.ante (readS Θ s st) ∷ []) (R.succ (readS Θ s st)) (raw t ty)

compile : ∀ {Θ s} (t : Theorem Θ s) (st : TypedS Θ s) (ty : WellTyped t) → WellUsed t st ty →
          Proof Θ (R.ante (readS Θ s st) ∷ []) (R.succ (readS Θ s st))
compile {Θ} {s} t st ty us =
  checkP (R.ante (readS Θ s st) ∷ []) (R.succ (readS Θ s st)) (raw t ty) us

-- The theorem as a lemma, for later proofs and for at-elements.
theorem : ∀ {Θ s} (t : Theorem Θ s) (st : TypedS Θ s) (ty : WellTyped t) → WellUsed t st ty → Lemma
theorem {Θ} {s} t st ty us = restate
  (S.lemma Θ (R.ante (readS Θ s st)) (R.succ (readS Θ s st))
     (⊨⇒entails (R.ante (readS Θ s st)) (R.succ (readS Θ s st))
        (λ ρ h → soundness (compile t st ty us) ρ (h , tt))))
  s st refl

private
  elements : ∀ {Δ} Θ {K : Env Δ Θ → Set a} → R.Elements Θ K → (ρ : Env Δ Θ) → K ρ
  elements ∙       f _       = f
  elements (Θ ▹ X) f (ρ , x) = elements Θ f ρ x

  -- the inverse of elements
  tabulate : ∀ {Δ} Θ {K : Env Δ Θ → Set a} → ((ρ : Env Δ Θ) → K ρ) → R.Elements Θ K
  tabulate ∙       f = f tt
  tabulate (Θ ▹ X) f = tabulate Θ (λ ρ x → f (ρ , x))

-- A lemma proved at elements, its statement written once, with named
-- binders; the proof takes one element for each variable.
fact : ∀ Θ (s : Statement Θ) (st : TypedS Θ s) →
       (∀ {Δ} → R.Elements {Δ = Δ} Θ
          (λ ρ → ρ ⊨ R.ante (readS Θ s st) → ρ ⊨ R.succ (readS Θ s st))) →
       Lemma
fact Θ s st h = restate
  (S.lemma Θ (R.ante (readS Θ s st)) (R.succ (readS Θ s st))
     (⊨⇒entails (R.ante (readS Θ s st)) (R.succ (readS Θ s st)) (elements Θ h)))
  s st refl

-- A lemma read at elements, one per variable: what a module exports.
at-elements : (L : Lemma) → ∀ {Δ} → R.Elements {Δ = Δ} (S.Lemma.ctx (Lemma.old L))
  (λ ρ → ρ ⊨ S.Lemma.ant (Lemma.old L) → ρ ⊨ S.Lemma.cons (Lemma.old L))
at-elements (restate (S.lemma Θ a b v) _ _ _) = tabulate Θ (entails⇒⊨ a b v)

------------------------------------------------------------------------
-- One definition per theorem

-- The three checks of theorem, together.
record Checks Θ (s : Statement Θ) (t : ForTerms Θ s Suppose) : Set (o ⊔ ℓ ⊔ e) where
  constructor checks
  field
    typed     : TypedS Θ s
    wellTyped : WellTyped (suppose {Θ} {s} t)
    wellUsed  : WellUsed (suppose {Θ} {s} t) typed wellTyped

pattern qed = checks refl refl refl

-- The theorem as a lemma, from its statement, proof and checks. The
-- proof should be an extended lambda: see
-- Categories.Internal.Proof.Named.
prove : ∀ Θ (s : Statement Θ) (t : ForTerms Θ s Suppose) → Checks Θ s t → Lemma
prove Θ s t c = theorem (suppose t) (Checks.typed c) (Checks.wellTyped c) (Checks.wellUsed c)
