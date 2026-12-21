{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Semantics of coherent and Heyting theories, part 1: everything that
-- needs only a regular extensive category (no Heyting subobjects).
--
-- A structure S interprets each formula φ : HFm sig fr n by compilation
-- into the internal language Categories.Internal.Formula, in the context
-- of n copies of the carrier (Xs (Carrier S) n). The fragment of φ picks
-- the target fragment of Formula through an evidence value ev : Ev fr:
-- nothing for coherent formulas, the Heyting subobjects for Heyting
-- ones. So coherent formulas are interpreted without HeytingSubobjects.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.Algebra.Pilot.Heyting.Semantics.Core
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; subst; subst₂; cong; cong₂)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Functor using (Functor)
import Categories.Morphism.Reasoning as MR

open import Categories.Internal.Logic regular extensive public
open import Categories.Internal.Formula regular extensive public
  using (Ctx; ∙; _▹_; _∋_; here; there; lookup; Tmᶠ; Fragment; coherent; heyting; ⟦_⟧ᶜ; wk; top; Env; _∘ᵉ_; ⟦_⟧ᵉ; idᵉ;
         ⟦_⟧ᵗ; _⟨_⟩ᵗ; ⟨⟩ᵗ-∘; env-∘; _≈ᵉ_; ≈ᵉ-refl; ≈ᵉ-sym; ≈ᵉ-trans; ∘ᵉ-cong; ∘ᵉ-assoc;
         ∘ᵉ-identity; ⟦⟧ᵉ-cong; Formula; Fmᴴ; _∈ᶠ_; _≐_; ⊤ᶠ; ⊥ᶠ; _∧ᶠ_; _∨ᶠ_; ∃ᶠ;
         _⇒ᶠ_; ∀ᶠ; ⟦_⟧ᶠ; _⊨_; sound; ⊨-resp; ρ⟪_⟫; ⟪⟫-holds; ⟦idᵉ∘ᵉ⟧ᵉ)
open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
open HFm using () renaming (rel to relₕ)

cartesian : Cartesian
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian public using (Term; ‵_; ‵!; _⊚_; ‵⟨_,_⟩; ⟦_⟧⟨_⟩)

open Category 𝒞 hiding (op)
open HomReasoning
open MR 𝒞
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⟨⟩-cong₂; ⁂∘⁂)
  renaming (_×_ to _×ᶜ_; η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique₂)
private
  variable
    Γ Δ X Y : Obj

------------------------------------------------------------------------
-- Special-cased finite powers for arities: X ^ 0 = ⊤, X ^ 1 = X, X ^ 2 = X ×ᶜ X

infixr 8 _^_

_^_ : Obj → ℕ → Obj
X ^ zero        = ⊤
X ^ suc zero    = X
X ^ suc (suc n) = X ×ᶜ (X ^ suc n)

tuple : ∀ {n} → Vec (Γ ⇒ X) n → Γ ⇒ (X ^ n)
tuple []           = !
tuple (x ∷ [])     = x
tuple (x ∷ y ∷ xs) = ⟨ x , tuple (y ∷ xs) ⟩

infix 4 _≈ᵥ_
_≈ᵥ_ : ∀ {n} → Vec (Γ ⇒ X) n → Vec (Γ ⇒ X) n → Set e
[]       ≈ᵥ []       = 𝟙
(x ∷ xs) ≈ᵥ (y ∷ ys) = (x ≈ y) × (xs ≈ᵥ ys)

tuple-cong : ∀ {n} {xs ys : Vec (Γ ⇒ X) n} → xs ≈ᵥ ys → tuple xs ≈ tuple ys
tuple-cong {xs = []}        {[]}        _       = Equiv.refl
tuple-cong {xs = _ ∷ []}    {_ ∷ []}    (p , _) = p
tuple-cong {xs = _ ∷ _ ∷ _} {_ ∷ _ ∷ _} (p , q) = ⟨⟩-cong₂ p (tuple-cong q)

tuple-cons : ∀ {n} (x : Γ ⇒ X) (xs : Vec (Γ ⇒ X) (suc n)) →
             tuple (x ∷ xs) ≈ ⟨ x , tuple xs ⟩
tuple-cons _ (_ ∷ _) = Equiv.refl

-- Functorial action on finite powers.
_^₁_ : X ⇒ Y → (n : ℕ) → (X ^ n) ⇒ (Y ^ n)
f ^₁ zero        = id
f ^₁ suc zero    = f
f ^₁ suc (suc n) = f ⁂ (f ^₁ suc n)

^₁-id : ∀ {X} (n : ℕ) → id {X} ^₁ n ≈ id
^₁-id zero          = Equiv.refl
^₁-id (suc zero)    = Equiv.refl
^₁-id (suc (suc n)) = ⟨⟩-cong₂ identityˡ ((^₁-id (suc n) ⟩∘⟨refl) ○ identityˡ) ○ ⟨⟩-η

^₁-∘ : ∀ {X Y Z} (n : ℕ) (f : Y ⇒ Z) (g : X ⇒ Y) →
       (f ∘ g) ^₁ n ≈ (f ^₁ n) ∘ (g ^₁ n)
^₁-∘ zero          _ _ = ⟺ identityˡ
^₁-∘ (suc zero)    _ _ = Equiv.refl
^₁-∘ (suc (suc n)) f g = ⟨⟩-cong₂ Equiv.refl (^₁-∘ (suc n) f g ⟩∘⟨refl) ○ ⟺ ⁂∘⁂

------------------------------------------------------------------------
-- Contexts of n copies of an object, and Vec environments

Xs : Obj → ℕ → Ctx
Xs X zero    = ∙
Xs X (suc n) = Xs X n ▹ X

-- de Bruijn index i (0 = innermost) as a variable of the context.
varᶠ : ∀ {n} → Fin n → Xs X n ∋ X
varᶠ zero    = here
varᶠ (suc i) = there (varᶠ i)

-- A Vec of elements is an environment: the head is the innermost variable.
toEnv : ∀ {n} → Vec (Δ ⇒ X) n → Env Δ (Xs X n)
toEnv []       = tt
toEnv (x ∷ xs) = toEnv xs , x

fromEnv : ∀ n → Env Δ (Xs X n) → Vec (Δ ⇒ X) n
fromEnv zero    _       = []
fromEnv (suc n) (ρ , x) = x ∷ fromEnv n ρ

toEnv-fromEnv : ∀ n (ρ : Env Δ (Xs X n)) → toEnv (fromEnv n ρ) ≡ ρ
toEnv-fromEnv zero    _       = refl
toEnv-fromEnv (suc n) (ρ , x) = cong (_, x) (toEnv-fromEnv n ρ)

------------------------------------------------------------------------
-- Terms for tuples and operation applications

tupleᵗ : ∀ {Γ k} → Vec (Tmᶠ Γ X) k → Tmᶠ Γ (X ^ k)
tupleᵗ []           = ‵! id
tupleᵗ (t ∷ [])     = t
tupleᵗ (t ∷ u ∷ ts) = ‵⟨ t , tupleᵗ (u ∷ ts) ⟩

-- A nullary operation is a global constant, so 0 is interpreted as
-- zero ∘ !, exactly as in the production records.
opᵗ : ∀ {Γ k} → (X ^ k) ⇒ X → Vec (Tmᶠ Γ X) k → Tmᶠ Γ X
opᵗ f []       = ‵! f
opᵗ f (t ∷ ts) = f ⊚ tupleᵗ (t ∷ ts)

-- Their interpretations.
⟨⟩ᵗˢ : ∀ {Γ k} → Vec (Tmᶠ Γ X) k → Env Δ Γ → Vec (Δ ⇒ X) k
⟨⟩ᵗˢ []       ρ = []
⟨⟩ᵗˢ (t ∷ ts) ρ = t ⟨ ρ ⟩ᵗ ∷ ⟨⟩ᵗˢ ts ρ

tupleᵗ-⟨⟩ : ∀ {Γ k} (ts : Vec (Tmᶠ Γ X) k) (ρ : Env Δ Γ) →
            tupleᵗ ts ⟨ ρ ⟩ᵗ ≈ tuple (⟨⟩ᵗˢ ts ρ)
tupleᵗ-⟨⟩ []           ρ = identityˡ
tupleᵗ-⟨⟩ (t ∷ [])     ρ = Equiv.refl
tupleᵗ-⟨⟩ (t ∷ u ∷ ts) ρ = ⟨⟩-cong₂ Equiv.refl (tupleᵗ-⟨⟩ (u ∷ ts) ρ)

opᵗ-⟨⟩ : ∀ {Γ k} (f : (X ^ k) ⇒ X) (ts : Vec (Tmᶠ Γ X) k) (ρ : Env Δ Γ) →
         opᵗ f ts ⟨ ρ ⟩ᵗ ≈ f ∘ tuple (⟨⟩ᵗˢ ts ρ)
opᵗ-⟨⟩ f []       ρ = Equiv.refl
opᵗ-⟨⟩ f (t ∷ ts) ρ = refl⟩∘⟨ tupleᵗ-⟨⟩ (t ∷ ts) ρ

------------------------------------------------------------------------
-- Structures and compilation into the internal language

record Struct (sig : HSignature) : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier : Obj
    op      : (o : Op sig) → (Carrier ^ opArity sig o) ⇒ Carrier
    rel     : (r : Rel sig) → Sub (Carrier ^ relArity sig r)

open Struct public using (Carrier; op)


------------------------------------------------------------------------
-- Evidence for a syntactic fragment, and the production fragment it
-- compiles to.

data Ev : HFrag → Set (o ⊔ ℓ ⊔ e) where
  cohᵉ : Ev coh
  heyᵉ : HeytingSubobjects → Ev hey

realize : ∀ {fr} → Ev fr → Fragment
realize cohᵉ     = coherent
realize (heyᵉ H) = heyting H

module _ {sig : HSignature} (S : Struct sig) where
  mutual
    termᶠ : ∀ {n} → HTerm sig n → Tmᶠ (Xs (Carrier S) n) (Carrier S)
    termᶠ (var i)    = ‵ varᶠ i
    termᶠ (app o ts) = opᵗ (op S o) (termsᶠ ts)

    termsᶠ : ∀ {n k} → Vec (HTerm sig n) k → Vec (Tmᶠ (Xs (Carrier S) n) (Carrier S)) k
    termsᶠ []       = []
    termsᶠ (t ∷ ts) = termᶠ t ∷ termsᶠ ts

  -- (φ is matched first, so that fmᶠ ev φ computes on a concrete φ
  -- whatever the evidence ev is, except at ⇒ and ∀.)
  fmᶠ′ : ∀ {fr n} → HFm sig fr n → (ev : Ev fr) → Formula (realize ev) (Xs (Carrier S) n)
  fmᶠ′ ⊤ₕ               ev = ⊤ᶠ
  fmᶠ′ ⊥ₕ               ev = ⊥ᶠ
  fmᶠ′ (φ ∧ₕ ψ)         ev = fmᶠ′ φ ev ∧ᶠ fmᶠ′ ψ ev
  fmᶠ′ (φ ∨ₕ ψ)         ev = fmᶠ′ φ ev ∨ᶠ fmᶠ′ ψ ev
  fmᶠ′ (∃ₕ φ)           ev = ∃ᶠ (Carrier S) (fmᶠ′ φ ev)
  fmᶠ′ (s ≐ₕ t)         ev = termᶠ s ≐ termᶠ t
  fmᶠ′ (relₕ r ts)      ev = tupleᵗ (termsᶠ ts) ∈ᶠ Struct.rel S r
  fmᶠ′ (φ ⇒ₕ ψ)         (heyᵉ H) = fmᶠ′ φ (heyᵉ H) ⇒ᶠ fmᶠ′ ψ (heyᵉ H)
  fmᶠ′ (∀ₕ φ)           (heyᵉ H) = ∀ᶠ (Carrier S) (fmᶠ′ φ (heyᵉ H))

  fmᶠ : ∀ {fr} (ev : Ev fr) {n} → HFm sig fr n → Formula (realize ev) (Xs (Carrier S) n)
  fmᶠ ev φ = fmᶠ′ φ ev

  -- The subobject a formula denotes.
  subᴴ : ∀ {fr} (ev : Ev fr) {n} → HFm sig fr n → Sub ⟦ Xs (Carrier S) n ⟧ᶜ
  subᴴ ev φ = ⟦ fmᶠ ev φ ⟧ᶠ

------------------------------------------------------------------------
-- Entailment of subobjects is Kripke–Joyal entailment (any fragment)

module _ {fr} {Γ : Ctx} where
  entails⇒⊨ : (φ ψ : Formula fr Γ) → ⟦ φ ⟧ᶠ ≤ₛ ⟦ ψ ⟧ᶠ →
              ∀ {Δ} (ρ : Env Δ Γ) → ρ ⊨ φ → ρ ⊨ ψ
  entails⇒⊨ φ ψ p ρ h = to (sound ψ ρ) (⊩-≤ p (from (sound φ ρ) h))

  ⊨⇒entails : (φ ψ : Formula fr Γ) → (∀ {Δ} (ρ : Env Δ Γ) → ρ ⊨ φ → ρ ⊨ ψ) →
              ⟦ φ ⟧ᶠ ≤ₛ ⟦ ψ ⟧ᶠ
  ⊨⇒entails φ ψ h = ⊩⇒≤ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}
    (⊩-resp-≈ (⟦idᵉ∘ᵉ⟧ᵉ Γ (ιₛ ⟦ φ ⟧ᶠ)) (from (sound ψ ρ⟪ φ ⟫) (h ρ⟪ φ ⟫ holds)))
    where
    holds : ρ⟪ φ ⟫ ⊨ φ
    holds = ⊨-resp φ (∘ᵉ-identity ρ⟪ φ ⟫) (⟪⟫-holds φ id)

------------------------------------------------------------------------
-- Pulling structures back along signature morphisms
--
-- Compilation commutes with translation on the nose: the formula of φ
-- in the pulled-back structure *is* the formula of mapFm σ φ.

pullStruct : ∀ {s₁ s₂} → HSignature⇒ s₁ s₂ → Struct s₂ → Struct s₁
pullStruct σ S = record
  { Carrier = Carrier S
  ; op      = λ o → subst (λ k → (Carrier S ^ k) ⇒ Carrier S) (mapOp-arity σ o) (op S (mapOp σ o))
  ; rel     = λ r → subst (λ k → Sub (Carrier S ^ k)) (mapRel-arity σ r) (Struct.rel S (mapRel σ r))
  }

module _ {s₁ s₂} (σ : HSignature⇒ s₁ s₂) (S : Struct s₂) where
  private
    P = pullStruct σ S
    C = Carrier S

    opᵗ-subst : ∀ {Γ k₁ k₂} (p : k₂ ≡ k₁) (m : (C ^ k₂) ⇒ C) (us : Vec (Tmᶠ Γ C) k₁) →
                opᵗ (subst (λ k → (C ^ k) ⇒ C) p m) us ≡ opᵗ m (subst (Vec (Tmᶠ Γ C)) (sym p) us)
    opᵗ-subst refl _ _ = refl

    relᵗ-subst : ∀ {fr Γ k₁ k₂} (p : k₂ ≡ k₁) (R : Sub (C ^ k₂)) (us : Vec (Tmᶠ Γ C) k₁) →
                 _≡_ {A = Formula fr Γ} (tupleᵗ us ∈ᶠ subst (λ k → Sub (C ^ k)) p R)
                                        (tupleᵗ (subst (Vec (Tmᶠ Γ C)) (sym p) us) ∈ᶠ R)
    relᵗ-subst refl _ _ = refl

    termsᶠ-subst : ∀ {n k₁ k₂} (p : k₁ ≡ k₂) (ts : Vec (HTerm s₂ n) k₁) →
                   termsᶠ S (subst (Vec (HTerm s₂ n)) p ts) ≡ subst (Vec _) p (termsᶠ S ts)
    termsᶠ-subst refl _ = refl

  mutual
    termᶠ-pull : ∀ {n} (t : HTerm s₁ n) → termᶠ P t ≡ termᶠ S (mapTerm σ t)
    termᶠ-pull (var i)    = refl
    termᶠ-pull (app o ts) =
      trans (opᵗ-subst p (op S (mapOp σ o)) (termsᶠ P ts))
        (trans (cong (λ us → opᵗ (op S (mapOp σ o)) (subst (Vec _) (sym p) us)) (termsᶠ-pull ts))
               (cong (opᵗ (op S (mapOp σ o))) (sym (termsᶠ-subst (sym p) (mapTerms σ ts)))))
      where p = mapOp-arity σ o

    termsᶠ-pull : ∀ {n k} (ts : Vec (HTerm s₁ n) k) → termsᶠ P ts ≡ termsᶠ S (mapTerms σ ts)
    termsᶠ-pull []       = refl
    termsᶠ-pull (t ∷ ts) = cong₂ _∷_ (termᶠ-pull t) (termsᶠ-pull ts)

  fmᶠ-pull : ∀ {fr} (ev : Ev fr) {n} (φ : HFm s₁ fr n) → fmᶠ P ev φ ≡ fmᶠ S ev (mapFm σ φ)
  fmᶠ-pull ev ⊤ₕ          = refl
  fmᶠ-pull ev ⊥ₕ          = refl
  fmᶠ-pull ev (φ ∧ₕ ψ)    = cong₂ _∧ᶠ_ (fmᶠ-pull ev φ) (fmᶠ-pull ev ψ)
  fmᶠ-pull ev (φ ∨ₕ ψ)    = cong₂ _∨ᶠ_ (fmᶠ-pull ev φ) (fmᶠ-pull ev ψ)
  fmᶠ-pull ev (∃ₕ φ)      = cong (∃ᶠ C) (fmᶠ-pull ev φ)
  fmᶠ-pull ev (s ≐ₕ t)    = cong₂ _≐_ (termᶠ-pull s) (termᶠ-pull t)
  fmᶠ-pull ev (relₕ r ts) =
    trans (relᵗ-subst q R (termsᶠ P ts))
      (trans (cong (λ us → tupleᵗ (subst (Vec _) (sym q) us) ∈ᶠ R) (termsᶠ-pull ts))
             (cong (λ us → tupleᵗ us ∈ᶠ R) (sym (termsᶠ-subst (sym q) (mapTerms σ ts)))))
    where
    q = mapRel-arity σ r
    R = Struct.rel S (mapRel σ r)
  fmᶠ-pull (heyᵉ H) (φ ⇒ₕ ψ) = cong₂ _⇒ᶠ_ (fmᶠ-pull (heyᵉ H) φ) (fmᶠ-pull (heyᵉ H) ψ)
  fmᶠ-pull (heyᵉ H) (∀ₕ φ)   = cong (∀ᶠ C) (fmᶠ-pull (heyᵉ H) φ)

  subᴴ-pull : ∀ {fr} (ev : Ev fr) {n} (φ : HFm s₁ fr n) → subᴴ P ev φ ≡ subᴴ S ev (mapFm σ φ)
  subᴴ-pull ev φ = cong ⟦_⟧ᶠ (fmᶠ-pull ev φ)
