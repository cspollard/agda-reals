{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Semantics of coherent and Heyting theories in a regular extensive
-- category: models, homomorphisms, the category of models, semantic
-- theory morphisms, and the forgetful functor. Part 2, over Semantics.Core.
--
-- The module is parameterised by an evidence value ev : Ev fr for the
-- fragment fr of the theories it treats: `cohᵉ` (nothing) for coherent
-- theories, `heyᵉ H` (Heyting subobjects) for Heyting ones. A structure
-- S interprets φ : HFm sig fr n as the formula fmᶠ S ev φ of
-- Categories.Internal.Formula; its subobject ⟦ φ ⟧ₕ S, its Kripke–Joyal
-- reading S [ env ]⊨ₕ φ and the soundness theorem soundₕ are those of
-- Internal.Formula (⟦_⟧ᶠ, _⊨_, sound): nothing is re-proved.
--
-- Arities of operations and relations use finite powers special-cased
-- at 0, 1, 2 (X ^ 0 = ⊤, X ^ 1 = X, X ^ 2 = X × X).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Object.Algebra.Pilot.Heyting.Syntax using (HFrag; HFm; HTheory)
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core

module Categories.Object.Algebra.Pilot.Heyting.Semantics
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (fr : HFrag) (ev : Core.Ev regular extensive fr) where

open import Level using (_⊔_)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; subst; subst₂; cong; cong₂)

open import Categories.Functor using (Functor)
open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
open Core regular extensive public
open Category 𝒞 hiding (op)
open HomReasoning
open Equivalence using (to; from)
import Categories.Morphism.Reasoning as MR
open MR 𝒞

private
  variable
    Γ Δ X Y : Obj

-- The subobject a formula denotes, and its Kripke–Joyal reading at a
-- Vec of generalised elements (head = de Bruijn index 0).
⟦_⟧ₕ : ∀ {sig n} → HFm sig fr n → (S : Struct sig) → Sub ⟦ Xs (Carrier S) n ⟧ᶜ
⟦ φ ⟧ₕ S = subᴴ S ev φ

infix 3.5 _[_]⊨ₕ_
_[_]⊨ₕ_ : ∀ {sig n} (S : Struct sig) → Vec (Δ ⇒ Carrier S) n → (φ : HFm sig fr n) → Set _
S [ env ]⊨ₕ φ = toEnv env ⊨ fmᶠ S ev φ

-- Soundness is Internal.Formula's.
soundₕ : ∀ {sig n} (S : Struct sig) (φ : HFm sig fr n) (env : Vec (Δ ⇒ Carrier S) n) →
         ⟦ toEnv env ⟧ᵉ ⊩ ⟦ φ ⟧ₕ S ⇔ (S [ env ]⊨ₕ φ)
soundₕ S φ env = sound (fmᶠ S ev φ) (toEnv env)

Kripke : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig fr n) → Set _
Kripke S φ ψ = ∀ {Δ} (env : Vec (Δ ⇒ Carrier S) _) → S [ env ]⊨ₕ φ → S [ env ]⊨ₕ ψ

entails⇒Kripke : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig fr n) →
                 ⟦ φ ⟧ₕ S ≤ₛ ⟦ ψ ⟧ₕ S → Kripke S φ ψ
entails⇒Kripke S φ ψ p env = entails⇒⊨ (fmᶠ S ev φ) (fmᶠ S ev ψ) p (toEnv env)

Kripke⇒entails : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig fr n) →
                 Kripke S φ ψ → ⟦ φ ⟧ₕ S ≤ₛ ⟦ ψ ⟧ₕ S
Kripke⇒entails {n = n} S φ ψ h = ⊨⇒entails (fmᶠ S ev φ) (fmᶠ S ev ψ) λ ρ p →
  subst (_⊨ fmᶠ S ev ψ) (toEnv-fromEnv n ρ)
    (h (fromEnv n ρ) (subst (_⊨ fmᶠ S ev φ) (sym (toEnv-fromEnv n ρ)) p))

------------------------------------------------------------------------
-- Models, homomorphisms, and the category of models

record Model (T : HTheory fr) : Set (o ⊔ ℓ ⊔ e) where
  field
    struct    : Struct (sig T)
    satisfies : (a : Ax T) → ⟦ ant T a ⟧ₕ struct ≤ₛ ⟦ cons T a ⟧ₕ struct


  satisfiesₖ : (a : Ax T) → Kripke struct (ant T a) (cons T a)
  satisfiesₖ a = entails⇒Kripke struct (ant T a) (cons T a) (satisfies a)

open Model public

fromKripke : ∀ {T} (S : Struct (sig T)) → ((a : Ax T) → Kripke S (ant T a) (cons T a)) → Model T
fromKripke {T} S h = record
  { struct    = S
  ; satisfies = λ a → Kripke⇒entails S (ant T a) (cons T a) (h a)
  }

record Model⇒ {T : HTheory fr} (M N : Model T) : Set (ℓ ⊔ e) where
  field
    arr           : Carrier (struct M) ⇒ Carrier (struct N)
    preserves-op  : ∀ (o : Op (sig T)) →
                    arr ∘ op (struct M) o ≈ op (struct N) o ∘ (arr ^₁ opArity (sig T) o)
    preserves-rel : ∀ (r : Rel (sig T)) →
                    Struct.rel (struct M) r ≤ₛ (arr ^₁ relArity (sig T) r) ^* Struct.rel (struct N) r

open Model⇒ public

id⇒ : ∀ {T} {M : Model T} → Model⇒ M M
id⇒ {T} {M} = record
  { arr           = id
  ; preserves-op  = λ o → identityˡ ○ ⟺ (refl⟩∘⟨ ^₁-id (opArity (sig T) o) ○ identityʳ)
  ; preserves-rel = λ r →
      let R = Struct.rel (struct M) r
          k = relArity (sig T) r
      in ⊩⇒≤ {φ = R} {(id ^₁ k) ^* R}
           (from (⊩-^* (id ^₁ k) {R})
             (⊩-resp-≈ (⟺ ((^₁-id k ⟩∘⟨refl) ○ identityˡ)) (⊩-ι R)))
  }

_∘⇒_ : ∀ {T} {M N P : Model T} → Model⇒ N P → Model⇒ M N → Model⇒ M P
_∘⇒_ {T} {M} {N} {P} f g = record
  { arr           = arr f ∘ arr g
  ; preserves-op  = λ o →
      pullʳ (preserves-op g o)
      ○ pullˡ (preserves-op f o)
      ○ assoc
      ○ refl⟩∘⟨ ⟺ (^₁-∘ (opArity (sig T) o) (arr f) (arr g))
  ; preserves-rel = λ r →
      let k  = relArity (sig T) r
          Rₘ = Struct.rel (struct M) r
          Rₙ = Struct.rel (struct N) r
          Rₚ = Struct.rel (struct P) r
          fk = arr f ^₁ k
          gk = arr g ^₁ k
      in ⊩⇒≤ {φ = Rₘ} {((arr f ∘ arr g) ^₁ k) ^* Rₚ}
           (from (⊩-^* ((arr f ∘ arr g) ^₁ k) {Rₚ})
             (⊩-resp-≈ (sym-assoc ○ (⟺ (^₁-∘ k (arr f) (arr g)) ⟩∘⟨refl))
               (to (⊩-^* fk {Rₚ})
                 (⊩-≤ (preserves-rel f r)
                   (to (⊩-^* gk {Rₙ}) (⊩-≤ (preserves-rel g r) (⊩-ι Rₘ)))))))
  }

Models : HTheory fr → Category (o ⊔ ℓ ⊔ e) (ℓ ⊔ e) e
Models T = record
  { Obj       = Model T
  ; _⇒_       = Model⇒
  ; _≈_       = λ f g → arr f ≈ arr g
  ; id        = id⇒
  ; _∘_       = _∘⇒_
  ; assoc     = assoc
  ; sym-assoc = sym-assoc
  ; identityˡ = identityˡ
  ; identityʳ = identityʳ
  ; identity² = identity²
  ; equiv     = record { refl = Equiv.refl ; sym = Equiv.sym ; trans = Equiv.trans }
  ; ∘-resp-≈  = ∘-resp-≈
  }

------------------------------------------------------------------------
-- Semantic theory morphisms and the forgetful functor
--
-- A morphism T₁ ⇛ T₂ translates the signature so that every model of T₂
-- (in this category) satisfies the translated axioms of T₁. This is the
-- semantic notion: no proof calculus is fixed, so derived axioms (not
-- just axioms of T₂ restated) are allowed, proved in the internal logic.

infix 4 _⇛_
record _⇛_ (T₁ T₂ : HTheory fr) : Set (o ⊔ ℓ ⊔ e) where
  field
    sig⇒  : HSignature⇒ (sig T₁) (sig T₂)
    valid : (M : Model T₂) (a : Ax T₁) →
            ⟦ mapFm sig⇒ (ant T₁ a) ⟧ₕ (struct M) ≤ₛ ⟦ mapFm sig⇒ (cons T₁ a) ⟧ₕ (struct M)

open _⇛_ public

-- Build a theory morphism from Kripke–Joyal proofs of the translated axioms.
mk⇛ : ∀ {T₁ T₂} (σ : HSignature⇒ (sig T₁) (sig T₂)) →
      ((M : Model T₂) (a : Ax T₁) →
        Kripke (struct M) (mapFm σ (ant T₁ a)) (mapFm σ (cons T₁ a))) →
      T₁ ⇛ T₂
mk⇛ {T₁} σ h = record
  { sig⇒  = σ
  ; valid = λ M a → Kripke⇒entails (struct M) (mapFm σ (ant T₁ a)) (mapFm σ (cons T₁ a)) (h M a)
  }

forget : ∀ {T₁ T₂} → T₁ ⇛ T₂ → Functor (Models T₂) (Models T₁)
forget {T₁} {T₂} φ = record
  { F₀ = λ M → record
      { struct    = pullStruct (sig⇒ φ) (struct M)
      ; satisfies = λ a → subst₂ _≤ₛ_
          (sym (subᴴ-pull (sig⇒ φ) (struct M) ev (ant T₁ a)))
          (sym (subᴴ-pull (sig⇒ φ) (struct M) ev (cons T₁ a)))
          (valid φ M a)
      }
  ; F₁ = λ f → record
      { arr           = arr f
      ; preserves-op  = λ o → op-resp (mapOp-arity (sig⇒ φ) o) (arr f) (preserves-op f (mapOp (sig⇒ φ) o))
      ; preserves-rel = λ r → rel-resp (mapRel-arity (sig⇒ φ) r) (arr f) (preserves-rel f (mapRel (sig⇒ φ) r))
      }
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ p → p
  }
  where
  op-resp : ∀ {X Y k₁ k₂} (p : k₂ ≡ k₁) (f : X ⇒ Y) {m : (X ^ k₂) ⇒ X} {m′ : (Y ^ k₂) ⇒ Y} →
            f ∘ m ≈ m′ ∘ (f ^₁ k₂) →
            f ∘ subst (λ k → (X ^ k) ⇒ X) p m ≈ subst (λ k → (Y ^ k) ⇒ Y) p m′ ∘ (f ^₁ k₁)
  op-resp refl _ h = h

  rel-resp : ∀ {X Y k₁ k₂} (p : k₂ ≡ k₁) (f : X ⇒ Y) {R : Sub (X ^ k₂)} {R′ : Sub (Y ^ k₂)} →
             R ≤ₛ (f ^₁ k₂) ^* R′ →
             subst (λ k → Sub (X ^ k)) p R ≤ₛ (f ^₁ k₁) ^* subst (λ k → Sub (Y ^ k)) p R′
  rel-resp refl _ h = h
