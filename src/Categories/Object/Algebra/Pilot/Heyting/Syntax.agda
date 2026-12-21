{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntax of first-order intuitionistic (Heyting) theories:
-- signatures (operations and relations with finite arities), terms
-- with Vec-indexed arguments, Heyting formulas, sequent theories,
-- and theory morphisms.
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Heyting.Syntax where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

------------------------------------------------------------------------
-- Signatures

record HSignature : Set₁ where
  field
    Op      : Set
    opArity : Op → ℕ
    Rel     : Set
    relArity : Rel → ℕ

open HSignature public

------------------------------------------------------------------------
-- Terms (with Vec-indexed argument lists for structural computation)

data HTerm (sig : HSignature) (n : ℕ) : Set where
  var : Fin n → HTerm sig n
  app : (o : Op sig) → Vec (HTerm sig n) (opArity sig o) → HTerm sig n

------------------------------------------------------------------------
-- Heyting formulas

infix  5 _≐ₕ_
infixr 4.5 _∧ₕ_
infixr 4 _∨ₕ_
infixr 3.8 _⇒ₕ_
infix  3.8 ¬ₕ_
infix  3.7 _⇔ₕ_

data HFm (sig : HSignature) : ℕ → Set where
  ⊤ₕ   : ∀ {n} → HFm sig n
  ⊥ₕ   : ∀ {n} → HFm sig n
  _∧ₕ_ : ∀ {n} → HFm sig n → HFm sig n → HFm sig n
  _∨ₕ_ : ∀ {n} → HFm sig n → HFm sig n → HFm sig n
  _⇒ₕ_ : ∀ {n} → HFm sig n → HFm sig n → HFm sig n
  ∃ₕ   : ∀ {n} → HFm sig (suc n) → HFm sig n
  ∀ₕ   : ∀ {n} → HFm sig (suc n) → HFm sig n
  _≐ₕ_ : ∀ {n} → HTerm sig n → HTerm sig n → HFm sig n
  rel  : ∀ {n} (r : Rel sig) → Vec (HTerm sig n) (relArity sig r) → HFm sig n

¬ₕ_ : ∀ {sig n} → HFm sig n → HFm sig n
¬ₕ φ = φ ⇒ₕ ⊥ₕ

_⇔ₕ_ : ∀ {sig n} → HFm sig n → HFm sig n → HFm sig n
φ ⇔ₕ ψ = (φ ⇒ₕ ψ) ∧ₕ (ψ ⇒ₕ φ)

------------------------------------------------------------------------
-- Heyting theories (sets of sequents ant ⊢ cons in a finite context)

record HTheory : Set₁ where
  field
    sig  : HSignature
    Ax   : Set
    ctx  : Ax → ℕ
    ant  : (a : Ax) → HFm sig (ctx a)
    cons : (a : Ax) → HFm sig (ctx a)

open HTheory public

------------------------------------------------------------------------
-- Signature morphisms and syntactic translation

record HSignature⇒ (s₁ s₂ : HSignature) : Set where
  field
    mapOp        : Op s₁ → Op s₂
    mapOp-arity  : ∀ o → opArity s₂ (mapOp o) ≡ opArity s₁ o
    mapRel       : Rel s₁ → Rel s₂
    mapRel-arity : ∀ r → relArity s₂ (mapRel r) ≡ relArity s₁ r

open HSignature⇒ public

mutual
  mapTerm : ∀ {s₁ s₂ n} → HSignature⇒ s₁ s₂ → HTerm s₁ n → HTerm s₂ n
  mapTerm f (var i)    = var i
  mapTerm f (app o ts) =
    app (mapOp f o) (subst (Vec (HTerm _ _)) (sym (mapOp-arity f o)) (mapTerms f ts))

  mapTerms : ∀ {s₁ s₂ n k} → HSignature⇒ s₁ s₂ → Vec (HTerm s₁ n) k → Vec (HTerm s₂ n) k
  mapTerms f []       = []
  mapTerms f (t ∷ ts) = mapTerm f t ∷ mapTerms f ts

mapFm : ∀ {s₁ s₂ n} → HSignature⇒ s₁ s₂ → HFm s₁ n → HFm s₂ n
mapFm f ⊤ₕ          = ⊤ₕ
mapFm f ⊥ₕ          = ⊥ₕ
mapFm f (φ ∧ₕ ψ)    = mapFm f φ ∧ₕ mapFm f ψ
mapFm f (φ ∨ₕ ψ)    = mapFm f φ ∨ₕ mapFm f ψ
mapFm f (φ ⇒ₕ ψ)    = mapFm f φ ⇒ₕ mapFm f ψ
mapFm f (∃ₕ φ)      = ∃ₕ (mapFm f φ)
mapFm f (∀ₕ φ)      = ∀ₕ (mapFm f φ)
mapFm f (s ≐ₕ t)    = mapTerm f s ≐ₕ mapTerm f t
mapFm f (rel r ts)  =
  rel (mapRel f r) (subst (Vec (HTerm _ _)) (sym (mapRel-arity f r)) (mapTerms f ts))

------------------------------------------------------------------------
-- Syntactic entailment and theory morphisms

infix 3 _⊢ₕ_⇒_

data _⊢ₕ_⇒_ (T : HTheory) : ∀ {n} → HFm (sig T) n → HFm (sig T) n → Set where
  ax      : (a : Ax T) → T ⊢ₕ ant T a ⇒ cons T a
  h-refl  : ∀ {n} {φ : HFm (sig T) n} → T ⊢ₕ φ ⇒ φ
  h-trans : ∀ {n} {φ ψ χ : HFm (sig T) n} → T ⊢ₕ φ ⇒ ψ → T ⊢ₕ ψ ⇒ χ → T ⊢ₕ φ ⇒ χ

record HTheory⇒ (T₁ T₂ : HTheory) : Set where
  field
    sig⇒  : HSignature⇒ (sig T₁) (sig T₂)
    mapAx : (a : Ax T₁) → T₂ ⊢ₕ mapFm sig⇒ (ant T₁ a) ⇒ mapFm sig⇒ (cons T₁ a)

  open HSignature⇒ sig⇒ public

open HTheory⇒ public
