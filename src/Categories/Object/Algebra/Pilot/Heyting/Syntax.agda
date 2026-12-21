{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Syntax of first-order coherent and intuitionistic (Heyting) theories:
-- signatures (operations and relations with finite arities), terms
-- with Vec-indexed arguments, Heyting formulas, sequent theories,
-- and signature morphisms with their syntactic translation.
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Heyting.Syntax where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Base using (List; []; _∷_)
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
-- Formulas, indexed by the fragment they live in. A coherent formula
-- uses ⊤ ⊥ ∧ ∨ ∃ and equality and relation atoms; a Heyting formula may
-- also use ⇒ (hence ¬ and ⇔) and ∀.

data HFrag : Set where
  coh hey : HFrag

infix  5 _≐ₕ_
infixr 4.5 _∧ₕ_
infixr 4 _∨ₕ_
infixr 3.8 _⇒ₕ_
infix  3.8 ¬ₕ_
infix  3.7 _⇔ₕ_

data HFm (sig : HSignature) : HFrag → ℕ → Set where
  ⊤ₕ   : ∀ {fr n} → HFm sig fr n
  ⊥ₕ   : ∀ {fr n} → HFm sig fr n
  _∧ₕ_ : ∀ {fr n} → HFm sig fr n → HFm sig fr n → HFm sig fr n
  _∨ₕ_ : ∀ {fr n} → HFm sig fr n → HFm sig fr n → HFm sig fr n
  ∃ₕ   : ∀ {fr n} → HFm sig fr (suc n) → HFm sig fr n
  _≐ₕ_ : ∀ {fr n} → HTerm sig n → HTerm sig n → HFm sig fr n
  rel  : ∀ {fr n} (r : Rel sig) → Vec (HTerm sig n) (relArity sig r) → HFm sig fr n
  _⇒ₕ_ : ∀ {n} → HFm sig hey n → HFm sig hey n → HFm sig hey n
  ∀ₕ   : ∀ {n} → HFm sig hey (suc n) → HFm sig hey n

¬ₕ_ : ∀ {sig n} → HFm sig hey n → HFm sig hey n
¬ₕ φ = φ ⇒ₕ ⊥ₕ

_⇔ₕ_ : ∀ {sig n} → HFm sig hey n → HFm sig hey n → HFm sig hey n
φ ⇔ₕ ψ = (φ ⇒ₕ ψ) ∧ₕ (ψ ⇒ₕ φ)

-- Every coherent formula is a Heyting formula.
coh→hey : ∀ {sig n} → HFm sig coh n → HFm sig hey n
coh→hey ⊤ₕ         = ⊤ₕ
coh→hey ⊥ₕ         = ⊥ₕ
coh→hey (φ ∧ₕ ψ)   = coh→hey φ ∧ₕ coh→hey ψ
coh→hey (φ ∨ₕ ψ)   = coh→hey φ ∨ₕ coh→hey ψ
coh→hey (∃ₕ φ)     = ∃ₕ (coh→hey φ)
coh→hey (s ≐ₕ t)   = s ≐ₕ t
coh→hey (rel r ts) = rel r ts

------------------------------------------------------------------------
-- Theories (sets of sequents ant ⊢ cons in a finite context), in a fragment

record HTheory (fr : HFrag) : Set₁ where
  field
    sig  : HSignature
    Ax   : Set
    ctx  : Ax → ℕ
    ant  : (a : Ax) → HFm sig fr (ctx a)
    cons : (a : Ax) → HFm sig fr (ctx a)

open HTheory public

-- A coherent theory is a Heyting theory.
coh→heyT : HTheory coh → HTheory hey
coh→heyT T = record
  { sig  = sig T
  ; Ax   = Ax T
  ; ctx  = ctx T
  ; ant  = λ a → coh→hey (ant T a)
  ; cons = λ a → coh→hey (cons T a)
  }

------------------------------------------------------------------------
-- Coherent theories with negative hypotheses. A sequent is
--     ant ∧ ¬ n₁ ∧ … ∧ ¬ nₖ ⊢ cons
-- with ant, nᵢ, cons coherent. Negation is read stage-wise (Kripke), as
-- refutation, so models need no Heyting subobjects. Production's
-- ordered fields are such a theory: tightness has ¬(x < y) hypotheses.

record NTheory : Set₁ where
  field
    sigⁿ  : HSignature
    Axⁿ   : Set
    ctxⁿ  : Axⁿ → ℕ
    antⁿ  : (a : Axⁿ) → HFm sigⁿ coh (ctxⁿ a)
    negⁿ  : (a : Axⁿ) → List (HFm sigⁿ coh (ctxⁿ a))
    consⁿ : (a : Axⁿ) → HFm sigⁿ coh (ctxⁿ a)

open NTheory public

-- A coherent theory is one without negative hypotheses.
coh→N : HTheory coh → NTheory
coh→N T = record
  { sigⁿ  = sig T
  ; Axⁿ   = Ax T
  ; ctxⁿ  = ctx T
  ; antⁿ  = ant T
  ; negⁿ  = λ _ → []
  ; consⁿ = cons T
  }

-- The Heyting reading: ¬ n₁ ∧ (… ∧ (¬ nₖ ∧ ant)) ⊢ cons. With no negative
-- hypotheses the antecedent is exactly coh→hey ant.
negs→hey : ∀ {sig n} → HFm sig hey n → List (HFm sig coh n) → HFm sig hey n
negs→hey a []       = a
negs→hey a (χ ∷ xs) = (¬ₕ coh→hey χ) ∧ₕ negs→hey a xs

N→heyT : NTheory → HTheory hey
N→heyT T = record
  { sig  = sigⁿ T
  ; Ax   = Axⁿ T
  ; ctx  = ctxⁿ T
  ; ant  = λ a → negs→hey (coh→hey (antⁿ T a)) (negⁿ T a)
  ; cons = λ a → coh→hey (consⁿ T a)
  }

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

mapFm : ∀ {s₁ s₂ fr n} → HSignature⇒ s₁ s₂ → HFm s₁ fr n → HFm s₂ fr n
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

-- Theory morphisms are semantic (Semantics._⇛_): a signature morphism
-- under which every model of the target satisfies the translated axioms.
