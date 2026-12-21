{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Examples of Heyting theories:
--   * CommRingT      — commutative rings (equational, no relations): a
--                      coherent theory
--   * CommRingT⁺     — CommRingT plus the derivable axiom distribʳ
--   * OrderedFieldN — ordered fields as a coherent theory with negative
--                      hypotheses (only ≤-antisymmetry has any), matching
--                      Categories.Object.OrderedField axiom-for-axiom
--   * OrderedFieldT  — its Heyting reading, N→heyT OrderedFieldN
--   * CommRingT⇛OrderedFieldT — semantic theory morphism inducing the
--                      forgetful functor OrderedFieldT-models → CommRingT-models
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Heyting.Examples where

open import Data.Empty using (⊥)
open import Level using (Level)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Data.List.Base using (List) renaming ([] to []ˡ; _∷_ to _∷ˡ_)
open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Functor using (Functor; _∘F_)
open import Categories.Internal.Subobject.Heyting as HSub using ()

open import Categories.Object.Algebra.Pilot.Heyting.Syntax
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
import Categories.Object.Algebra.Pilot.Heyting.Semantics as Sem
import Categories.Object.Algebra.Pilot.Heyting.Embedding as Emb
import Categories.Object.Algebra.Pilot.Heyting.Negative as Neg
import Categories.Object.Algebra.Pilot.Heyting.Negative.Heyting as NegH
open import Categories.Object.Algebra.Pilot.Heyting.HeytingFunctor
import Categories.Object.Algebra.Pilot.Heyting.Functorial as Functorial

------------------------------------------------------------------------
-- Small helpers for writing de Bruijn terms concisely

private
  v0 : ∀ {sig n} → HTerm sig (suc n)
  v0 = var zero

  v1 : ∀ {sig n} → HTerm sig (suc (suc n))
  v1 = var (suc zero)

  v2 : ∀ {sig n} → HTerm sig (suc (suc (suc n)))
  v2 = var (suc (suc zero))

------------------------------------------------------------------------
-- 1. CommRingT

data CommRingOp : Set where
  r-add  : CommRingOp
  r-zero : CommRingOp
  r-neg  : CommRingOp
  r-mul  : CommRingOp
  r-one  : CommRingOp

commRingArity : CommRingOp → ℕ
commRingArity r-add  = 2
commRingArity r-zero = 0
commRingArity r-neg  = 1
commRingArity r-mul  = 2
commRingArity r-one  = 0

CommRingSig : HSignature
CommRingSig = record
  { Op       = CommRingOp
  ; opArity  = commRingArity
  ; Rel      = ⊥
  ; relArity = λ ()
  }

private
  infixl 7 _·ᵣ_
  infixl 6 _+ᵣ_
  infix  8 -ᵣ_

  _+ᵣ_ : ∀ {n} → HTerm CommRingSig n → HTerm CommRingSig n → HTerm CommRingSig n
  x +ᵣ y = app r-add (x ∷ y ∷ [])

  _·ᵣ_ : ∀ {n} → HTerm CommRingSig n → HTerm CommRingSig n → HTerm CommRingSig n
  x ·ᵣ y = app r-mul (x ∷ y ∷ [])

  -ᵣ_ : ∀ {n} → HTerm CommRingSig n → HTerm CommRingSig n
  -ᵣ x = app r-neg (x ∷ [])

  0ᵣ 1ᵣ : ∀ {n} → HTerm CommRingSig n
  0ᵣ = app r-zero []
  1ᵣ = app r-one []

data CommRingAx : Set where
  r-+-assoc     : CommRingAx
  r-+-identityˡ : CommRingAx
  r-+-identityʳ : CommRingAx
  r-inverseˡ    : CommRingAx
  r-inverseʳ    : CommRingAx
  r-+-comm      : CommRingAx
  r-·-assoc     : CommRingAx
  r-·-identityˡ : CommRingAx
  r-·-identityʳ : CommRingAx
  r-·-comm      : CommRingAx
  r-distribˡ    : CommRingAx

CommRingT : HTheory coh
CommRingT = record
  { sig  = CommRingSig
  ; Ax   = CommRingAx
  ; ctx  = λ where
      r-+-assoc     → 3
      r-+-identityˡ → 1
      r-+-identityʳ → 1
      r-inverseˡ    → 1
      r-inverseʳ    → 1
      r-+-comm      → 2
      r-·-assoc     → 3
      r-·-identityˡ → 1
      r-·-identityʳ → 1
      r-·-comm      → 2
      r-distribˡ    → 3
  ; ant  = λ _ → ⊤ₕ
  ; cons = λ where
      r-+-assoc     → (v0 +ᵣ v1) +ᵣ v2 ≐ₕ v0 +ᵣ (v1 +ᵣ v2)
      r-+-identityˡ → 0ᵣ +ᵣ v0 ≐ₕ v0
      r-+-identityʳ → v0 +ᵣ 0ᵣ ≐ₕ v0
      r-inverseˡ    → (-ᵣ v0) +ᵣ v0 ≐ₕ 0ᵣ
      r-inverseʳ    → v0 +ᵣ (-ᵣ v0) ≐ₕ 0ᵣ
      r-+-comm      → v0 +ᵣ v1 ≐ₕ v1 +ᵣ v0
      r-·-assoc     → (v0 ·ᵣ v1) ·ᵣ v2 ≐ₕ v0 ·ᵣ (v1 ·ᵣ v2)
      r-·-identityˡ → 1ᵣ ·ᵣ v0 ≐ₕ v0
      r-·-identityʳ → v0 ·ᵣ 1ᵣ ≐ₕ v0
      r-·-comm      → v0 ·ᵣ v1 ≐ₕ v1 ·ᵣ v0
      r-distribˡ    → v0 ·ᵣ (v1 +ᵣ v2) ≐ₕ (v0 ·ᵣ v1) +ᵣ (v0 ·ᵣ v2)
  }

------------------------------------------------------------------------
-- 1⁺. CommRingT⁺: CommRingT plus the (derivable) axiom distribʳ, used to
-- exercise a theory morphism whose translated axiom is not an axiom of
-- the target (Wrappers.CommRingT⁺⇛OrderedFieldT).

data CommRingAx⁺ : Set where
  base       : CommRingAx → CommRingAx⁺
  r-distribʳ : CommRingAx⁺

CommRingT⁺ : HTheory coh
CommRingT⁺ = record
  { sig  = CommRingSig
  ; Ax   = CommRingAx⁺
  ; ctx  = λ where
      (base a)   → ctx CommRingT a
      r-distribʳ → 3
  ; ant  = λ where
      (base a)   → ant CommRingT a
      r-distribʳ → ⊤ₕ
  ; cons = λ where
      (base a)   → cons CommRingT a
      r-distribʳ → (v1 +ᵣ v2) ·ᵣ v0 ≐ₕ (v1 ·ᵣ v0) +ᵣ (v2 ·ᵣ v0)
  }

------------------------------------------------------------------------
-- 2. OrderedFieldT (matching Categories.Object.OrderedField 1-to-1)

data OrderedFieldRel : Set where
  f-lt : OrderedFieldRel

OrderedFieldSig : HSignature
OrderedFieldSig = record
  { Op       = CommRingOp
  ; opArity  = commRingArity
  ; Rel      = OrderedFieldRel
  ; relArity = λ where
      f-lt → 2
  }

private
  infixl 7 _·ᶠ_
  infixl 6 _+ᶠ_
  infix  8 -ᶠ_
  infix  5 _<ᶠ_

  _+ᶠ_ : ∀ {n} → HTerm OrderedFieldSig n → HTerm OrderedFieldSig n → HTerm OrderedFieldSig n
  x +ᶠ y = app r-add (x ∷ y ∷ [])

  _·ᶠ_ : ∀ {n} → HTerm OrderedFieldSig n → HTerm OrderedFieldSig n → HTerm OrderedFieldSig n
  x ·ᶠ y = app r-mul (x ∷ y ∷ [])

  -ᶠ_ : ∀ {n} → HTerm OrderedFieldSig n → HTerm OrderedFieldSig n
  -ᶠ x = app r-neg (x ∷ [])

  0ᶠ 1ᶠ : ∀ {n} → HTerm OrderedFieldSig n
  0ᶠ = app r-zero []
  1ᶠ = app r-one []

  _<ᶠ_ : ∀ {fr n} → HTerm OrderedFieldSig n → HTerm OrderedFieldSig n → HFm OrderedFieldSig fr n
  x <ᶠ y = rel f-lt (x ∷ y ∷ [])

data OrderedFieldAx : Set where
  -- Commutative ring axioms
  f-+-assoc       : OrderedFieldAx
  f-+-identityˡ   : OrderedFieldAx
  f-+-identityʳ   : OrderedFieldAx
  f-inverseˡ      : OrderedFieldAx
  f-inverseʳ      : OrderedFieldAx
  f-+-comm        : OrderedFieldAx
  f-·-assoc       : OrderedFieldAx
  f-·-identityˡ   : OrderedFieldAx
  f-·-identityʳ   : OrderedFieldAx
  f-·-comm        : OrderedFieldAx
  f-distribˡ      : OrderedFieldAx
  -- Pseudo-order axioms
  f-<-asym        : OrderedFieldAx
  f-<-cotrans     : OrderedFieldAx
  f-≤-antisym     : OrderedFieldAx
  -- Ordered field axioms
  f-0<1           : OrderedFieldAx
  f-+-mono-<      : OrderedFieldAx
  f-·-pos         : OrderedFieldAx
  f-#⇒invertible  : OrderedFieldAx
  f-invertible⇒#  : OrderedFieldAx

OrderedFieldN : NTheory
OrderedFieldN = record
  { sigⁿ  = OrderedFieldSig
  ; Axⁿ   = OrderedFieldAx
  ; ctxⁿ  = λ where
      f-+-assoc       → 3
      f-+-identityˡ   → 1
      f-+-identityʳ   → 1
      f-inverseˡ      → 1
      f-inverseʳ      → 1
      f-+-comm        → 2
      f-·-assoc       → 3
      f-·-identityˡ   → 1
      f-·-identityʳ   → 1
      f-·-comm        → 2
      f-distribˡ      → 3
      f-<-asym        → 2
      f-<-cotrans     → 3
      f-≤-antisym     → 2
      f-0<1           → 0
      f-+-mono-<      → 3
      f-·-pos         → 2
      f-#⇒invertible  → 1
      f-invertible⇒#  → 2
  ; antⁿ  = λ where
      f-<-asym        → (v0 <ᶠ v1) ∧ₕ (v1 <ᶠ v0)
      f-<-cotrans     → v0 <ᶠ v1
      f-0<1           → ⊤ₕ
      f-+-mono-<      → v0 <ᶠ v1
      f-·-pos         → (0ᶠ <ᶠ v0) ∧ₕ (0ᶠ <ᶠ v1)
      f-#⇒invertible  → (v0 <ᶠ 0ᶠ) ∨ₕ (0ᶠ <ᶠ v0)
      f-invertible⇒#  → v0 ·ᶠ v1 ≐ₕ 1ᶠ
      _               → ⊤ₕ
  ; negⁿ  = λ where
      f-≤-antisym     → (v1 <ᶠ v0) ∷ˡ (v0 <ᶠ v1) ∷ˡ []ˡ
      _               → []ˡ
  ; consⁿ = λ where
      f-+-assoc       → (v0 +ᶠ v1) +ᶠ v2 ≐ₕ v0 +ᶠ (v1 +ᶠ v2)
      f-+-identityˡ   → 0ᶠ +ᶠ v0 ≐ₕ v0
      f-+-identityʳ   → v0 +ᶠ 0ᶠ ≐ₕ v0
      f-inverseˡ      → (-ᶠ v0) +ᶠ v0 ≐ₕ 0ᶠ
      f-inverseʳ      → v0 +ᶠ (-ᶠ v0) ≐ₕ 0ᶠ
      f-+-comm        → v0 +ᶠ v1 ≐ₕ v1 +ᶠ v0
      f-·-assoc       → (v0 ·ᶠ v1) ·ᶠ v2 ≐ₕ v0 ·ᶠ (v1 ·ᶠ v2)
      f-·-identityˡ   → 1ᶠ ·ᶠ v0 ≐ₕ v0
      f-·-identityʳ   → v0 ·ᶠ 1ᶠ ≐ₕ v0
      f-·-comm        → v0 ·ᶠ v1 ≐ₕ v1 ·ᶠ v0
      f-distribˡ      → v0 ·ᶠ (v1 +ᶠ v2) ≐ₕ (v0 ·ᶠ v1) +ᶠ (v0 ·ᶠ v2)
      f-<-asym        → ⊥ₕ
      f-<-cotrans     → (v0 <ᶠ v2) ∨ₕ (v2 <ᶠ v1)
      f-≤-antisym     → v0 ≐ₕ v1
      f-0<1           → 0ᶠ <ᶠ 1ᶠ
      f-+-mono-<      → (v0 +ᶠ v2) <ᶠ (v1 +ᶠ v2)
      f-·-pos         → 0ᶠ <ᶠ (v0 ·ᶠ v1)
      f-#⇒invertible  → ∃ₕ (v1 ·ᶠ v0 ≐ₕ 1ᶠ)
      f-invertible⇒#  → (v0 <ᶠ 0ᶠ) ∨ₕ (0ᶠ <ᶠ v0)
  }

-- Its Heyting reading, in which ¬ is a connective of the logic: for the
-- axioms without negative hypotheses this is the same sequent.
OrderedFieldT : HTheory hey
OrderedFieldT = N→heyT OrderedFieldN

------------------------------------------------------------------------
-- The signature inclusion CommRingSig ↪ OrderedFieldSig, and the theory
-- morphism coh→heyT CommRingT ⇛ OrderedFieldT in any Heyting category. Theory
-- morphisms are semantic, so each translated axiom is proved in the
-- models of OrderedFieldT; here every one is an axiom restated.

CommRingSig↪OrderedFieldSig : HSignature⇒ CommRingSig OrderedFieldSig
CommRingSig↪OrderedFieldSig = record
  { mapOp        = λ o → o
  ; mapOp-arity  = λ _ → refl
  ; mapRel       = λ ()
  ; mapRel-arity = λ ()
  }

module Forgetful
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (heyting : HSub.HeytingSubobjects regular extensive) where

  open Core regular extensive using (heyᵉ)
  open Sem regular extensive hey (heyᵉ heyting) using (Models; forget; _⇛_; mk⇛; satisfiesₖ)
  open Emb regular extensive heyting using (⇓)
  private module SC = Sem regular extensive coh Core.cohᵉ

  CommRingT⇛OrderedFieldT : coh→heyT CommRingT ⇛ OrderedFieldT
  CommRingT⇛OrderedFieldT = mk⇛ CommRingSig↪OrderedFieldSig λ M → λ where
    r-+-assoc     → satisfiesₖ M f-+-assoc
    r-+-identityˡ → satisfiesₖ M f-+-identityˡ
    r-+-identityʳ → satisfiesₖ M f-+-identityʳ
    r-inverseˡ    → satisfiesₖ M f-inverseˡ
    r-inverseʳ    → satisfiesₖ M f-inverseʳ
    r-+-comm      → satisfiesₖ M f-+-comm
    r-·-assoc     → satisfiesₖ M f-·-assoc
    r-·-identityˡ → satisfiesₖ M f-·-identityˡ
    r-·-identityʳ → satisfiesₖ M f-·-identityʳ
    r-·-comm      → satisfiesₖ M f-·-comm
    r-distribˡ    → satisfiesₖ M f-distribˡ

  -- Ordered field models are models of the Heyting embedding of CommRingT,
  -- hence (⇓) of the coherent theory CommRingT itself.
  OrderedField→CommRing : Functor (Models OrderedFieldT) (Models (coh→heyT CommRingT))
  OrderedField→CommRing = forget CommRingT⇛OrderedFieldT

  OrderedField→CommRingᶜ : Functor (Models OrderedFieldT) (SC.Models CommRingT)
  OrderedField→CommRingᶜ = ⇓ CommRingT ∘F OrderedField→CommRing

------------------------------------------------------------------------
-- Models lift along structure-preserving functors, for free.

-- CommRingT is a coherent theory: its models lift along any coherent
-- functor (finite limits, images, finite unions).
module CommRingLift
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : CoherentCategory o ℓ e) (D : CoherentCategory o′ ℓ′ e′)
  (F : CoherentF C D) where

  CommRingT-lift : Functor
    (Sem.Models (CoherentCategory.regular C) (CoherentCategory.extensive C) coh Core.cohᵉ CommRingT)
    (Sem.Models (CoherentCategory.regular D) (CoherentCategory.extensive D) coh Core.cohᵉ CommRingT)
  CommRingT-lift = Functorial.Coherent.liftModels C D F CommRingT

-- OrderedFieldT is a Heyting theory (≤-antisymmetry has ¬): its models
-- lift along Heyting functors. Along a merely coherent functor the
-- negation-free part (CommRingT) lifts, but ¬ is not preserved by such a
-- functor, so no lifting of OrderedFieldN-models is claimed there.
module OrderedFieldLift
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : HeytingCategory o ℓ e) (D : HeytingCategory o′ ℓ′ e′)
  (F : HeytingF C D) where

  OrderedFieldT-lift : Functor
    (Sem.Models (HeytingCategory.regular C) (HeytingCategory.extensive C) hey (Core.heyᵉ (HeytingCategory.heyting C)) OrderedFieldT)
    (Sem.Models (HeytingCategory.regular D) (HeytingCategory.extensive D) hey (Core.heyᵉ (HeytingCategory.heyting D)) OrderedFieldT)
  OrderedFieldT-lift = Functorial.Heyting.liftModels C D F OrderedFieldT

-- The same for the stage-wise models OrderedFieldN, through the
-- equivalence with the Heyting models (Negative.Heyting).
module OrderedFieldNLift
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : HeytingCategory o ℓ e) (D : HeytingCategory o′ ℓ′ e′)
  (F : HeytingF C D) where

  private
    module NC = NegH (CoherentCategory.regular (HeytingCategory.coherent C))
                            (CoherentCategory.extensive (HeytingCategory.coherent C))
                            (HeytingCategory.heyting C)
    module ND = NegH (CoherentCategory.regular (HeytingCategory.coherent D))
                            (CoherentCategory.extensive (HeytingCategory.coherent D))
                            (HeytingCategory.heyting D)

  OrderedFieldN-lift : Functor
    (Neg.NModels (CoherentCategory.regular (HeytingCategory.coherent C)) (CoherentCategory.extensive (HeytingCategory.coherent C)) OrderedFieldN)
    (Neg.NModels (CoherentCategory.regular (HeytingCategory.coherent D)) (CoherentCategory.extensive (HeytingCategory.coherent D)) OrderedFieldN)
  OrderedFieldN-lift = ND.⇓ᴺ OrderedFieldN ∘F OrderedFieldT-lift ∘F NC.⇑ᴺ OrderedFieldN
    where open OrderedFieldLift C D F
