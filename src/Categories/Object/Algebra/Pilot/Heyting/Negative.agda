{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Models of coherent theories with negative hypotheses (NTheory) in a
-- regular extensive category: no Heyting subobjects.
--
-- A sequent  ant ∧ ¬ n₁ ∧ … ∧ ¬ nₖ ⊢ cons  (ant, nᵢ, cons coherent) is
-- satisfied by a structure S when, at every stage Δ and environment ρ,
-- forcing ant and refuting each nᵢ forces cons. Refuting nᵢ at ρ is
--   Refute (λ k → ⟦ρ⟧ ∘ k ⊩ ⟦ nᵢ ⟧)
-- (Internal.Local.Refute: nᵢ holds along k only at initial stages), which
-- is the forcing of ¬ nᵢ in a Heyting category (⊩-¬) but is defined in
-- any regular extensive one. Production's ordered fields are of this
-- shape: their ≤ is such a refutation (OrderedField._≤_).
--
-- Homomorphisms are those of the coherent models of the signature (they
-- preserve operations and relations; nothing asks them to preserve ¬).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.Algebra.Pilot.Heyting.Negative
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.Vec.Base using (Vec)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
open Core regular extensive using (cohᵉ)
import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive coh cohᵉ as SC
open SC
  using (Struct; Carrier; Xs; toEnv; fromEnv; toEnv-fromEnv; fmᶠ; Env; _∘ᵉ_; ⟦_⟧ᵉ; ⟦_⟧ᶜ;
         _⊨_; sound; env-∘; Refute; refuted; refuteᴿ; mapᴿ; _⊩_; ⊩-resp-≈; op; _^₁_; _^*_; _≤ₛ_)

open Category 𝒞 hiding (op)
open Equivalence using (to; from)

private
  variable
    Δ : Obj

------------------------------------------------------------------------
-- Satisfaction

-- At an environment (generalised element): refutation along every stage.
Negs : ∀ {sig n} (S : Struct sig) → Env Δ (Xs (Carrier S) n) → List (HFm sig coh n) → Set _
Negs S ρ = All (λ χ → Refute (λ k → ⟦ ρ ⟧ᵉ ∘ k ⊩ SC.⟦ χ ⟧ₕ S))

Satisfies : ∀ (T : NTheory) → Struct (sigⁿ T) → Set _
Satisfies T S = ∀ (a : Axⁿ T) {Δ} (ρ : Env Δ (Xs (Carrier S) (ctxⁿ T a))) →
  ⟦ ρ ⟧ᵉ ⊩ SC.⟦ antⁿ T a ⟧ₕ S → Negs S ρ (negⁿ T a) → ⟦ ρ ⟧ᵉ ⊩ SC.⟦ consⁿ T a ⟧ₕ S

-- The Kripke form, which is how axioms are proved and used.
KSat : ∀ {sig n} (S : Struct sig) (φ : HFm sig coh n) (ns : List (HFm sig coh n)) (ψ : HFm sig coh n) → Set _
KSat S φ ns ψ = ∀ {Δ} (env : Vec (Δ ⇒ Carrier S) _) →
  S SC.[ env ]⊨ₕ φ → Negs S (toEnv env) ns → S SC.[ env ]⊨ₕ ψ

KSatAx : ∀ (T : NTheory) (S : Struct (sigⁿ T)) (a : Axⁿ T) → Set _
KSatAx T S a = KSat S (antⁿ T a) (negⁿ T a) (consⁿ T a)

-- Refuting a coherent χ, in Kripke–Joyal form (stage k, environment
-- ρ ∘ᵉ k) and in subobject form, are the same.
refute-K⇒F : ∀ {sig n} (S : Struct sig) (χ : HFm sig coh n) (ρ : Env Δ (Xs (Carrier S) n)) →
             Refute (λ k → ρ ∘ᵉ k ⊨ fmᶠ S cohᵉ χ) → Refute (λ k → ⟦ ρ ⟧ᵉ ∘ k ⊩ SC.⟦ χ ⟧ₕ S)
refute-K⇒F S χ ρ = mapᴿ λ k p →
  to (sound (fmᶠ S cohᵉ χ) (ρ ∘ᵉ k)) (⊩-resp-≈ (env-∘ ρ k) p)

refute-F⇒K : ∀ {sig n} (S : Struct sig) (χ : HFm sig coh n) (ρ : Env Δ (Xs (Carrier S) n)) →
             Refute (λ k → ⟦ ρ ⟧ᵉ ∘ k ⊩ SC.⟦ χ ⟧ₕ S) → Refute (λ k → ρ ∘ᵉ k ⊨ fmᶠ S cohᵉ χ)
refute-F⇒K S χ ρ = mapᴿ λ k p →
  ⊩-resp-≈ (Category.Equiv.sym 𝒞 (env-∘ ρ k)) (from (sound (fmᶠ S cohᵉ χ) (ρ ∘ᵉ k)) p)

KSat⇒Satisfies : ∀ (T : NTheory) (S : Struct (sigⁿ T)) → ((a : Axⁿ T) → KSatAx T S a) → Satisfies T S
KSat⇒Satisfies T S h a {Δ} ρ = subst
  (λ r → ⟦ r ⟧ᵉ ⊩ SC.⟦ antⁿ T a ⟧ₕ S → Negs S r (negⁿ T a) → ⟦ r ⟧ᵉ ⊩ SC.⟦ consⁿ T a ⟧ₕ S)
  (toEnv-fromEnv (ctxⁿ T a) ρ)
  (λ p ns → from (SC.soundₕ S (consⁿ T a) env)
    (h a env (to (SC.soundₕ S (antⁿ T a) env) p) ns))
  where env = fromEnv (ctxⁿ T a) ρ

------------------------------------------------------------------------
-- Models

record NModel (T : NTheory) : Set (o ⊔ ℓ ⊔ e) where
  field
    struct    : Struct (sigⁿ T)
    satisfies : Satisfies T struct

open NModel public

satisfiesₖ : ∀ {T} (M : NModel T) → ∀ a → KSatAx T (struct M) a
satisfiesₖ {T} M a env p ns =
  to (SC.soundₕ (struct M) (consⁿ T a) env)
    (satisfies M a (toEnv env) (from (SC.soundₕ (struct M) (antⁿ T a) env) p) ns)

fromKripke : ∀ {T} (S : Struct (sigⁿ T)) → ((a : Axⁿ T) → KSatAx T S a) → NModel T
fromKripke {T} S h = record { struct = S ; satisfies = KSat⇒Satisfies T S h }

------------------------------------------------------------------------
-- Homomorphisms and the category of models: those of the structures,
-- through the axiom-free coherent theory of the signature.

Bare : HSignature → HTheory coh
Bare sig = record { sig = sig ; Ax = ⊥ ; ctx = λ () ; ant = λ () ; cons = λ () }

bare : ∀ {sig} → Struct sig → SC.Model (Bare sig)
bare S = record { struct = S ; satisfies = λ () }

record NModel⇒ {T} (M N : NModel T) : Set (ℓ ⊔ e) where
  field
    arr           : Carrier (struct M) ⇒ Carrier (struct N)
    preserves-op  : ∀ (o : Op (sigⁿ T)) →
                    arr ∘ op (struct M) o ≈ op (struct N) o ∘ (arr ^₁ opArity (sigⁿ T) o)
    preserves-rel : ∀ (r : Rel (sigⁿ T)) →
                    Struct.rel (struct M) r ≤ₛ (arr ^₁ relArity (sigⁿ T) r) ^* Struct.rel (struct N) r

open NModel⇒ public

private
  toSC : ∀ {T} {M N : NModel T} → NModel⇒ M N → SC.Model⇒ (bare (struct M)) (bare (struct N))
  toSC f = record { arr = arr f ; preserves-op = preserves-op f ; preserves-rel = preserves-rel f }

  fromSC : ∀ {T} {M N : NModel T} → SC.Model⇒ (bare (struct M)) (bare (struct N)) → NModel⇒ M N
  fromSC f = record { arr = SC.arr f ; preserves-op = SC.preserves-op f ; preserves-rel = SC.preserves-rel f }

id⇒ᴺ : ∀ {T} {M : NModel T} → NModel⇒ M M
id⇒ᴺ {M = M} = fromSC (SC.id⇒ {M = bare (struct M)})

infixr 9 _∘⇒ᴺ_
_∘⇒ᴺ_ : ∀ {T} {M N P : NModel T} → NModel⇒ N P → NModel⇒ M N → NModel⇒ M P
f ∘⇒ᴺ g = fromSC (toSC f SC.∘⇒ toSC g)

NModels : NTheory → Category (o ⊔ ℓ ⊔ e) (ℓ ⊔ e) e
NModels T = record
  { Obj       = NModel T
  ; _⇒_       = NModel⇒
  ; _≈_       = λ f g → arr f ≈ arr g
  ; id        = id⇒ᴺ
  ; _∘_       = _∘⇒ᴺ_
  ; assoc     = assoc
  ; sym-assoc = sym-assoc
  ; identityˡ = identityˡ
  ; identityʳ = identityʳ
  ; identity² = identity²
  ; equiv     = record { refl = Equiv.refl ; sym = Equiv.sym ; trans = Equiv.trans }
  ; ∘-resp-≈  = ∘-resp-≈
  }
