{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Variant of Theory.Model with an irrelevant laws field. Under --safe
-- (without irrelevant projections), laws cannot be projected into
-- relevant fields of agda-categories or stdlib records.
-- Includes concrete CommRingT constructions on ⊤ and Setoids ℤ.
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.TheoryIrrel where

open import Level using (0ℓ; _⊔_)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Integer.Properties as ℤP
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.Monoidal.Instance.Setoids using (Setoids-Cartesian)
open import Categories.Object.Terminal using (module Terminal)

open import Categories.Object.Algebra.Pilot.Theory
open import Categories.Object.Algebra.Pilot.Examples
  using (CommRingT;
         r-+-assoc; r-+-identityˡ; r-+-identityʳ; r-inverseˡ; r-inverseʳ; r-+-comm;
         r-·-assoc; r-·-identityˡ; r-·-identityʳ; r-·-comm; r-distribˡ;
         ℤ-alg)

module InCartesianIrrel {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where
  open Category 𝒞
  open HomReasoning
  open InCartesian cartesian
    using (evalₑ; eval; eval-tuple; Alg; Carrier)

  record Modelᴵ (T : EqTheory) : Set (o ⊔ ℓ ⊔ e) where
    field
      alg   : Alg (sig T)
      .laws : ∀ (a : Ax T) {Γ} (env : Fin (ctx T a) → Γ ⇒ Carrier alg) →
              evalₑ alg (lhs T a) env ≈ evalₑ alg (rhs T a) env

    open Alg alg public

  open Modelᴵ public

  fromPointFreeᴵ : ∀ {T} (a : Alg (sig T)) →
                   (∀ (ax : Ax T) → eval a (lhs T ax) ≈ eval a (rhs T ax)) →
                   Modelᴵ T
  fromPointFreeᴵ {T} a pf = record
    { alg  = a
    ; laws = λ ax env →
        ⟺ (eval-tuple a (lhs T ax) env)
        ○ ∘-resp-≈ˡ (pf ax)
        ○ eval-tuple a (rhs T ax) env
    }

------------------------------------------------------------------------
-- Concrete tests: CommRingT on ⊤ and on Setoids ℤ

trivialRingᴵ : ∀ {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) →
               InCartesianIrrel.Modelᴵ cartesian CommRingT
trivialRingᴵ {𝒞 = 𝒞} cartesian = record
  { alg = record
    { Carrier = ⊤
    ; interp  = λ _ → !
    }
  ; laws = λ _ _ → !-unique₂
  }
  where open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique₂)

private
  module SI = InCartesianIrrel (Setoids-Cartesian {0ℓ} {0ℓ})

ℤ-modelᴵ₁ : SI.Modelᴵ CommRingT
ℤ-modelᴵ₁ = record
  { alg  = ℤ-alg
  ; laws = λ where
      r-+-assoc     env {γ} → ℤP.+-assoc (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ)
      r-+-identityˡ env {γ} → ℤP.+-identityˡ (env zero ⟨$⟩ γ)
      r-+-identityʳ env {γ} → ℤP.+-identityʳ (env zero ⟨$⟩ γ)
      r-inverseˡ    env {γ} → ℤP.+-inverseˡ (env zero ⟨$⟩ γ)
      r-inverseʳ    env {γ} → ℤP.+-inverseʳ (env zero ⟨$⟩ γ)
      r-+-comm      env {γ} → ℤP.+-comm (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ)
      r-·-assoc     env {γ} → ℤP.*-assoc (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ)
      r-·-identityˡ env {γ} → ℤP.*-identityˡ (env zero ⟨$⟩ γ)
      r-·-identityʳ env {γ} → ℤP.*-identityʳ (env zero ⟨$⟩ γ)
      r-·-comm      env {γ} → ℤP.*-comm (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ)
      r-distribˡ    env {γ} → ℤP.*-distribˡ-+ (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ)
  }

-- Second model with syntactically different proofs (trans/sym detour).
private
  detour : ∀ {A : Set} {x y : A} → x ≡ y → x ≡ y
  detour p = trans p (trans (sym p) p)

ℤ-modelᴵ₂ : SI.Modelᴵ CommRingT
ℤ-modelᴵ₂ = record
  { alg  = ℤ-alg
  ; laws = λ where
      r-+-assoc     env {γ} → detour (ℤP.+-assoc (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ))
      r-+-identityˡ env {γ} → detour (ℤP.+-identityˡ (env zero ⟨$⟩ γ))
      r-+-identityʳ env {γ} → detour (ℤP.+-identityʳ (env zero ⟨$⟩ γ))
      r-inverseˡ    env {γ} → detour (ℤP.+-inverseˡ (env zero ⟨$⟩ γ))
      r-inverseʳ    env {γ} → detour (ℤP.+-inverseʳ (env zero ⟨$⟩ γ))
      r-+-comm      env {γ} → detour (ℤP.+-comm (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ))
      r-·-assoc     env {γ} → detour (ℤP.*-assoc (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ))
      r-·-identityˡ env {γ} → detour (ℤP.*-identityˡ (env zero ⟨$⟩ γ))
      r-·-identityʳ env {γ} → detour (ℤP.*-identityʳ (env zero ⟨$⟩ γ))
      r-·-comm      env {γ} → detour (ℤP.*-comm (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ))
      r-distribˡ    env {γ} → detour (ℤP.*-distribˡ-+ (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ))
  }

ℤ-modelᴵ-eq : ℤ-modelᴵ₁ ≡ ℤ-modelᴵ₂
ℤ-modelᴵ-eq = refl
