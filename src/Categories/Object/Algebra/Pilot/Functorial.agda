{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Functoriality for free: every cartesian functor lifts models and
-- homomorphisms of any equational theory, yielding a functor between
-- categories of models.
------------------------------------------------------------------------

open import Level using (Level)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Functor.Cartesian using (CartesianF)

module Categories.Object.Algebra.Pilot.Functorial
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : CartesianCategory o ℓ e)
  (D : CartesianCategory o′ ℓ′ e′)
  (CF : CartesianF C D) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)

open import Categories.Category.Core using (Category)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Object.Terminal using (module Terminal)
open import Categories.Functor using (Functor)
open import Categories.Morphism (CartesianCategory.U D) using (_≅_; module Iso)
import Categories.Morphism.Reasoning as MR

open import Categories.Object.Algebra.Pilot.Theory

private
  module C = CartesianCategory C
  module D = CartesianCategory D
  module PC = BinaryProducts C.products
  module PD = BinaryProducts D.products
  module TD = Terminal D.terminal
  module CF = CartesianF CF
  module MC = InCartesian C.cartesian
  module MD = InCartesian D.cartesian
  module DC = MR D.U

open Category D.U using (Obj; _⇒_; _≈_; _∘_; id; assoc; sym-assoc; identityˡ; identityʳ; module HomReasoning)
open HomReasoning
open DC

------------------------------------------------------------------------
-- Finite-power preservation isomorphisms

pow-iso : ∀ (X : C.Obj) (n : ℕ) → CF.F₀ (X MC.^ n) ≅ (CF.F₀ X) MD.^ n
pow-iso X zero = CF.⊤-iso
pow-iso X (suc n) = record
  { from = (id PD.⁂ _≅_.from (pow-iso X n)) ∘ _≅_.from (CF.×-iso X (X MC.^ n))
  ; to   = _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
  ; iso  = record
    { isoˡ = begin
        (_≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to ih))
          ∘ ((id PD.⁂ _≅_.from ih) ∘ _≅_.from (CF.×-iso X (X MC.^ n)))
          ≈⟨ pullʳ (pullˡ PD.⁂∘⁂) ⟩
        _≅_.to (CF.×-iso X (X MC.^ n))
          ∘ (((id ∘ id) PD.⁂ (_≅_.to ih ∘ _≅_.from ih))
          ∘ _≅_.from (CF.×-iso X (X MC.^ n)))
          ≈⟨ refl⟩∘⟨ (((PD.⁂-cong₂ identityˡ (Iso.isoˡ (_≅_.iso ih)) ○ ⁂-id) ⟩∘⟨refl) ○ identityˡ) ⟩
        _≅_.to (CF.×-iso X (X MC.^ n)) ∘ _≅_.from (CF.×-iso X (X MC.^ n))
          ≈⟨ Iso.isoˡ (_≅_.iso (CF.×-iso X (X MC.^ n))) ⟩
        id ∎
    ; isoʳ = begin
        ((id PD.⁂ _≅_.from ih) ∘ _≅_.from (CF.×-iso X (X MC.^ n)))
          ∘ (_≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to ih))
          ≈⟨ pullʳ (cancelˡ (Iso.isoʳ (_≅_.iso (CF.×-iso X (X MC.^ n))))) ⟩
        (id PD.⁂ _≅_.from ih) ∘ (id PD.⁂ _≅_.to ih)
          ≈⟨ PD.⁂∘⁂ ○ PD.⁂-cong₂ identityˡ (Iso.isoʳ (_≅_.iso ih)) ○ ⁂-id ⟩
        id ∎
    }
  }
  where
    ih = pow-iso X n
    ⁂-id : ∀ {A B} → id {A} PD.⁂ id {B} ≈ id
    ⁂-id = PD.⟨⟩-cong₂ identityˡ identityˡ ○ PD.η

pow-iso-from-tuple : ∀ {Γ X n} (env : Fin n → Γ C.⇒ X) →
                     _≅_.from (pow-iso X n) ∘ CF.F₁ (MC.tuple env)
                       ≈ MD.tuple (λ i → CF.F₁ (env i))
pow-iso-from-tuple {n = zero}  env = TD.!-unique₂
pow-iso-from-tuple {n = suc n} env = begin
  ((id PD.⁂ _≅_.from (pow-iso _ n)) ∘ PD.⟨ CF.F₁ PC.π₁ , CF.F₁ PC.π₂ ⟩) ∘ CF.F₁ (MC.tuple env)
    ≈⟨ pullʳ (CF.F-resp-⟨⟩ (env zero) (MC.tuple (λ i → env (suc i)))) ⟩
  (id PD.⁂ _≅_.from (pow-iso _ n)) ∘ PD.⟨ CF.F₁ (env zero) , CF.F₁ (MC.tuple (λ i → env (suc i))) ⟩
    ≈⟨ PD.⁂∘⟨⟩ ⟩
  PD.⟨ id ∘ CF.F₁ (env zero) , _≅_.from (pow-iso _ n) ∘ CF.F₁ (MC.tuple (λ i → env (suc i))) ⟩
    ≈⟨ PD.⟨⟩-cong₂ identityˡ (pow-iso-from-tuple (λ i → env (suc i))) ⟩
  PD.⟨ CF.F₁ (env zero) , MD.tuple (λ i → CF.F₁ (env (suc i))) ⟩ ∎

pow-iso-to-proj : ∀ {X n} (i : Fin n) →
                  CF.F₁ (MC.proj i) ∘ _≅_.to (pow-iso X n) ≈ MD.proj i
pow-iso-to-proj {X} {suc n} zero = begin
  CF.F₁ PC.π₁ ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
    ≈⟨ pullˡ (CF.F-prod.project₁ X (X MC.^ n)) ⟩
  PD.π₁ ∘ (id PD.⁂ _≅_.to (pow-iso X n))
    ≈⟨ PD.project₁ ○ identityˡ ⟩
  PD.π₁ ∎
pow-iso-to-proj {X} {suc n} (suc i) = begin
  CF.F₁ (MC.proj i C.∘ PC.π₂) ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
    ≈⟨ (CF.homomorphism ⟩∘⟨refl) ⟩
  (CF.F₁ (MC.proj i) ∘ CF.F₁ PC.π₂) ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
    ≈⟨ pullʳ (pullˡ (CF.F-prod.project₂ X (X MC.^ n))) ⟩
  CF.F₁ (MC.proj i) ∘ PD.π₂ ∘ (id PD.⁂ _≅_.to (pow-iso X n))
    ≈⟨ refl⟩∘⟨ PD.project₂ ⟩
  CF.F₁ (MC.proj i) ∘ _≅_.to (pow-iso X n) ∘ PD.π₂
    ≈⟨ pullˡ (pow-iso-to-proj i) ⟩
  MD.proj i ∘ PD.π₂ ∎

pow-iso-to-^₁ : ∀ {X Y n} (f : X C.⇒ Y) →
                CF.F₁ (f MC.^₁ n) ∘ _≅_.to (pow-iso X n)
                  ≈ _≅_.to (pow-iso Y n) ∘ (CF.F₁ f MD.^₁ n)
pow-iso-to-^₁ {X} {Y} {zero} f =
  (CF.identity ⟩∘⟨refl) ○ identityˡ ○ ⟺ identityʳ
pow-iso-to-^₁ {X} {Y} {suc n} f = begin
  CF.F₁ (f PC.⁂ (f MC.^₁ n)) ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
    ≈⟨ switch-fromtoˡ (CF.×-iso Y (Y MC.^ n)) (begin
      PD.⟨ CF.F₁ PC.π₁ , CF.F₁ PC.π₂ ⟩ ∘ CF.F₁ (f PC.⁂ (f MC.^₁ n))
        ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
        ≈⟨ pullˡ (CF.F-resp-⟨⟩ (f C.∘ PC.π₁) ((f MC.^₁ n) C.∘ PC.π₂)) ⟩
      PD.⟨ CF.F₁ (f C.∘ PC.π₁) , CF.F₁ ((f MC.^₁ n) C.∘ PC.π₂) ⟩
        ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
        ≈⟨ PD.⟨⟩∘ ⟩
      PD.⟨ CF.F₁ (f C.∘ PC.π₁) ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n))
        , CF.F₁ ((f MC.^₁ n) C.∘ PC.π₂) ∘ _≅_.to (CF.×-iso X (X MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso X n)) ⟩
        ≈⟨ PD.⟨⟩-cong₂
            ((CF.homomorphism ⟩∘⟨refl) ○ pullʳ (pullˡ (CF.F-prod.project₁ X (X MC.^ n))) ○ refl⟩∘⟨ PD.project₁ ○ refl⟩∘⟨ identityˡ)
            ((CF.homomorphism ⟩∘⟨refl) ○ pullʳ (pullˡ (CF.F-prod.project₂ X (X MC.^ n))) ○ refl⟩∘⟨ PD.project₂ ○ pullˡ (pow-iso-to-^₁ {n = n} f)) ⟩
      PD.⟨ CF.F₁ f ∘ PD.π₁ , (_≅_.to (pow-iso Y n) ∘ (CF.F₁ f MD.^₁ n)) ∘ PD.π₂ ⟩
        ≈˘⟨ PD.⁂∘⁂ ○ PD.⁂-cong₂ identityˡ D.Equiv.refl ⟩
      (id PD.⁂ _≅_.to (pow-iso Y n)) ∘ (CF.F₁ f PD.⁂ (CF.F₁ f MD.^₁ n)) ∎) ⟩
  _≅_.to (CF.×-iso Y (Y MC.^ n)) ∘ (id PD.⁂ _≅_.to (pow-iso Y n)) ∘ (CF.F₁ f PD.⁂ (CF.F₁ f MD.^₁ n))
    ≈⟨ sym-assoc ⟩
  _≅_.to (pow-iso Y (suc n)) ∘ (CF.F₁ f MD.^₁ suc n) ∎

------------------------------------------------------------------------
-- Lifting algebras, models, homomorphisms, and the functor on models

liftAlg : ∀ {s} → MC.Alg s → MD.Alg s
liftAlg {s} a = record
  { Carrier = CF.F₀ (MC.Carrier a)
  ; interp  = λ o → CF.F₁ (MC.interp a o) ∘ _≅_.to (pow-iso (MC.Carrier a) (arity s o))
  }

evalₑ-lift : ∀ {s} (a : MC.Alg s) {n Γ} (t : Term s n)
             (env : Fin n → Γ C.⇒ MC.Carrier a) →
             CF.F₁ (MC.evalₑ a t env) ≈ MD.evalₑ (liftAlg a) t (λ i → CF.F₁ (env i))
evalₑ-lift a (var i)    env = D.Equiv.refl
evalₑ-lift {s} a (app o ts) env = begin
  CF.F₁ (MC.interp a o C.∘ MC.tuple (λ i → MC.evalₑ a (ts i) env))
    ≈⟨ CF.homomorphism ⟩
  CF.F₁ (MC.interp a o) ∘ CF.F₁ (MC.tuple (λ i → MC.evalₑ a (ts i) env))
    ≈⟨ refl⟩∘⟨ (⟺ identityˡ ○ (⟺ (Iso.isoˡ (_≅_.iso (pow-iso X k))) ⟩∘⟨refl)) ⟩
  CF.F₁ (MC.interp a o) ∘ (_≅_.to (pow-iso X k) ∘ _≅_.from (pow-iso X k)) ∘ CF.F₁ (MC.tuple (λ i → MC.evalₑ a (ts i) env))
    ≈⟨ (refl⟩∘⟨ assoc) ○ sym-assoc ⟩
  (CF.F₁ (MC.interp a o) ∘ _≅_.to (pow-iso X k)) ∘ (_≅_.from (pow-iso X k) ∘ CF.F₁ (MC.tuple (λ i → MC.evalₑ a (ts i) env)))
    ≈⟨ refl⟩∘⟨ (pow-iso-from-tuple (λ i → MC.evalₑ a (ts i) env) ○ MD.tuple-cong {n = k} (λ i → evalₑ-lift a (ts i) env)) ⟩
  MD.interp (liftAlg a) o ∘ MD.tuple (λ i → MD.evalₑ (liftAlg a) (ts i) (λ j → CF.F₁ (env j))) ∎
  where
    X = MC.Carrier a
    k = arity s o

eval-lift : ∀ {s} (a : MC.Alg s) {n} (t : Term s n) →
            MD.eval (liftAlg a) t ≈ CF.F₁ (MC.eval a t) ∘ _≅_.to (pow-iso (MC.Carrier a) n)
eval-lift a {n} t = begin
  MD.evalₑ (liftAlg a) t MD.proj
    ≈˘⟨ MD.evalₑ-cong (liftAlg a) t (λ i → pow-iso-to-proj i) ⟩
  MD.evalₑ (liftAlg a) t (λ i → CF.F₁ (MC.proj i) ∘ _≅_.to (pow-iso X n))
    ≈˘⟨ MD.evalₑ-nat (liftAlg a) t (λ i → CF.F₁ (MC.proj i)) (_≅_.to (pow-iso X n)) ⟩
  MD.evalₑ (liftAlg a) t (λ i → CF.F₁ (MC.proj i)) ∘ _≅_.to (pow-iso X n)
    ≈˘⟨ evalₑ-lift a t MC.proj ⟩∘⟨refl ⟩
  CF.F₁ (MC.eval a t) ∘ _≅_.to (pow-iso X n) ∎
  where X = MC.Carrier a

liftModel : ∀ {T} → MC.Model T → MD.Model T
liftModel {T} M = MD.fromPointFree (liftAlg (MC.alg M)) λ ax →
  eval-lift (MC.alg M) (lhs T ax)
  ○ (CF.F-resp-≈ (MC.toPointFree M ax) ⟩∘⟨refl)
  ○ ⟺ (eval-lift (MC.alg M) (rhs T ax))

liftHom : ∀ {T} {M N : MC.Model T} → MC.Model⇒ M N → MD.Model⇒ (liftModel M) (liftModel N)
liftHom {T} {M} {N} f = record
  { arr       = CF.F₁ (MC.arr f)
  ; preserves = λ o →
      let k = arity (sig T) o
          X = MC.Alg.Carrier (MC.alg M)
          Y = MC.Alg.Carrier (MC.alg N)
      in begin
      CF.F₁ (MC.arr f) ∘ CF.F₁ (MC.Alg.interp (MC.alg M) o) ∘ _≅_.to (pow-iso X k)
        ≈⟨ pullˡ (⟺ CF.homomorphism) ⟩
      CF.F₁ (MC.arr f C.∘ MC.Alg.interp (MC.alg M) o) ∘ _≅_.to (pow-iso X k)
        ≈⟨ CF.F-resp-≈ (MC.preserves f o) ⟩∘⟨refl ⟩
      CF.F₁ (MC.Alg.interp (MC.alg N) o C.∘ (MC.arr f MC.^₁ k)) ∘ _≅_.to (pow-iso X k)
        ≈⟨ (CF.homomorphism ⟩∘⟨refl) ○ assoc ⟩
      CF.F₁ (MC.Alg.interp (MC.alg N) o) ∘ CF.F₁ (MC.arr f MC.^₁ k) ∘ _≅_.to (pow-iso X k)
        ≈⟨ refl⟩∘⟨ pow-iso-to-^₁ {n = k} (MC.arr f) ⟩
      CF.F₁ (MC.Alg.interp (MC.alg N) o) ∘ _≅_.to (pow-iso Y k) ∘ (CF.F₁ (MC.arr f) MD.^₁ k)
        ≈⟨ sym-assoc ⟩
      (CF.F₁ (MC.Alg.interp (MC.alg N) o) ∘ _≅_.to (pow-iso Y k)) ∘ (CF.F₁ (MC.arr f) MD.^₁ k) ∎
  }

liftModels : (T : EqTheory) → Functor (MC.Models T) (MD.Models T)
liftModels T = record
  { F₀           = liftModel
  ; F₁           = liftHom
  ; identity     = CF.identity
  ; homomorphism = CF.homomorphism
  ; F-resp-≈     = CF.F-resp-≈
  }
