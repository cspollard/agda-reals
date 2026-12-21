{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Lifting structures and terms along a Heyting functor: finite powers,
-- context isomorphisms, and the interpretation of terms.
------------------------------------------------------------------------

open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Object.Terminal using (module Terminal)
open import Categories.Functor using (Functor)
open import Categories.Functor.Cartesian using (CartesianF)
open import Categories.Morphism using (_≅_; module Iso)
import Categories.Morphism.Reasoning as MR

open import Categories.Internal.Subobject.Heyting as HSub using ()
open import Categories.Object.Algebra.Pilot.Heyting.Syntax
import Categories.Object.Algebra.Pilot.Heyting.Semantics as Sem

open Equivalence using (to; from)

open import Categories.Object.Algebra.Pilot.Heyting.HeytingFunctor

module Categories.Object.Algebra.Pilot.Heyting.Functorial.Terms
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : HeytingCategory o ℓ e)
  (D : HeytingCategory o′ ℓ′ e′)
  (HF : HeytingF C D) where

  private
    module C   = HeytingCategory C
    module D   = HeytingCategory D
    module PC  = BinaryProducts C.products
    module PD  = BinaryProducts D.products
    module TC  = Terminal C.terminal
    module TD  = Terminal D.terminal
    module HF  = HeytingF HF
    module MC  = Sem C.regular C.extensive C.heyting
    module MD  = Sem D.regular D.extensive D.heyting
    module DC  = MR D.U

  open Category D.U using (Obj; _⇒_; _≈_; _∘_; id; assoc; sym-assoc; identityˡ; identityʳ; module HomReasoning)
  open HomReasoning
  open DC

  ----------------------------------------------------------------------
  -- Finite-power preservation isomorphisms (special-cased at 0, 1, 2+)

  pow-iso : ∀ (X : C.Obj) (n : ℕ) → _≅_ D.U (HF.F₀ (X MC.^ n)) ((HF.F₀ X) MD.^ n)
  pow-iso X zero = HF.⊤-iso
  pow-iso X (suc zero) = record
    { from = id
    ; to   = id
    ; iso  = record { isoˡ = identityˡ ; isoʳ = identityˡ }
    }
  pow-iso X (suc (suc n)) =
    let ih = pow-iso X (suc n)
    in record
      { from = (id PD.⁂ _≅_.from ih) ∘ _≅_.from (HF.×-iso X (X MC.^ suc n))
      ; to   = _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to ih)
      ; iso  = record
        { isoˡ = begin
            (_≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to ih))
              ∘ ((id PD.⁂ _≅_.from ih) ∘ _≅_.from (HF.×-iso X (X MC.^ suc n)))
              ≈⟨ pullʳ (pullˡ PD.⁂∘⁂) ⟩
            _≅_.to (HF.×-iso X (X MC.^ suc n))
              ∘ (((id ∘ id) PD.⁂ (_≅_.to ih ∘ _≅_.from ih))
              ∘ _≅_.from (HF.×-iso X (X MC.^ suc n)))
              ≈⟨ refl⟩∘⟨ (((PD.⁂-cong₂ identityˡ (Iso.isoˡ (_≅_.iso ih)) ○ ⁂-id) ⟩∘⟨refl) ○ identityˡ) ⟩
            _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ _≅_.from (HF.×-iso X (X MC.^ suc n))
              ≈⟨ Iso.isoˡ (_≅_.iso (HF.×-iso X (X MC.^ suc n))) ⟩
            id ∎
        ; isoʳ = begin
            ((id PD.⁂ _≅_.from ih) ∘ _≅_.from (HF.×-iso X (X MC.^ suc n)))
              ∘ (_≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to ih))
              ≈⟨ pullʳ (cancelˡ (Iso.isoʳ (_≅_.iso (HF.×-iso X (X MC.^ suc n))))) ⟩
            (id PD.⁂ _≅_.from ih) ∘ (id PD.⁂ _≅_.to ih)
              ≈⟨ PD.⁂∘⁂ ○ PD.⁂-cong₂ identityˡ (Iso.isoʳ (_≅_.iso ih)) ○ ⁂-id ⟩
            id ∎
        }
      }
    where
      ⁂-id : ∀ {A B} → id {A} PD.⁂ id {B} ≈ id
      ⁂-id = PD.⟨⟩-cong₂ identityˡ identityˡ ○ PD.η

  pow-iso-from-tuple : ∀ {Γ X n} (env : Vec (Γ C.⇒ X) n) →
                       _≅_.from (pow-iso X n) ∘ HF.F₁ (MC.tuple env)
                         ≈ MD.tuple (Vec.map HF.F₁ env)
  pow-iso-from-tuple []       = TD.!-unique₂
  pow-iso-from-tuple (_ ∷ []) = identityˡ
  pow-iso-from-tuple {X = X} {suc (suc n)} (x ∷ y ∷ xs) = begin
    ((id PD.⁂ _≅_.from (pow-iso X (suc n))) ∘ PD.⟨ HF.F₁ PC.π₁ , HF.F₁ PC.π₂ ⟩) ∘ HF.F₁ (MC.tuple (x ∷ y ∷ xs))
      ≈⟨ pullʳ (HF.F-resp-⟨⟩ x (MC.tuple (y ∷ xs))) ⟩
    (id PD.⁂ _≅_.from (pow-iso X (suc n))) ∘ PD.⟨ HF.F₁ x , HF.F₁ (MC.tuple (y ∷ xs)) ⟩
      ≈⟨ PD.⁂∘⟨⟩ ⟩
    PD.⟨ id ∘ HF.F₁ x , _≅_.from (pow-iso X (suc n)) ∘ HF.F₁ (MC.tuple (y ∷ xs)) ⟩
      ≈⟨ PD.⟨⟩-cong₂ identityˡ (pow-iso-from-tuple (y ∷ xs)) ⟩
    PD.⟨ HF.F₁ x , MD.tuple (Vec.map HF.F₁ (y ∷ xs)) ⟩
      ≈˘⟨ MD.tuple-cons (HF.F₁ x) (Vec.map HF.F₁ (y ∷ xs)) ⟩
    MD.tuple (Vec.map HF.F₁ (x ∷ y ∷ xs)) ∎


  pow-iso-to-^₁ : ∀ {X Y n} (f : X C.⇒ Y) →
                  HF.F₁ (f MC.^₁ n) ∘ _≅_.to (pow-iso X n)
                    ≈ _≅_.to (pow-iso Y n) ∘ (HF.F₁ f MD.^₁ n)
  pow-iso-to-^₁ {n = zero} f = (HF.identity ⟩∘⟨refl) ○ identityˡ ○ ⟺ identityʳ
  pow-iso-to-^₁ {n = suc zero} f = identityʳ ○ ⟺ identityˡ
  pow-iso-to-^₁ {X} {Y} {suc (suc n)} f = begin
    HF.F₁ (f PC.⁂ (f MC.^₁ suc n)) ∘ _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to (pow-iso X (suc n)))
      ≈⟨ switch-fromtoˡ (HF.×-iso Y (Y MC.^ suc n)) (begin
        PD.⟨ HF.F₁ PC.π₁ , HF.F₁ PC.π₂ ⟩ ∘ HF.F₁ (f PC.⁂ (f MC.^₁ suc n))
          ∘ _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to (pow-iso X (suc n)))
          ≈⟨ pullˡ (HF.F-resp-⟨⟩ (f C.∘ PC.π₁) ((f MC.^₁ suc n) C.∘ PC.π₂)) ⟩
        PD.⟨ HF.F₁ (f C.∘ PC.π₁) , HF.F₁ ((f MC.^₁ suc n) C.∘ PC.π₂) ⟩
          ∘ _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to (pow-iso X (suc n)))
          ≈⟨ PD.⟨⟩∘ ⟩
        PD.⟨ HF.F₁ (f C.∘ PC.π₁) ∘ _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to (pow-iso X (suc n)))
          , HF.F₁ ((f MC.^₁ suc n) C.∘ PC.π₂) ∘ _≅_.to (HF.×-iso X (X MC.^ suc n)) ∘ (id PD.⁂ _≅_.to (pow-iso X (suc n))) ⟩
          ≈⟨ PD.⟨⟩-cong₂
              ((HF.homomorphism ⟩∘⟨refl) ○ pullʳ (pullˡ (HF.F-prod.project₁ X (X MC.^ suc n))) ○ refl⟩∘⟨ PD.project₁ ○ refl⟩∘⟨ identityˡ)
              ((HF.homomorphism ⟩∘⟨refl) ○ pullʳ (pullˡ (HF.F-prod.project₂ X (X MC.^ suc n))) ○ refl⟩∘⟨ PD.project₂ ○ pullˡ (pow-iso-to-^₁ {n = suc n} f)) ⟩
        PD.⟨ HF.F₁ f ∘ PD.π₁ , (_≅_.to (pow-iso Y (suc n)) ∘ (HF.F₁ f MD.^₁ suc n)) ∘ PD.π₂ ⟩
          ≈˘⟨ PD.⁂∘⁂ ○ PD.⁂-cong₂ identityˡ D.Equiv.refl ⟩
        (id PD.⁂ _≅_.to (pow-iso Y (suc n))) ∘ (HF.F₁ f PD.⁂ (HF.F₁ f MD.^₁ suc n)) ∎) ⟩
    _≅_.to (HF.×-iso Y (Y MC.^ suc n)) ∘ (id PD.⁂ _≅_.to (pow-iso Y (suc n))) ∘ (HF.F₁ f PD.⁂ (HF.F₁ f MD.^₁ suc n))
      ≈⟨ sym-assoc ⟩
    _≅_.to (pow-iso Y (suc (suc n))) ∘ (HF.F₁ f MD.^₁ suc (suc n)) ∎

  ----------------------------------------------------------------------
  -- Preservation of the contexts Xs X n (n copies of X, left-nested)

  ctx-iso : ∀ (X : C.Obj) (n : ℕ) →
            _≅_ D.U (HF.F₀ MC.⟦ MC.Xs X n ⟧ᶜ) MD.⟦ MD.Xs (HF.F₀ X) n ⟧ᶜ
  ctx-iso X zero = HF.⊤-iso
  ctx-iso X (suc zero) = record
    { from = id
    ; to   = id
    ; iso  = record { isoˡ = identityˡ ; isoʳ = identityˡ }
    }
  ctx-iso X (suc (suc n)) =
    let ih = ctx-iso X (suc n)
        A  = MC.⟦ MC.Xs X (suc n) ⟧ᶜ
        ×i = HF.×-iso A X
    in record
      { from = (_≅_.from ih PD.⁂ id) ∘ _≅_.from ×i
      ; to   = _≅_.to ×i ∘ (_≅_.to ih PD.⁂ id)
      ; iso  = record
        { isoˡ = begin
            (_≅_.to ×i ∘ (_≅_.to ih PD.⁂ id)) ∘ ((_≅_.from ih PD.⁂ id) ∘ _≅_.from ×i)
              ≈⟨ pullʳ (pullˡ PD.⁂∘⁂) ⟩
            _≅_.to ×i ∘ (((_≅_.to ih ∘ _≅_.from ih) PD.⁂ (id ∘ id)) ∘ _≅_.from ×i)
              ≈⟨ refl⟩∘⟨ (((PD.⁂-cong₂ (Iso.isoˡ (_≅_.iso ih)) identityˡ ○ ⁂-id) ⟩∘⟨refl) ○ identityˡ) ⟩
            _≅_.to ×i ∘ _≅_.from ×i
              ≈⟨ Iso.isoˡ (_≅_.iso ×i) ⟩
            id ∎
        ; isoʳ = begin
            ((_≅_.from ih PD.⁂ id) ∘ _≅_.from ×i) ∘ (_≅_.to ×i ∘ (_≅_.to ih PD.⁂ id))
              ≈⟨ pullʳ (cancelˡ (Iso.isoʳ (_≅_.iso ×i))) ⟩
            (_≅_.from ih PD.⁂ id) ∘ (_≅_.to ih PD.⁂ id)
              ≈⟨ PD.⁂∘⁂ ○ PD.⁂-cong₂ (Iso.isoʳ (_≅_.iso ih)) identityˡ ○ ⁂-id ⟩
            id ∎
        }
      }
    where
      ⁂-id : ∀ {A B} → id {A} PD.⁂ id {B} ≈ id
      ⁂-id = PD.⟨⟩-cong₂ identityˡ identityˡ ○ PD.η

  -- Dropping the innermost variable, and projecting it, commute with ctx-iso.
  ctx-wk : ∀ (X : C.Obj) (n : ℕ) →
           HF.F₁ (MC.wk {X = X} (MC.Xs X n)) ∘ _≅_.to (ctx-iso X (suc n))
             ≈ _≅_.to (ctx-iso X n) ∘ MD.wk (MD.Xs (HF.F₀ X) n)
  ctx-wk X zero    = switch-fromtoˡ HF.⊤-iso TD.!-unique₂
  ctx-wk X (suc n) =
    pullˡ (HF.F-prod.project₁ (MC.⟦ MC.Xs X (suc n) ⟧ᶜ) X) ○ PD.project₁

  ctx-top : ∀ (X : C.Obj) (n : ℕ) →
            HF.F₁ (MC.top {X = X} (MC.Xs X n)) ∘ _≅_.to (ctx-iso X (suc n))
              ≈ MD.top (MD.Xs (HF.F₀ X) n)
  ctx-top X zero    = (HF.identity ⟩∘⟨refl) ○ identityˡ
  ctx-top X (suc n) =
    pullˡ (HF.F-prod.project₂ (MC.⟦ MC.Xs X (suc n) ⟧ᶜ) X) ○ PD.project₂ ○ identityˡ

  -- tuples
  tuple-∘ : ∀ {Γ Δ X k} (xs : Vec (Γ ⇒ X) k) (p : Δ ⇒ Γ) →
            MD.tuple xs ∘ p ≈ MD.tuple (Vec.map (_∘ p) xs)
  tuple-∘ []           p = TD.!-unique₂
  tuple-∘ (x ∷ [])     p = D.Equiv.refl
  tuple-∘ (x ∷ y ∷ xs) p = PD.⟨⟩∘ ○ PD.⟨⟩-cong₂ D.Equiv.refl (tuple-∘ (y ∷ xs) p)

  pow-to-tuple : ∀ {Γ X k} (xs : Vec (Γ C.⇒ X) k) →
                 _≅_.to (pow-iso X k) ∘ MD.tuple (Vec.map HF.F₁ xs) ≈ HF.F₁ (MC.tuple xs)
  pow-to-tuple {X = X} {k} xs =
    ⟺ (refl⟩∘⟨ pow-iso-from-tuple xs) ○ cancelˡ (Iso.isoˡ (_≅_.iso (pow-iso X k)))

  ----------------------------------------------------------------------
  -- Lifting structures and terms

  liftStruct : ∀ {s} → MC.Struct s → MD.Struct s
  liftStruct {s} S = record
    { Carrier = HF.F₀ (MC.Carrier S)
    ; op      = λ o → HF.F₁ (MC.op S o) ∘ _≅_.to (pow-iso (MC.Carrier S) (opArity s o))
    ; rel     = λ r → _≅_.to (pow-iso (MC.Carrier S) (relArity s r)) MD.^* HF.mapSub (MC.Struct.rel S r)
    }


  ----------------------------------------------------------------------
  -- Lifting terms: the interpretation of a term in the lifted structure
  -- is the image of its interpretation, up to the context isomorphism.

  var-lift : ∀ (X : C.Obj) {n} (i : Fin n) →
             MD.lookup (MD.idᵉ {MD.Xs (HF.F₀ X) n}) (MD.varᶠ {X = HF.F₀ X} i)
               ≈ HF.F₁ (MC.lookup (MC.idᵉ {MC.Xs X n}) (MC.varᶠ {X = X} i)) ∘ _≅_.to (ctx-iso X n)
  var-lift X {suc n} Fin.zero    = ⟺ (ctx-top X n)
  var-lift X {suc n} (Fin.suc i) = begin
    MD.lookup (MD.idᵉ MD.∘ᵉ MD.wk (MD.Xs (HF.F₀ X) n)) (MD.varᶠ {X = HF.F₀ X} i)
      ≈˘⟨ MD.⟨⟩ᵗ-∘ (MD.‵ MD.varᶠ {X = HF.F₀ X} i) MD.idᵉ (MD.wk (MD.Xs (HF.F₀ X) n)) ⟩
    MD.lookup MD.idᵉ (MD.varᶠ {X = HF.F₀ X} i) ∘ MD.wk (MD.Xs (HF.F₀ X) n)
      ≈⟨ var-lift X i ⟩∘⟨refl ⟩
    (HF.F₁ (MC.lookup MC.idᵉ (MC.varᶠ {X = X} i)) ∘ _≅_.to (ctx-iso X n)) ∘ MD.wk (MD.Xs (HF.F₀ X) n)
      ≈⟨ assoc ○ (refl⟩∘⟨ ⟺ (ctx-wk X n)) ⟩
    HF.F₁ (MC.lookup MC.idᵉ (MC.varᶠ {X = X} i)) ∘ HF.F₁ (MC.wk (MC.Xs X n)) ∘ _≅_.to (ctx-iso X (suc n))
      ≈⟨ sym-assoc ○ (⟺ HF.homomorphism ⟩∘⟨refl) ⟩
    HF.F₁ (MC.lookup MC.idᵉ (MC.varᶠ {X = X} i) C.∘ MC.wk (MC.Xs X n)) ∘ _≅_.to (ctx-iso X (suc n))
      ≈⟨ HF.F-resp-≈ (MC.⟨⟩ᵗ-∘ (MC.‵ MC.varᶠ {X = X} i) MC.idᵉ (MC.wk (MC.Xs X n))) ⟩∘⟨refl ⟩
    HF.F₁ (MC.lookup (MC.idᵉ MC.∘ᵉ MC.wk (MC.Xs X n)) (MC.varᶠ {X = X} i)) ∘ _≅_.to (ctx-iso X (suc n)) ∎

  mutual
    term-lift : ∀ {s} (S : MC.Struct s) {n} (t : HTerm s n) →
                MD.⟦ MD.termᶠ (liftStruct S) t ⟧ᵗ
                  ≈ HF.F₁ MC.⟦ MC.termᶠ S t ⟧ᵗ ∘ _≅_.to (ctx-iso (MC.Carrier S) n)
    term-lift S (var i) = var-lift (MC.Carrier S) i
    term-lift {s} S {n} (app o ts) = begin
      MD.⟦ MD.termᶠ (liftStruct S) (app o ts) ⟧ᵗ
        ≈⟨ MD.opᵗ-⟨⟩ (MD.op (liftStruct S) o) (MD.termsᶠ (liftStruct S) ts) MD.idᵉ ⟩
      (HF.F₁ (MC.op S o) ∘ _≅_.to (pow-iso X k)) ∘ MD.tuple xsD
        ≈⟨ refl⟩∘⟨ (MD.tuple-cong (terms-lift S ts) ○ ⟺ (tuple-∘ (Vec.map HF.F₁ xsC) p)) ⟩
      (HF.F₁ (MC.op S o) ∘ _≅_.to (pow-iso X k)) ∘ (MD.tuple (Vec.map HF.F₁ xsC) ∘ p)
        ≈⟨ assoc ○ (refl⟩∘⟨ (sym-assoc ○ (pow-to-tuple xsC ⟩∘⟨refl))) ⟩
      HF.F₁ (MC.op S o) ∘ (HF.F₁ (MC.tuple xsC) ∘ p)
        ≈⟨ sym-assoc ○ (⟺ HF.homomorphism ⟩∘⟨refl) ⟩
      HF.F₁ (MC.op S o C.∘ MC.tuple xsC) ∘ p
        ≈˘⟨ HF.F-resp-≈ (MC.opᵗ-⟨⟩ (MC.op S o) (MC.termsᶠ S ts) MC.idᵉ) ⟩∘⟨refl ⟩
      HF.F₁ MC.⟦ MC.termᶠ S (app o ts) ⟧ᵗ ∘ p ∎
      where
        X   = MC.Carrier S
        k   = opArity s o
        p   = _≅_.to (ctx-iso X n)
        xsC = MC.⟨⟩ᵗˢ (MC.termsᶠ S ts) MC.idᵉ
        xsD = MD.⟨⟩ᵗˢ (MD.termsᶠ (liftStruct S) ts) MD.idᵉ

    terms-lift : ∀ {s} (S : MC.Struct s) {n k} (ts : Vec (HTerm s n) k) →
                 MD.⟨⟩ᵗˢ (MD.termsᶠ (liftStruct S) ts) MD.idᵉ
                   MD.≈ᵥ Vec.map (_∘ _≅_.to (ctx-iso (MC.Carrier S) n))
                           (Vec.map HF.F₁ (MC.⟨⟩ᵗˢ (MC.termsᶠ S ts) MC.idᵉ))
    terms-lift S []       = _
    terms-lift S (t ∷ ts) = term-lift S t , terms-lift S ts

