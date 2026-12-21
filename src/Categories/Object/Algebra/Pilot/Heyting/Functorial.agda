{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Functoriality for free: every Heyting functor (a cartesian functor
-- with subobject lifting preserving ^*, ⊤, ⊥, ∧, ∨, ⇨, ∃, ∀, Eq)
-- lifts models and homomorphisms of any Heyting theory T, yielding a
-- functor Models C T → Models D T.
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Heyting.Functorial where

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

------------------------------------------------------------------------
-- Heyting categories and Heyting functors

record HeytingCategory o ℓ e : Set (lsuc (o ⊔ ℓ ⊔ e)) where
  field
    U         : Category o ℓ e
    regular   : Regular U
    extensive : Extensive U
    heyting   : HSub.HeytingSubobjects regular extensive

  open Category U public hiding (op)

  cartesian : Cartesian U
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

  cartesianCategory : CartesianCategory o ℓ e
  cartesianCategory = record { U = U ; cartesian = cartesian }

  products = Cartesian.products cartesian
  terminal = Cartesian.terminal cartesian

record HeytingF {o ℓ e o′ ℓ′ e′ : Level}
                (C : HeytingCategory o ℓ e)
                (D : HeytingCategory o′ ℓ′ e′)
                : Set (lsuc (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′)) where
  private
    module C  = HeytingCategory C
    module D  = HeytingCategory D
    module MC = Sem C.regular C.extensive C.heyting
    module MD = Sem D.regular D.extensive D.heyting

  field
    cartesianF : CartesianF C.cartesianCategory D.cartesianCategory

  open CartesianF cartesianF public

  field
    mapSub    : ∀ {X} → MC.Sub X → MD.Sub (F₀ X)
    mapSub-≤  : ∀ {X} {S T : MC.Sub X} → S MC.≤ₛ T → mapSub S MD.≤ₛ mapSub T
    mapSub-^* : ∀ {X Y} (f : X C.⇒ Y) (S : MC.Sub Y) →
                mapSub (f MC.^* S) MD.≅ₛ F₁ f MD.^* mapSub S
    mapSub-⊤  : ∀ {X} → mapSub (MC.⊤ₛ {X}) MD.≅ₛ MD.⊤ₛ
    mapSub-⊥  : ∀ {X} → mapSub (MC.⊥ₛ {X}) MD.≅ₛ MD.⊥ₛ
    mapSub-∧  : ∀ {X} (S T : MC.Sub X) →
                mapSub (S MC.∧ₛ T) MD.≅ₛ mapSub S MD.∧ₛ mapSub T
    mapSub-∨  : ∀ {X} (S T : MC.Sub X) →
                mapSub (S MC.∨ₛ T) MD.≅ₛ mapSub S MD.∨ₛ mapSub T
    mapSub-⇨  : ∀ {X} (S T : MC.Sub X) →
                mapSub (S MC.⇨ₛ T) MD.≅ₛ mapSub S MD.⇨ₛ mapSub T
    mapSub-∃  : ∀ {X Y} (f : X C.⇒ Y) (S : MC.Sub X) →
                mapSub (MC.∃ₛ f S) MD.≅ₛ MD.∃ₛ (F₁ f) (mapSub S)
    mapSub-∀  : ∀ {X Y} (f : X C.⇒ Y) (S : MC.Sub X) →
                mapSub (MC.∀ₛ f S) MD.≅ₛ MD.∀ₛ (F₁ f) (mapSub S)
    mapSub-Eq : ∀ {X} →
                mapSub (MC.Eqₛ X) MD.≅ₛ _≅_.from (×-iso X X) MD.^* MD.Eqₛ (F₀ X)

------------------------------------------------------------------------
-- Generic lifting of structures, formulas, models, and homomorphisms

module Lift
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
  -- Quantifier preservation across commuting squares with iso legs

  private
    cancel-to : ∀ {A B Z} (e : _≅_ D.U A B) {g h : Z ⇒ B} →
                _≅_.to e ∘ g ≈ _≅_.to e ∘ h → g ≈ h
    cancel-to e {g} {h} eq =
      ⟺ identityˡ
      ○ (⟺ (Iso.isoʳ (_≅_.iso e)) ⟩∘⟨refl)
      ○ assoc
      ○ (refl⟩∘⟨ eq)
      ○ sym-assoc
      ○ (Iso.isoʳ (_≅_.iso e) ⟩∘⟨refl)
      ○ identityˡ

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

  ----------------------------------------------------------------------
  -- Forcing preservation for all Heyting formulas (directly on _⊩_,
  -- avoiding pullback-along-pow-iso subobject reindexing in the IH)

  open HFm using () renaming (rel to relₕ)

  ⊩-lift : ∀ {s} (S : MC.Struct s) {n} (φ : HFm s n) {Γ} (a : Γ ⇒ MD.⟦ MD.Xs (HF.F₀ (MC.Carrier S)) n ⟧ᶜ) →
           a MD.⊩ MD.⟦ φ ⟧ₕ (liftStruct S)
           ⇔ (_≅_.to (ctx-iso (MC.Carrier S) n) ∘ a) MD.⊩ HF.mapSub (MC.⟦ φ ⟧ₕ S)
  ⊩-lift S ⊤ₕ a = mk⇔
    (λ _ → MD.⊩-≅ {φ = MD.⊤ₛ} {HF.mapSub MC.⊤ₛ} (MD.≅ₛ-sym {x = HF.mapSub MC.⊤ₛ} {MD.⊤ₛ} HF.mapSub-⊤) MD.⊩-⊤)
    (λ _ → MD.⊩-⊤)
  ⊩-lift S ⊥ₕ a = mk⇔
    (λ h → MD.⊩-≅ {φ = MD.⊥ₛ} {HF.mapSub MC.⊥ₛ} (MD.≅ₛ-sym {x = HF.mapSub MC.⊥ₛ} {MD.⊥ₛ} HF.mapSub-⊥)
             (MD.⊩-initial (to MD.⊩-⊥ h)))
    (λ h → from MD.⊩-⊥ (to MD.⊩-⊥ (MD.⊩-≅ {φ = HF.mapSub MC.⊥ₛ} {MD.⊥ₛ} HF.mapSub-⊥ h)))
  ⊩-lift S (φ ∧ₕ ψ) a =
    let A  = MC.⟦ φ ⟧ₕ S
        B  = MC.⟦ ψ ⟧ₕ S
        A′ = MD.⟦ φ ⟧ₕ (liftStruct S)
        B′ = MD.⟦ ψ ⟧ₕ (liftStruct S)
        FA = HF.mapSub A
        FB = HF.mapSub B
    in mk⇔
      (λ h →
        let (h₁ , h₂) = to (MD.⊩-∧ {φ = A′} {B′}) h
        in MD.⊩-≅ {φ = FA MD.∧ₛ FB} {HF.mapSub (A MC.∧ₛ B)}
             (MD.≅ₛ-sym {x = HF.mapSub (A MC.∧ₛ B)} {FA MD.∧ₛ FB} (HF.mapSub-∧ A B))
             (from (MD.⊩-∧ {φ = FA} {FB}) (to (⊩-lift S φ a) h₁ , to (⊩-lift S ψ a) h₂)))
      (λ h →
        let (h₁ , h₂) = to (MD.⊩-∧ {φ = FA} {FB})
                          (MD.⊩-≅ {φ = HF.mapSub (A MC.∧ₛ B)} {FA MD.∧ₛ FB} (HF.mapSub-∧ A B) h)
        in from (MD.⊩-∧ {φ = A′} {B′}) (from (⊩-lift S φ a) h₁ , from (⊩-lift S ψ a) h₂))
  ⊩-lift S (φ ∨ₕ ψ) a =
    let A  = MC.⟦ φ ⟧ₕ S
        B  = MC.⟦ ψ ⟧ₕ S
        A′ = MD.⟦ φ ⟧ₕ (liftStruct S)
        B′ = MD.⟦ ψ ⟧ₕ (liftStruct S)
        FA = HF.mapSub A
        FB = HF.mapSub B
    in mk⇔
      (λ h →
        let (c , l , r) = to (MD.⊩-∨ {φ = A′} {B′}) h
        in MD.⊩-≅ {φ = FA MD.∨ₛ FB} {HF.mapSub (A MC.∨ₛ B)}
             (MD.≅ₛ-sym {x = HF.mapSub (A MC.∨ₛ B)} {FA MD.∨ₛ FB} (HF.mapSub-∨ A B))
             (from (MD.⊩-∨ {φ = FA} {FB})
               (c , MD.⊩-resp-≈ sym-assoc (to (⊩-lift S φ _) l)
                  , MD.⊩-resp-≈ sym-assoc (to (⊩-lift S ψ _) r))))
      (λ h →
        let (c , l , r) = to (MD.⊩-∨ {φ = FA} {FB})
                            (MD.⊩-≅ {φ = HF.mapSub (A MC.∨ₛ B)} {FA MD.∨ₛ FB} (HF.mapSub-∨ A B) h)
        in from (MD.⊩-∨ {φ = A′} {B′})
             (c , from (⊩-lift S φ _) (MD.⊩-resp-≈ assoc l)
                , from (⊩-lift S ψ _) (MD.⊩-resp-≈ assoc r)))
  ⊩-lift S (φ ⇒ₕ ψ) a =
    let A  = MC.⟦ φ ⟧ₕ S
        B  = MC.⟦ ψ ⟧ₕ S
        A′ = MD.⟦ φ ⟧ₕ (liftStruct S)
        B′ = MD.⟦ ψ ⟧ₕ (liftStruct S)
        FA = HF.mapSub A
        FB = HF.mapSub B
    in mk⇔
      (λ h →
        MD.⊩-≅ {φ = FA MD.⇨ₛ FB} {HF.mapSub (A MC.⇨ₛ B)}
          (MD.≅ₛ-sym {x = HF.mapSub (A MC.⇨ₛ B)} {FA MD.⇨ₛ FB} (HF.mapSub-⇨ A B))
          (from (MD.⊩-⇨ {φ = FA} {FB}) λ k x →
            MD.⊩-resp-≈ sym-assoc
              (to (⊩-lift S ψ (a ∘ k))
                (to (MD.⊩-⇨ {φ = A′} {B′}) h k
                  (from (⊩-lift S φ (a ∘ k)) (MD.⊩-resp-≈ assoc x))))))
      (λ h →
        from (MD.⊩-⇨ {φ = A′} {B′}) λ k x →
          from (⊩-lift S ψ (a ∘ k))
            (MD.⊩-resp-≈ assoc
              (to (MD.⊩-⇨ {φ = FA} {FB})
                (MD.⊩-≅ {φ = HF.mapSub (A MC.⇨ₛ B)} {FA MD.⇨ₛ FB} (HF.mapSub-⇨ A B) h) k
                (MD.⊩-resp-≈ sym-assoc (to (⊩-lift S φ (a ∘ k)) x)))))
  ⊩-lift S {n} (∃ₕ φ) a =
    let X  = MC.Carrier S
        e₁ = ctx-iso X (suc n)
        e₂ = ctx-iso X n
        sq = ctx-wk X n
        A  = MC.⟦ φ ⟧ₕ S
        A′ = MD.⟦ φ ⟧ₕ (liftStruct S)
        FA = HF.mapSub A
    in mk⇔
      (λ h →
        let (c , b′ , eq , b′φ) = to (MD.⊩-∃ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′}) h
        in MD.⊩-≅ {φ = MD.∃ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA} {HF.mapSub (MC.∃ₛ (MC.wk {X = X} (MC.Xs X n)) A)}
             (MD.≅ₛ-sym {x = HF.mapSub (MC.∃ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {MD.∃ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
               (HF.mapSub-∃ (MC.wk {X = X} (MC.Xs X n)) A))
             (from (MD.⊩-∃ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA})
               (c , _≅_.to e₁ ∘ b′
                  , (pullˡ sq ○ pullʳ eq ○ sym-assoc)
                  , to (⊩-lift S φ b′) b′φ)))
      (λ h →
        let (c , b , eq , bφ) = to (MD.⊩-∃ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA})
                                  (MD.⊩-≅ {φ = HF.mapSub (MC.∃ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {MD.∃ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
                                    (HF.mapSub-∃ (MC.wk {X = X} (MC.Xs X n)) A) h)
            b′ = _≅_.from e₁ ∘ b
            to-b′ : _≅_.to e₁ ∘ b′ ≈ b
            to-b′ = pullˡ (Iso.isoˡ (_≅_.iso e₁)) ○ identityˡ
            f′-eq = cancel-to e₂ (pullˡ (⟺ sq) ○ pullʳ to-b′ ○ eq ○ assoc)
        in from (MD.⊩-∃ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′})
             (c , b′ , f′-eq , from (⊩-lift S φ b′) (MD.⊩-resp-≈ (⟺ to-b′) bφ)))
  ⊩-lift S {n} (∀ₕ φ) a =
    let X  = MC.Carrier S
        e₁ = ctx-iso X (suc n)
        e₂ = ctx-iso X n
        sq = ctx-wk X n
        A  = MC.⟦ φ ⟧ₕ S
        A′ = MD.⟦ φ ⟧ₕ (liftStruct S)
        FA = HF.mapSub A
    in mk⇔
      (λ h →
        MD.⊩-≅ {φ = MD.∀ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA} {HF.mapSub (MC.∀ₛ (MC.wk {X = X} (MC.Xs X n)) A)}
          (MD.≅ₛ-sym {x = HF.mapSub (MC.∀ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {MD.∀ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
            (HF.mapSub-∀ (MC.wk {X = X} (MC.Xs X n)) A))
          (from (MD.⊩-∀ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA}) λ g b eq →
            let b′ = _≅_.from e₁ ∘ b
                to-b′ : _≅_.to e₁ ∘ b′ ≈ b
                to-b′ = pullˡ (Iso.isoˡ (_≅_.iso e₁)) ○ identityˡ
                f′-eq = cancel-to e₂ (pullˡ (⟺ sq) ○ pullʳ to-b′ ○ eq ○ assoc)
            in MD.⊩-resp-≈ to-b′ (to (⊩-lift S φ b′)
                 (to (MD.⊩-∀ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′}) h g b′ f′-eq))))
      (λ h →
        from (MD.⊩-∀ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′}) λ g b′ eq →
          from (⊩-lift S φ b′)
            (to (MD.⊩-∀ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA})
              (MD.⊩-≅ {φ = HF.mapSub (MC.∀ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {MD.∀ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
                (HF.mapSub-∀ (MC.wk {X = X} (MC.Xs X n)) A) h)
              g (_≅_.to e₁ ∘ b′)
              (pullˡ sq ○ pullʳ eq ○ sym-assoc)))
  ⊩-lift S {n} (s ≐ₕ t) a =
    let X   = MC.Carrier S
        p   = _≅_.to (ctx-iso X n)
        iso = _≅_.from (HF.×-iso X X)
        st  = PC.⟨ MC.⟦ MC.termᶠ S s ⟧ᵗ , MC.⟦ MC.termᶠ S t ⟧ᵗ ⟩
        st′ = PD.⟨ MD.⟦ MD.termᶠ (liftStruct S) s ⟧ᵗ , MD.⟦ MD.termᶠ (liftStruct S) t ⟧ᵗ ⟩
        eq : st′ ≈ (iso ∘ HF.F₁ st) ∘ p
        eq = begin
          PD.⟨ MD.⟦ MD.termᶠ (liftStruct S) s ⟧ᵗ , MD.⟦ MD.termᶠ (liftStruct S) t ⟧ᵗ ⟩
            ≈⟨ PD.⟨⟩-cong₂ (term-lift S s) (term-lift S t) ⟩
          PD.⟨ HF.F₁ (MC.⟦ MC.termᶠ S s ⟧ᵗ) ∘ p , HF.F₁ (MC.⟦ MC.termᶠ S t ⟧ᵗ) ∘ p ⟩
            ≈˘⟨ PD.⟨⟩∘ ⟩
          PD.⟨ HF.F₁ (MC.⟦ MC.termᶠ S s ⟧ᵗ) , HF.F₁ (MC.⟦ MC.termᶠ S t ⟧ᵗ) ⟩ ∘ p
            ≈˘⟨ HF.F-resp-⟨⟩ (MC.⟦ MC.termᶠ S s ⟧ᵗ) (MC.⟦ MC.termᶠ S t ⟧ᵗ) ⟩∘⟨refl ⟩
          (iso ∘ HF.F₁ st) ∘ p ∎
    in mk⇔
      (λ h →
        MD.⊩-≅ {φ = HF.F₁ st MD.^* HF.mapSub (MC.Eqₛ X)} {HF.mapSub (st MC.^* MC.Eqₛ X)}
          (MD.≅ₛ-sym {x = HF.mapSub (st MC.^* MC.Eqₛ X)} {HF.F₁ st MD.^* HF.mapSub (MC.Eqₛ X)}
            (HF.mapSub-^* st (MC.Eqₛ X)))
          (from (MD.⊩-^* (HF.F₁ st) {HF.mapSub (MC.Eqₛ X)})
            (MD.⊩-≅ {φ = iso MD.^* MD.Eqₛ (HF.F₀ X)} {HF.mapSub (MC.Eqₛ X)}
              (MD.≅ₛ-sym {x = HF.mapSub (MC.Eqₛ X)} {iso MD.^* MD.Eqₛ (HF.F₀ X)} HF.mapSub-Eq)
              (from (MD.⊩-^* iso {MD.Eqₛ (HF.F₀ X)})
                (MD.⊩-resp-≈ {φ = MD.Eqₛ (HF.F₀ X)} ((eq ⟩∘⟨refl) ○ assoc ○ assoc)
                  (to (MD.⊩-^* st′ {MD.Eqₛ (HF.F₀ X)}) h))))))
      (λ h →
        from (MD.⊩-^* st′ {MD.Eqₛ (HF.F₀ X)})
          (MD.⊩-resp-≈ {φ = MD.Eqₛ (HF.F₀ X)} (sym-assoc ○ sym-assoc ○ (⟺ eq ⟩∘⟨refl))
            (to (MD.⊩-^* iso {MD.Eqₛ (HF.F₀ X)})
              (MD.⊩-≅ {φ = HF.mapSub (MC.Eqₛ X)} {iso MD.^* MD.Eqₛ (HF.F₀ X)} HF.mapSub-Eq
                (to (MD.⊩-^* (HF.F₁ st) {HF.mapSub (MC.Eqₛ X)})
                  (MD.⊩-≅ {φ = HF.mapSub (st MC.^* MC.Eqₛ X)} {HF.F₁ st MD.^* HF.mapSub (MC.Eqₛ X)}
                    (HF.mapSub-^* st (MC.Eqₛ X)) h))))))
  ⊩-lift {s} S {n} (relₕ r ts) a =
    let X  = MC.Carrier S
        k  = relArity s r
        p  = _≅_.to (ctx-iso X n)
        q  = _≅_.to (pow-iso X k)
        R  = MC.Struct.rel S r
        FR = HF.mapSub R
        xsC = MC.⟨⟩ᵗˢ (MC.termsᶠ S ts) MC.idᵉ
        xsD = MD.⟨⟩ᵗˢ (MD.termsᶠ (liftStruct S) ts) MD.idᵉ
        g  = MC.⟦ MC.tupleᵗ (MC.termsᶠ S ts) ⟧ᵗ
        g′ = MD.⟦ MD.tupleᵗ (MD.termsᶠ (liftStruct S) ts) ⟧ᵗ
        eq : q ∘ g′ ≈ HF.F₁ g ∘ p
        eq = begin
          q ∘ g′
            ≈⟨ refl⟩∘⟨ MD.tupleᵗ-⟨⟩ (MD.termsᶠ (liftStruct S) ts) MD.idᵉ ⟩
          q ∘ MD.tuple xsD
            ≈⟨ refl⟩∘⟨ (MD.tuple-cong (terms-lift S ts) ○ ⟺ (tuple-∘ (Vec.map HF.F₁ xsC) p)) ⟩
          q ∘ (MD.tuple (Vec.map HF.F₁ xsC) ∘ p)
            ≈⟨ sym-assoc ○ (pow-to-tuple xsC ⟩∘⟨refl) ⟩
          HF.F₁ (MC.tuple xsC) ∘ p
            ≈˘⟨ HF.F-resp-≈ (MC.tupleᵗ-⟨⟩ (MC.termsᶠ S ts) MC.idᵉ) ⟩∘⟨refl ⟩
          HF.F₁ g ∘ p ∎
    in mk⇔
      (λ h →
        MD.⊩-≅ {φ = HF.F₁ g MD.^* FR} {HF.mapSub (g MC.^* R)}
          (MD.≅ₛ-sym {x = HF.mapSub (g MC.^* R)} {HF.F₁ g MD.^* FR} (HF.mapSub-^* g R))
          (from (MD.⊩-^* (HF.F₁ g) {FR})
            (MD.⊩-resp-≈ {φ = FR} (sym-assoc ○ (eq ⟩∘⟨refl) ○ assoc)
              (to (MD.⊩-^* q {FR}) (to (MD.⊩-^* g′ {q MD.^* FR}) h)))))
      (λ h →
        from (MD.⊩-^* g′ {q MD.^* FR})
          (from (MD.⊩-^* q {FR})
            (MD.⊩-resp-≈ {φ = FR} (sym-assoc ○ (⟺ eq ⟩∘⟨refl) ○ assoc)
              (to (MD.⊩-^* (HF.F₁ g) {FR})
                (MD.⊩-≅ {φ = HF.mapSub (g MC.^* R)} {HF.F₁ g MD.^* FR} (HF.mapSub-^* g R) h)))))

  ----------------------------------------------------------------------
  -- Lifting models, homomorphisms, and the functor Models C T → Models D T

  liftModel : ∀ {T} → MC.Model T → MD.Model T
  liftModel {T} M = record
    { struct    = liftStruct (MC.struct M)
    ; satisfies = λ a →
        let S = MC.struct M
            A = MD.⟦ ant T a ⟧ₕ (liftStruct S)
            B = MD.⟦ cons T a ⟧ₕ (liftStruct S)
        in MD.⊩⇒≤ {φ = A} {B}
             (from (⊩-lift S (cons T a) (MD.ιₛ A))
               (MD.⊩-≤ (HF.mapSub-≤ (MC.satisfies M a))
                 (to (⊩-lift S (ant T a) (MD.ιₛ A)) (MD.⊩-ι A))))
    }

  liftHom : ∀ {T} {M N : MC.Model T} → MC.Model⇒ M N → MD.Model⇒ (liftModel M) (liftModel N)
  liftHom {T} {M} {N} f = record
    { arr          = HF.F₁ (MC.arr f)
    ; preserves-op = λ o →
        let k = opArity (sig T) o
            X = MC.Carrier (MC.struct M)
            Y = MC.Carrier (MC.struct N)
        in begin
        HF.F₁ (MC.arr f) ∘ HF.F₁ (MC.op (MC.struct M) o) ∘ _≅_.to (pow-iso X k)
          ≈⟨ pullˡ (⟺ HF.homomorphism) ⟩
        HF.F₁ (MC.arr f C.∘ MC.op (MC.struct M) o) ∘ _≅_.to (pow-iso X k)
          ≈⟨ HF.F-resp-≈ (MC.preserves-op f o) ⟩∘⟨refl ⟩
        HF.F₁ (MC.op (MC.struct N) o C.∘ (MC.arr f MC.^₁ k)) ∘ _≅_.to (pow-iso X k)
          ≈⟨ (HF.homomorphism ⟩∘⟨refl) ○ assoc ⟩
        HF.F₁ (MC.op (MC.struct N) o) ∘ HF.F₁ (MC.arr f MC.^₁ k) ∘ _≅_.to (pow-iso X k)
          ≈⟨ refl⟩∘⟨ pow-iso-to-^₁ {n = k} (MC.arr f) ⟩
        HF.F₁ (MC.op (MC.struct N) o) ∘ _≅_.to (pow-iso Y k) ∘ (HF.F₁ (MC.arr f) MD.^₁ k)
          ≈⟨ sym-assoc ⟩
        (HF.F₁ (MC.op (MC.struct N) o) ∘ _≅_.to (pow-iso Y k)) ∘ (HF.F₁ (MC.arr f) MD.^₁ k) ∎
    ; preserves-rel = λ r →
        let k   = relArity (sig T) r
            X   = MC.Carrier (MC.struct M)
            Y   = MC.Carrier (MC.struct N)
            pX  = _≅_.to (pow-iso X k)
            pY  = _≅_.to (pow-iso Y k)
            Rₘ  = MC.Struct.rel (MC.struct M) r
            Rₙ  = MC.Struct.rel (MC.struct N) r
            fk  = MC.arr f MC.^₁ k
            fk′ = HF.F₁ (MC.arr f) MD.^₁ k
        in MD.⊩⇒≤ {φ = pX MD.^* HF.mapSub Rₘ} {fk′ MD.^* (pY MD.^* HF.mapSub Rₙ)}
             (from (MD.⊩-^* fk′ {pY MD.^* HF.mapSub Rₙ})
               (from (MD.⊩-^* pY {HF.mapSub Rₙ})
                 (MD.⊩-resp-≈ (sym-assoc ○ (pow-iso-to-^₁ {n = k} (MC.arr f) ⟩∘⟨refl) ○ assoc)
                   (to (MD.⊩-^* (HF.F₁ fk) {HF.mapSub Rₙ})
                     (MD.⊩-≅ (HF.mapSub-^* fk Rₙ)
                       (MD.⊩-≤ (HF.mapSub-≤ (MC.preserves-rel f r))
                         (to (MD.⊩-^* pX {HF.mapSub Rₘ}) (MD.⊩-ι (pX MD.^* HF.mapSub Rₘ)))))))))
    }

  liftModels : (T : HTheory) → Functor (MC.Models T) (MD.Models T)
  liftModels T = record
    { F₀           = liftModel
    ; F₁           = liftHom
    ; identity     = HF.identity
    ; homomorphism = HF.homomorphism
    ; F-resp-≈     = HF.F-resp-≈
    }

