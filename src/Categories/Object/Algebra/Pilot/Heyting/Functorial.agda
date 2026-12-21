{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Functoriality for free: every coherent functor (a cartesian functor
-- with subobject lifting preserving ^*, ⊤, ⊥, ∧, ∨, ∃, Eq) lifts models
-- and homomorphisms of any coherent theory T, and every Heyting functor
-- (additionally preserving ⇨ and ∀) those of any Heyting theory,
-- yielding a functor Models C T → Models D T.
--
-- Split for speed: HeytingFunctor (the categories and functors), Functorial.Terms
-- (context isomorphisms, term lifting), Functorial.Forcing (⊩-lift).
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
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core

open Equivalence using (to; from)

open import Categories.Object.Algebra.Pilot.Heyting.HeytingFunctor public
import Categories.Object.Algebra.Pilot.Heyting.Functorial.Terms as Terms
import Categories.Object.Algebra.Pilot.Heyting.Functorial.Forcing as Forcing

-- Lifting along a coherent functor, for the fragment fr of the theories
-- and evidence fe that the functor respects it (cohᶠ, or heyᶠ for a
-- Heyting functor's extra preservation).
module Lift
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : CoherentCategory o ℓ e)
  (D : CoherentCategory o′ ℓ′ e′)
  (HF : CoherentF C D)
  (fr : HFrag)
  {evC : Core.Ev (CoherentCategory.regular C) (CoherentCategory.extensive C) fr}
  {evD : Core.Ev (CoherentCategory.regular D) (CoherentCategory.extensive D) fr}
  (fe : FEv HF evC evD) where

  private
    module C   = CoherentCategory C
    module D   = CoherentCategory D
    module PC  = BinaryProducts C.products
    module PD  = BinaryProducts D.products
    module TC  = Terminal C.terminal
    module TD  = Terminal D.terminal
    module HF  = CoherentF HF
    module MC  = Sem C.regular C.extensive fr evC
    module MD  = Sem D.regular D.extensive fr evD
    module DC  = MR D.U

  open Category D.U using (Obj; _⇒_; _≈_; _∘_; id; assoc; sym-assoc; identityˡ; identityʳ; module HomReasoning)
  open HomReasoning
  open DC

  open Terms C D HF public
  open Forcing C D HF using (⊩-lift)

  ----------------------------------------------------------------------
  -- Lifting models, homomorphisms, and the functor Models C T → Models D T

  liftModel : ∀ {T : HTheory fr} → MC.Model T → MD.Model T
  liftModel {T} M = record
    { struct    = liftStruct (MC.struct M)
    ; satisfies = λ a →
        let S = MC.struct M
            A = MD.⟦ ant T a ⟧ₕ (liftStruct S)
            B = MD.⟦ cons T a ⟧ₕ (liftStruct S)
        in MD.⊩⇒≤ {φ = A} {B}
             (from (⊩-lift fe S (cons T a) (MD.ιₛ A))
               (MD.⊩-≤ (HF.mapSub-≤ (MC.satisfies M a))
                 (to (⊩-lift fe S (ant T a) (MD.ιₛ A)) (MD.⊩-ι A))))
    }

  liftHom : ∀ {T : HTheory fr} {M N : MC.Model T} → MC.Model⇒ M N → MD.Model⇒ (liftModel M) (liftModel N)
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

  liftModels : (T : HTheory fr) → Functor (MC.Models T) (MD.Models T)
  liftModels T = record
    { F₀           = liftModel
    ; F₁           = liftHom
    ; identity     = HF.identity
    ; homomorphism = HF.homomorphism
    ; F-resp-≈     = HF.F-resp-≈
    }



-- The two instances.
module Coherent
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : CoherentCategory o ℓ e)
  (D : CoherentCategory o′ ℓ′ e′)
  (HF : CoherentF C D) =
  Lift C D HF coh cohᶠ

module Heyting
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : HeytingCategory o ℓ e)
  (D : HeytingCategory o′ ℓ′ e′)
  (HF : HeytingF C D) =
  Lift (HeytingCategory.coherent C) (HeytingCategory.coherent D) (HeytingF.coherentF HF)
       hey (heyᶠ (HeytingF.ext HF))
