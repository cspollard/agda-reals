{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Coherent and Heyting categories, and the functors between them
-- (see Functorial).
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Heyting.HeytingFunctor where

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
open import Categories.Object.Algebra.Pilot.Heyting.Syntax using (HFrag; coh; hey)
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core

open Equivalence using (to; from)

------------------------------------------------------------------------
-- Heyting categories and Heyting functors

record CoherentCategory o ℓ e : Set (lsuc (o ⊔ ℓ ⊔ e)) where
  field
    U         : Category o ℓ e
    regular   : Regular U
    extensive : Extensive U

  open Category U public hiding (op)

  cartesian : Cartesian U
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

  cartesianCategory : CartesianCategory o ℓ e
  cartesianCategory = record { U = U ; cartesian = cartesian }

  products = Cartesian.products cartesian
  terminal = Cartesian.terminal cartesian

-- A coherent category with Heyting subobjects.
record HeytingCategory o ℓ e : Set (lsuc (o ⊔ ℓ ⊔ e)) where
  field
    coherent : CoherentCategory o ℓ e

  open CoherentCategory coherent public

  field
    heyting : HSub.HeytingSubobjects regular extensive

-- Coherent functors: finite limits (cartesian), and subobject lifting
-- preserving pullback, ⊤, ⊥, ∧, ∨, ∃ and equality.
record CoherentF {o ℓ e o′ ℓ′ e′ : Level}
                 (C : CoherentCategory o ℓ e)
                 (D : CoherentCategory o′ ℓ′ e′)
                 : Set (lsuc (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′)) where
  private
    module C  = CoherentCategory C
    module D  = CoherentCategory D
    module MC = Core C.regular C.extensive
    module MD = Core D.regular D.extensive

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
    mapSub-∃  : ∀ {X Y} (f : X C.⇒ Y) (S : MC.Sub X) →
                mapSub (MC.∃ₛ f S) MD.≅ₛ MD.∃ₛ (F₁ f) (mapSub S)
    mapSub-Eq : ∀ {X} →
                mapSub (MC.Eqₛ X) MD.≅ₛ _≅_.from (×-iso X X) MD.^* MD.Eqₛ (F₀ X)

-- The extra preservation a coherent functor needs on Heyting subobjects:
-- ⇨ and ∀.
record HeytingExt {o ℓ e o′ ℓ′ e′ : Level}
                  {C : CoherentCategory o ℓ e}
                  {D : CoherentCategory o′ ℓ′ e′}
                  (CF : CoherentF C D)
                  (hC : HSub.HeytingSubobjects (CoherentCategory.regular C) (CoherentCategory.extensive C))
                  (hD : HSub.HeytingSubobjects (CoherentCategory.regular D) (CoherentCategory.extensive D))
                  : Set (lsuc (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′)) where
  private
    module C  = CoherentCategory C
    module D  = CoherentCategory D
    module MC = Core C.regular C.extensive
    module MD = Core D.regular D.extensive
    module HC = HSub.HeytingSubobjects-Properties C.regular C.extensive hC
    module HD = HSub.HeytingSubobjects-Properties D.regular D.extensive hD
    module SC = HSub.HeytingSubobjects hC
    module SD = HSub.HeytingSubobjects hD
    module CF = CoherentF CF

  field
    mapSub-⇨ : ∀ {X} (S T : MC.Sub X) →
               CF.mapSub (S HC.⇨ₛ T) MD.≅ₛ CF.mapSub S HD.⇨ₛ CF.mapSub T
    mapSub-∀ : ∀ {X Y} (f : X C.⇒ Y) (S : MC.Sub X) →
               CF.mapSub (SC.∀ₛ f S) MD.≅ₛ SD.∀ₛ (CF.F₁ f) (CF.mapSub S)

-- A Heyting functor: a coherent functor with the extra preservation.
record HeytingF {o ℓ e o′ ℓ′ e′ : Level}
                (C : HeytingCategory o ℓ e)
                (D : HeytingCategory o′ ℓ′ e′)
                : Set (lsuc (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′)) where
  private
    module C = HeytingCategory C
    module D = HeytingCategory D

  field
    coherentF : CoherentF C.coherent D.coherent
    ext       : HeytingExt coherentF C.heyting D.heyting

  open CoherentF coherentF public

-- Evidence that a coherent functor respects the evidence of a syntactic
-- fragment on both sides: nothing for coherent formulas, the extra
-- Heyting preservation for Heyting ones.
data FEv {o ℓ e o′ ℓ′ e′ : Level}
         {C : CoherentCategory o ℓ e} {D : CoherentCategory o′ ℓ′ e′}
         (CF : CoherentF C D)
         : ∀ {fr} → Core.Ev (CoherentCategory.regular C) (CoherentCategory.extensive C) fr →
                    Core.Ev (CoherentCategory.regular D) (CoherentCategory.extensive D) fr → Set
         (lsuc (o ⊔ ℓ ⊔ e ⊔ o′ ⊔ ℓ′ ⊔ e′)) where
  cohᶠ : FEv CF Core.cohᵉ Core.cohᵉ
  heyᶠ : ∀ {hC hD} → HeytingExt CF hC hD → FEv CF (Core.heyᵉ hC) (Core.heyᵉ hD)
