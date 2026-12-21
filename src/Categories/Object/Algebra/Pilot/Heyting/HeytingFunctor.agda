{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Heyting categories and Heyting functors (see Functorial).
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
