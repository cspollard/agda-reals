{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Wrappers equivalence, read in a Heyting category. Wrappers needs
-- only a regular extensive category (OrderedFieldN: ¬ as refutation);
-- here, with Heyting subobjects, the same ordered fields are also the
-- models of the Heyting theory OrderedFieldT = N→heyT OrderedFieldN, by
-- composing with Negative.Heyting.NModels≃Models. Also a theory morphism
-- CommRingT⁺ ⇛ OrderedFieldT with a derived axiom.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Internal.Subobject.Heyting as HSub using ()

module Categories.Object.Algebra.Pilot.Heyting.WrappersHeyting
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (H : HSub.HeytingSubobjects regular extensive) where

open import Data.Vec.Base using ([]; _∷_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Equivalence using (StrongEquivalence) renaming (trans to transᴱ)
open import Categories.Object.OrderedField regular extensive using (CommutativeRing)

open import Categories.Object.Algebra.Pilot.Heyting.Syntax
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
open Core regular extensive using (heyᵉ)
open import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive hey (heyᵉ H)
open import Categories.Object.Algebra.Pilot.Heyting.Examples
open import Categories.Object.Algebra.Pilot.Heyting.Wrappers regular extensive
  using (OrderedFields; OrderedFields≃Models; modelRing)
open import Categories.Object.Algebra.Pilot.Heyting.Negative.Heyting regular extensive H
  using (NModels≃Models; fromHey)

------------------------------------------------------------------------
-- Ordered field objects are the models of the Heyting theory

OrderedFields≃HeytingModels : StrongEquivalence OrderedFields (Models OrderedFieldT)
OrderedFields≃HeytingModels = transᴱ OrderedFields≃Models (NModels≃Models OrderedFieldN)

------------------------------------------------------------------------
-- A theory morphism with a derived axiom: CommRingT⁺ (CommRingT plus
-- distribʳ) ⇛ OrderedFieldT. distribʳ is not an axiom of OrderedFieldT;
-- it holds in every model, proved through the model's ring.

CommRingT⁺⇛OrderedFieldT : coh→heyT CommRingT⁺ ⇛ OrderedFieldT
CommRingT⁺⇛OrderedFieldT = mk⇛ CommRingSig↪OrderedFieldSig λ M → λ where
    (base r-+-assoc)     → satisfiesₖ M f-+-assoc
    (base r-+-identityˡ) → satisfiesₖ M f-+-identityˡ
    (base r-+-identityʳ) → satisfiesₖ M f-+-identityʳ
    (base r-inverseˡ)    → satisfiesₖ M f-inverseˡ
    (base r-inverseʳ)    → satisfiesₖ M f-inverseʳ
    (base r-+-comm)      → satisfiesₖ M f-+-comm
    (base r-·-assoc)     → satisfiesₖ M f-·-assoc
    (base r-·-identityˡ) → satisfiesₖ M f-·-identityˡ
    (base r-·-identityʳ) → satisfiesₖ M f-·-identityʳ
    (base r-·-comm)      → satisfiesₖ M f-·-comm
    (base r-distribˡ)    → satisfiesₖ M f-distribˡ
    r-distribʳ (x ∷ y ∷ z ∷ []) _ →
      CommutativeRingᴬ.distribʳ (CommutativeRing.homRing (modelRing (fromHey M)) _) x y z
