{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Trial (M23, item 5): what Categories.Internal.Proof.Named lacks when
-- subobjects are built with ∧ₛ, ∨ₛ, f ^* and ∃ₛ f rather than given:
-- membership in them, as lemmas. Each is a forcing clause of
-- Categories.Internal.Logic, stated once.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Membership
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open import Categories.Internal.Term (FinitelyComplete.cartesian (Regular.finitely-complete regular)) using (_⊚_)

open Category 𝒞
open Equivalence using (to; from)

private
  variable
    X Y : Obj

module _ (S T : Sub X) where
  ∈-∧⁻ ∈-∧⁺ ∈-∨⁻ ∈-∨⁺ : Lemma
  ∈-∧⁻ = fact (∙ ▹ X) (λ x → x ∈ⱽ (S ∧ₛ T) ⟹ x ∈ⱽ S ∧ⱽ x ∈ⱽ T) refl λ x → to (⊩-∧ {φ = S} {T})
  ∈-∧⁺ = fact (∙ ▹ X) (λ x → x ∈ⱽ S & x ∈ⱽ T ⟹ x ∈ⱽ (S ∧ₛ T)) refl λ x → from (⊩-∧ {φ = S} {T})
  ∈-∨⁻ = fact (∙ ▹ X) (λ x → x ∈ⱽ (S ∨ₛ T) ⟹ x ∈ⱽ S ∨ⱽ x ∈ⱽ T) refl λ x → to (⊩-∨ {φ = S} {T})
  ∈-∨⁺ = fact (∙ ▹ X) (λ x → x ∈ⱽ S ∨ⱽ x ∈ⱽ T ⟹ x ∈ⱽ (S ∨ₛ T)) refl λ x → from (⊩-∨ {φ = S} {T})

module _ (f : X ⇒ Y) where
  ∈-^*⁻ ∈-^*⁺ : Sub Y → Lemma
  ∈-^*⁻ T = fact (∙ ▹ X) (λ x → x ∈ⱽ (f ^* T) ⟹ (f ⊚ x) ∈ⱽ T) refl λ x → to (⊩-^* f {T})
  ∈-^*⁺ T = fact (∙ ▹ X) (λ x → (f ⊚ x) ∈ⱽ T ⟹ x ∈ⱽ (f ^* T)) refl λ x → from (⊩-^* f {T})

  ∈-∃⁻ ∈-∃⁺ : Sub X → Lemma
  ∈-∃⁻ S = fact (∙ ▹ Y) (λ y → y ∈ⱽ (∃ₛ f S) ⟹ ∃[ x ∶ X ] ((f ⊚ x) ≐ⱽ y ∧ⱽ x ∈ⱽ S)) refl
    λ y → ⊩-∃-elim f {S}
  ∈-∃⁺ S = fact (∙ ▹ X) (λ x → x ∈ⱽ S ⟹ (f ⊚ x) ∈ⱽ (∃ₛ f S)) refl λ x → ⊩-∃-intro f {S}
