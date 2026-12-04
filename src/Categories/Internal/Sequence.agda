{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sequence objects, effective quotients and countable choice, in
-- Kripke–Joyal form (M8).
--
-- SequenceObject X is the exponential X^N: maps Γ × N ⇒ X are the same
-- as maps Γ ⇒ X^N (curry, uncurried by ev). Any exponential X^N in a
-- cartesian closed category gives one.
--
-- A quotient of X by an equivalence relation E ⊆ X × X (reflexive,
-- symmetric, transitive at every stage) is a regular epi q : X ⇒ X/E
-- whose kernel is E (effective). In an exact category every
-- equivalence relation has one.
--
-- Countable choice: a cover of Γ × N splits, fibrewise, on a cover of Γ
-- (internally, ∀n ∃x. φ ⇒ ∃f ∀n. φ[f n/x]). It holds in Setoids but
-- not in every topos.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.Sequence
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax)
open import Function.Bundles using (_⇔_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)

open import Categories.Internal.Logic regular extensive

open Category 𝒞
open BinaryProducts (Cartesian.products (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  using (⟨_,_⟩; _⁂_) renaming (_×_ to _×ᶜ_)
open ParametrizedNNO pnno using (N)
open Cover using (Γ′; cover)

private
  variable
    Γ X : Obj

------------------------------------------------------------------------
-- The object of sequences X^N

record SequenceObject (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    S        : Obj
    ev       : S ×ᶜ N ⇒ X
    curry    : Γ ×ᶜ N ⇒ X → Γ ⇒ S
    ev-curry : ∀ (f : Γ ×ᶜ N ⇒ X) → ev ∘ (curry f ⁂ id) ≈ f
    ev-ext   : ∀ {a b : Γ ⇒ S} → ev ∘ (a ⁂ id) ≈ ev ∘ (b ⁂ id) → a ≈ b

------------------------------------------------------------------------
-- Effective quotients

record IsEquivalenceₛ {X} (E : Sub (X ×ᶜ X)) : Set (o ⊔ ℓ ⊔ e) where
  field
    reflₛ  : ∀ (x : Γ ⇒ X) → ⟨ x , x ⟩ ⊩ E
    symₛ   : ∀ {x y : Γ ⇒ X} → ⟨ x , y ⟩ ⊩ E → ⟨ y , x ⟩ ⊩ E
    transₛ : ∀ {x y z : Γ ⇒ X} → ⟨ x , y ⟩ ⊩ E → ⟨ y , z ⟩ ⊩ E → ⟨ x , z ⟩ ⊩ E

record Quotient {X} (E : Sub (X ×ᶜ X)) : Set (o ⊔ ℓ ⊔ e) where
  field
    X/E       : Obj
    q         : X ⇒ X/E
    q-epi     : RegularEpi q
    effective : ∀ {x y : Γ ⇒ X} → q ∘ x ≈ q ∘ y ⇔ ⟨ x , y ⟩ ⊩ E

EffectiveQuotients : Set (o ⊔ ℓ ⊔ e)
EffectiveQuotients = ∀ {X} (E : Sub (X ×ᶜ X)) → IsEquivalenceₛ E → Quotient E

------------------------------------------------------------------------
-- Countable choice

CountableChoice : Set (o ⊔ ℓ ⊔ e)
CountableChoice = ∀ {Γ} (c : Cover (Γ ×ᶜ N)) →
  Locally (λ {Δ} (k : Δ ⇒ Γ) → Σ[ s ∈ Δ ×ᶜ N ⇒ Γ′ c ] cover c ∘ s ≈ k ⁂ id)
