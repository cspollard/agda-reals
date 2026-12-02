{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- The subobject lattice of a regular extensive category (Johnstone,
-- Elephant A1.3–A1.4).
--
-- Subobjects are agda-categories' `Subobjects` poset. Meets and
-- reindexing f^* are pullbacks, ∃_f is the image of a composite, joins
-- are images of coproducts, and ⊥ is the (strict) initial object.
-- Extensivity makes joins stable under pullback, so a regular extensive
-- category is coherent: each Sub X is a distributive lattice and f^*
-- preserves the structure.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Subobject.Lattice
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ; Σ-syntax; proj₁; proj₂)
open import Function.Bundles using (_⇔_)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.Lattice using (IsBoundedLattice; IsDistributiveLattice)

open import Categories.Morphism 𝒞 using (_↣_)
open import Categories.Object.Subobject 𝒞 using (Subobjects)
open import Categories.Diagram.Pullback 𝒞 using (Pullback)

open Category 𝒞
open _↣_

private
  variable
    X Y Z : Obj

------------------------------------------------------------------------
-- Subobjects

-- The carrier of agda-categories' poset; it is definitionally
-- Σ[ A ∈ Obj ] (A ↣ X), so the projections below compute.
Sub : Obj → Set (o ⊔ ℓ ⊔ e)
Sub X = Poset.Carrier (Subobjects X)

domₛ : Sub X → Obj
domₛ = proj₁

ιₛ : (S : Sub X) → domₛ S ⇒ X
ιₛ S = mor (proj₂ S)

infix 4 _≤ₛ_ _≅ₛ_

_≤ₛ_ : Sub X → Sub X → Set (ℓ ⊔ e)
_≤ₛ_ {X} = Poset._≤_ (Subobjects X)

_≅ₛ_ : Sub X → Sub X → Set (ℓ ⊔ e)
_≅ₛ_ {X} = Poset._≈_ (Subobjects X)

------------------------------------------------------------------------
-- Operations

infixr 7 _∧ₛ_
infixr 6 _∨ₛ_
infixr 8 _^*_

-- Top: the identity.
⊤ₛ : Sub X
⊤ₛ = {!!}

-- Reindexing (pullback) along f.
_^*_ : (f : X ⇒ Y) → Sub Y → Sub X
_^*_ = {!!}

-- Meet: pullback of one mono along the other.
_∧ₛ_ : Sub X → Sub X → Sub X
_∧ₛ_ = {!!}

-- Existential quantification: the image of f ∘ ιₛ S.
∃ₛ : (f : X ⇒ Y) → Sub X → Sub Y
∃ₛ = {!!}

-- Bottom: the initial object.
⊥ₛ : Sub X
⊥ₛ = {!!}

-- Join: the image of [ ιₛ S , ιₛ T ] : S + T ⇒ X.
_∨ₛ_ : Sub X → Sub X → Sub X
_∨ₛ_ = {!!}

------------------------------------------------------------------------
-- Reindexing is functorial and monotone

^*-mono : ∀ (f : X ⇒ Y) {S T} → S ≤ₛ T → f ^* S ≤ₛ f ^* T
^*-mono = {!!}

^*-id : ∀ {S : Sub X} → id ^* S ≅ₛ S
^*-id = {!!}

^*-∘ : ∀ (f : X ⇒ Y) (g : Y ⇒ Z) {S} → (g ∘ f) ^* S ≅ₛ f ^* (g ^* S)
^*-∘ = {!!}

------------------------------------------------------------------------
-- Lattice structure (Elephant A1.4.2)

Sub-isBoundedLattice : IsBoundedLattice (_≅ₛ_ {X}) _≤ₛ_ _∨ₛ_ _∧ₛ_ ⊤ₛ ⊥ₛ
Sub-isBoundedLattice = {!!}

Sub-isDistributiveLattice : IsDistributiveLattice (_≅ₛ_ {X}) _≤ₛ_ _∨ₛ_ _∧ₛ_
Sub-isDistributiveLattice = {!!}

------------------------------------------------------------------------
-- Stability under reindexing (coherence)

^*-⊤ : ∀ (f : X ⇒ Y) → f ^* ⊤ₛ ≅ₛ ⊤ₛ
^*-⊤ = {!!}

^*-∧ : ∀ (f : X ⇒ Y) {S T} → f ^* (S ∧ₛ T) ≅ₛ f ^* S ∧ₛ f ^* T
^*-∧ = {!!}

^*-⊥ : ∀ (f : X ⇒ Y) → f ^* ⊥ₛ ≅ₛ ⊥ₛ
^*-⊥ = {!!}

^*-∨ : ∀ (f : X ⇒ Y) {S T} → f ^* (S ∨ₛ T) ≅ₛ f ^* S ∨ₛ f ^* T
^*-∨ = {!!}

------------------------------------------------------------------------
-- ∃ (Elephant A1.3.3, A1.4.3)

-- ∃_f ⊣ f^*
∃⊣^* : ∀ (f : X ⇒ Y) {S T} → ∃ₛ f S ≤ₛ T ⇔ S ≤ₛ f ^* T
∃⊣^* = {!!}

-- Frobenius reciprocity
∃-Frobenius : ∀ (f : X ⇒ Y) {S T} → ∃ₛ f (S ∧ₛ f ^* T) ≅ₛ ∃ₛ f S ∧ₛ T
∃-Frobenius = {!!}

-- Beck–Chevalley: images are stable under pullback.
∃-Beck–Chevalley : ∀ {A B C} {f : A ⇒ B} {g : C ⇒ B} (p : Pullback f g) {S} →
                   g ^* ∃ₛ f S ≅ₛ ∃ₛ (Pullback.p₂ p) (Pullback.p₁ p ^* S)
∃-Beck–Chevalley = {!!}
