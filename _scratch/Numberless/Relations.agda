{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Trial (M23, item 5): Categories.Internal.Proof.Named in a regular
-- extensive category with nothing else assumed: no rationals, ordered
-- field or natural numbers, and nothing imported from src/.
--
-- 1. Composition of relations distributes over union (Freyd–Scedrov,
--    Categories, Allegories, 2.2: distributive allegories). One
--    direction needs ∃ and a case split. At elements: RelationsElements.
-- 2. Frobenius reciprocity (Elephant A1.3.3), and
-- 3. ∧ distributes over ∨ (Elephant A1.4.2). At elements: ∃-Frobenius
--    and ∧-distribˡ-∨ in Categories.Internal.Subobject.Lattice.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Relations
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive
  using (Sub; ⊩-later; pureᴸ; _≅ₛ_; ≤ₛ-antisym; ⊩-ext; _∧ₛ_; _∨ₛ_; _^*_; ∃ₛ)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open import Compose regular extensive
open import Membership regular extensive

open Category 𝒞
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩; _⊚_)
open BinaryProducts (Cartesian.products cartesian) using () renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)

private
  variable
    X Y Z : Obj

infix 5.5 _[_,_]
_[_,_] : Sub (X ×ᶜ Y) → Tmⱽ X → Tmⱽ Y → Fmⱽ
R [ x , y ] = ‵⟨ x , y ⟩ ∈ⱽ R

------------------------------------------------------------------------
-- The statements

⨾-distribˡ-∨ : (R : Sub (X ×ᶜ Y)) (S T : Sub (Y ×ᶜ Z)) → R ⨾ (S ∨ₛ T) ≅ₛ (R ⨾ S) ∨ₛ (R ⨾ T)
Frobenius    : (f : X ⇒ Y) (S : Sub X) (T : Sub Y) → ∃ₛ f (S ∧ₛ f ^* T) ≅ₛ ∃ₛ f S ∧ₛ T
∧-distribˡ-∨ : (φ ψ χ : Sub X) → φ ∧ₛ (ψ ∨ₛ χ) ≅ₛ (φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)

------------------------------------------------------------------------
-- 1. Relations

module _ {R : Sub (X ×ᶜ Y)} {S : Sub (Y ×ᶜ Z)} where
  ⨾-split ⨾-join : Lemma
  ⨾-split = fact (∙ ▹ X ▹ Z) (λ x z → (R ⨾ S) [ x , z ] ⟹ ∃[ y ∶ Y ] (R [ x , y ] ∧ⱽ S [ y , z ])) refl
    λ x z → to (⊩-⨾ R S)
  ⨾-join = fact (∙ ▹ X ▹ Y ▹ Z) (λ x y z → R [ x , y ] & S [ y , z ] ⟹ (R ⨾ S) [ x , z ]) refl
    λ x y z (xy , yz) → from (⊩-⨾ R S) (pureᴸ
      (y ∘ id , ⊩-later {φ = R} id xy , ⊩-later {φ = S} id yz))

module _ (R : Sub (X ×ᶜ Y)) (S T : Sub (Y ×ᶜ Z)) where
  ⨾-∨⇒ ⨾-∨⇐ : Lemma
  ⨾-∨⇒ = prove (∙ ▹ X ▹ Z) (λ x z → (R ⨾ (S ∨ₛ T)) [ x , z ] ⟹ ((R ⨾ S) ∨ₛ (R ⨾ T)) [ x , z ])
    (λ { x z xz → do
      (y , xy , yz) ← get ⨾-split xz
      side          ← get (∈-∨⁻ S T) yz
      cases side
        (λ yz∈S → do
          xz∈S ← get ⨾-join xy yz∈S
          xz∈  ← get (∈-∨⁺ (R ⨾ S) (R ⨾ T)) (inl xz∈S)
          done xz∈)
        (λ yz∈T → do
          xz∈T ← get ⨾-join xy yz∈T
          xz∈  ← get (∈-∨⁺ (R ⨾ S) (R ⨾ T)) (inr xz∈T)
          done xz∈) })
    qed
  ⨾-∨⇐ = prove (∙ ▹ X ▹ Z) (λ x z → ((R ⨾ S) ∨ₛ (R ⨾ T)) [ x , z ] ⟹ (R ⨾ (S ∨ₛ T)) [ x , z ])
    (λ { x z xz → do
      side ← get (∈-∨⁻ (R ⨾ S) (R ⨾ T)) xz
      cases side
        (λ xz∈S → do
          (y , xy , yz∈S) ← get ⨾-split xz∈S
          yz              ← get (∈-∨⁺ S T) (inl yz∈S)
          xz∈             ← get ⨾-join xy yz
          done xz∈)
        (λ xz∈T → do
          (y , xy , yz∈T) ← get ⨾-split xz∈T
          yz              ← get (∈-∨⁺ S T) (inr yz∈T)
          xz∈             ← get ⨾-join xy yz
          done xz∈) })
    qed

⨾-distribˡ-∨ R S T = ≤ₛ-antisym
  (≤-pairs {φ = R ⨾ (S ∨ₛ T)} {(R ⨾ S) ∨ₛ (R ⨾ T)} (λ x z → at-elements (⨾-∨⇒ R S T) x z))
  (≤-pairs {φ = (R ⨾ S) ∨ₛ (R ⨾ T)} {R ⨾ (S ∨ₛ T)} (λ x z → at-elements (⨾-∨⇐ R S T) x z))

------------------------------------------------------------------------
-- 2. Frobenius reciprocity

module _ (f : X ⇒ Y) (S : Sub X) (T : Sub Y) where
  Frobenius⇒ Frobenius⇐ : Lemma
  Frobenius⇒ = prove (∙ ▹ Y) (λ y → y ∈ⱽ (∃ₛ f (S ∧ₛ f ^* T)) ⟹ y ∈ⱽ (∃ₛ f S ∧ₛ T))
    (λ { y y∈ → do
      (x , fx≐y , x∈) ← get (∈-∃⁻ f (S ∧ₛ f ^* T)) y∈
      (x∈S , x∈f*T)   ← get (∈-∧⁻ S (f ^* T)) x∈
      fx∈T            ← get (∈-^*⁻ f T) x∈f*T
      fx∈∃            ← get (∈-∃⁺ f S) x∈S
      y∈′             ← get (∈-∧⁺ (∃ₛ f S) T) (conv (symᵖ fx≐y) fx∈∃) (conv (symᵖ fx≐y) fx∈T)
      done y∈′ })
    qed
  Frobenius⇐ = prove (∙ ▹ Y) (λ y → y ∈ⱽ (∃ₛ f S ∧ₛ T) ⟹ y ∈ⱽ (∃ₛ f (S ∧ₛ f ^* T)))
    (λ { y y∈ → do
      (y∈∃ , y∈T)      ← get (∈-∧⁻ (∃ₛ f S) T) y∈
      (x , fx≐y , x∈S) ← get (∈-∃⁻ f S) y∈∃
      x∈f*T            ← get (∈-^*⁺ f T) (conv fx≐y y∈T)
      x∈               ← get (∈-∧⁺ S (f ^* T)) x∈S x∈f*T
      fx∈              ← get (∈-∃⁺ f (S ∧ₛ f ^* T)) x∈
      done (conv (symᵖ fx≐y) fx∈) })
    qed

Frobenius f S T = ⊩-ext {φ = ∃ₛ f (S ∧ₛ f ^* T)} {∃ₛ f S ∧ₛ T}
  (mk⇔ (at-elements (Frobenius⇒ f S T) _) (at-elements (Frobenius⇐ f S T) _))

------------------------------------------------------------------------
-- 3. Distributivity

module _ (φ ψ χ : Sub X) where
  ∧-∨⇒ ∧-∨⇐ : Lemma
  ∧-∨⇒ = prove (∙ ▹ X) (λ x → x ∈ⱽ (φ ∧ₛ (ψ ∨ₛ χ)) ⟹ x ∈ⱽ ((φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)))
    (λ { x x∈ → do
      (x∈φ , x∈ψχ) ← get (∈-∧⁻ φ (ψ ∨ₛ χ)) x∈
      side         ← get (∈-∨⁻ ψ χ) x∈ψχ
      cases side
        (λ x∈ψ → do
          both ← get (∈-∧⁺ φ ψ) x∈φ x∈ψ
          x∈′  ← get (∈-∨⁺ (φ ∧ₛ ψ) (φ ∧ₛ χ)) (inl both)
          done x∈′)
        (λ x∈χ → do
          both ← get (∈-∧⁺ φ χ) x∈φ x∈χ
          x∈′  ← get (∈-∨⁺ (φ ∧ₛ ψ) (φ ∧ₛ χ)) (inr both)
          done x∈′) })
    qed
  ∧-∨⇐ = prove (∙ ▹ X) (λ x → x ∈ⱽ ((φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)) ⟹ x ∈ⱽ (φ ∧ₛ (ψ ∨ₛ χ)))
    (λ { x x∈ → do
      side ← get (∈-∨⁻ (φ ∧ₛ ψ) (φ ∧ₛ χ)) x∈
      cases side
        (λ x∈φψ → do
          (x∈φ , x∈ψ) ← get (∈-∧⁻ φ ψ) x∈φψ
          x∈ψχ        ← get (∈-∨⁺ ψ χ) (inl x∈ψ)
          x∈′         ← get (∈-∧⁺ φ (ψ ∨ₛ χ)) x∈φ x∈ψχ
          done x∈′)
        (λ x∈φχ → do
          (x∈φ , x∈χ) ← get (∈-∧⁻ φ χ) x∈φχ
          x∈ψχ        ← get (∈-∨⁺ ψ χ) (inr x∈χ)
          x∈′         ← get (∈-∧⁺ φ (ψ ∨ₛ χ)) x∈φ x∈ψχ
          done x∈′) })
    qed

∧-distribˡ-∨ φ ψ χ = ⊩-ext {φ = φ ∧ₛ (ψ ∨ₛ χ)} {(φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)}
  (mk⇔ (at-elements (∧-∨⇒ φ ψ χ) _) (at-elements (∧-∨⇐ φ ψ χ) _))
