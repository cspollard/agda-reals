{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The vocabulary of an ordered field for the proof language
-- (Categories.Internal.Proof.Rules): the order as a formula, and the
-- standard facts as lemmas for get and find.
--
-- Facts have the names of the element-level lemmas they come from, so
-- open this module qualified:
--
--   import Categories.Object.OrderedField.Rules regular extensive F as O
--   open O using (_<′_)
--   …
--   split ← get O.<-cotrans x y z x<y
--
-- x ≤ y is a negation, so it is not a coherent formula: there are no
-- facts about ≤ here. Use an element-level ≤ inside the proof of a fact.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module Categories.Object.OrderedField.Rules
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (F : OF.OrderedField regular extensive) where

open import Data.Product.Base using (_,_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Proof.Rules regular extensive using (Lemma; fact; _⟹_; ∃ˢ)
open import Relation.Binary.PropositionalEquality using (refl)
import Categories.Object.OrderedField.Properties regular extensive as OFP

open Category 𝒞 using (module Equiv)

private
  module F = OF.OrderedField F
  C = F.Carrier
  module H Δ = CommutativeRingᴬ (F.homRing Δ)

infix 5.5 _<′_
_<′_ : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
_<′_ = F._‵<_

------------------------------------------------------------------------
-- The order

<-irrefl : Lemma
<-irrefl = fact (∙ ▹ C) (λ x → x <′ x ⟹ ⊥ᶠ) refl
  λ x p → F.<-irrefl p

<-asym : Lemma
<-asym = fact (∙ ▹ C ▹ C) (λ x y → x <′ y ∧ᶠ y <′ x ⟹ ⊥ᶠ) refl
  λ x y (p , q) → F.<-asym p q

<-trans : Lemma
<-trans = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → x <′ y ∧ᶠ y <′ z ⟹ x <′ z) refl
  λ x y z (p , q) → F.<-trans p q

<-cotrans : Lemma
<-cotrans = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → x <′ y ⟹ x <′ z ∨ᶠ z <′ y) refl
  λ x y z p → F.<-cotrans p z

------------------------------------------------------------------------
-- Addition

+-mono-< : Lemma
+-mono-< = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → x <′ y ⟹ (x F.‵+ z) <′ (y F.‵+ z)) refl
  λ x y z p → F.+-mono-< z p

+-monoˡ-< : Lemma
+-monoˡ-< = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → x <′ y ⟹ (z F.‵+ x) <′ (z F.‵+ y)) refl
  λ x y z p → OFP.+-monoˡ-< F z p

+-cancelʳ-< : Lemma
+-cancelʳ-< = fact (∙ ▹ C ▹ C ▹ C) (λ x y z → (x F.‵+ z) <′ (y F.‵+ z) ⟹ x <′ y) refl
  λ x y z p → OFP.+-cancelʳ-< F z p

+-mono-<-< : Lemma
+-mono-<-< = fact (∙ ▹ C ▹ C ▹ C ▹ C)
  (λ x x′ y y′ → x <′ x′ ∧ᶠ y <′ y′ ⟹ (x F.‵+ y) <′ (x′ F.‵+ y′)) refl
  λ x x′ y y′ (p , q) → OFP.+-mono-<-< F p q

neg-< : Lemma
neg-< = fact (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ (F.‵- y) <′ (F.‵- x)) refl
  λ x y p → OFP.neg-< F p

<⇒0<- : Lemma
<⇒0<- = fact (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ F.‵0 <′ (y F.‵- x)) refl
  λ x y p → OFP.<⇒0<- F p

0<-⇒< : Lemma
0<-⇒< = fact (∙ ▹ C ▹ C) (λ x y → F.‵0 <′ (y F.‵- x) ⟹ x <′ y) refl
  λ x y p → OFP.0<-⇒< F p

-- x − ε < x < x + ε
-‿< : Lemma
-‿< = fact (∙ ▹ C ▹ C) (λ x ε → F.‵0 <′ ε ⟹ (x F.‵- ε) <′ x) refl
  λ {Δ} x ε h → F.<-resp-≈ (H.+-identityʳ Δ _) (OFP.sub-add F x ε)
                  (OFP.+-monoˡ-< F (x F.- ε) h)

<-+ : Lemma
<-+ = fact (∙ ▹ C ▹ C) (λ x ε → F.‵0 <′ ε ⟹ x <′ (x F.‵+ ε)) refl
  λ {Δ} x ε h →
    F.<-resp-≈ (H.+-identityʳ Δ _) Equiv.refl (OFP.+-monoˡ-< F x h)

------------------------------------------------------------------------
-- Multiplication

0<1 : Lemma
0<1 = fact ∙ (⊤ᶠ ⟹ F.‵0 <′ F.‵1) refl
  λ _ → OFP.0<1′ F

·-pos : Lemma
·-pos = fact (∙ ▹ C ▹ C) (λ x y → F.‵0 <′ x ∧ᶠ F.‵0 <′ y ⟹ F.‵0 <′ (x F.‵· y)) refl
  λ x y (p , q) → F.·-pos p q

·-monoʳ-< : Lemma
·-monoʳ-< = fact (∙ ▹ C ▹ C ▹ C) (λ x y c → F.‵0 <′ c ∧ᶠ x <′ y ⟹ (x F.‵· c) <′ (y F.‵· c)) refl
  λ x y c (0<c , p) → OFP.·-monoʳ-< F 0<c p

-- A positive element has a positive inverse.
inverse : Lemma
inverse = fact (∙ ▹ C) (λ x → F.‵0 <′ x ⟹
  ∃ˢ[ t ∶ C ] ((wkᵗ x F.‵· t) ≐ F.‵1 ∧ᶠ F.‵0 <′ t)) refl
  λ x 0<x → let t , xt = F.inverse (F.#-inr 0<x)
               in ⊨-∃-intro {fr = coherent} {Γ = ∙ ▹ C}
                    ((v₁ F.‵· v₀) ≐ F.‵1 ∧ᶠ F.‵0 <′ v₀) t (xt , OFP.inv-pos F 0<x xt)

------------------------------------------------------------------------
-- Betweenness

dense : Lemma
dense = fact (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ ∃ˢ[ m ∶ C ] (wkᵗ x <′ m ∧ᶠ m <′ wkᵗ y)) refl
  λ x y x<y → let m , p = OFP.dense F x<y
                in ⊨-∃-intro {fr = coherent} {Γ = ∙ ▹ C ▹ C} (v₂ <′ v₀ ∧ᶠ v₀ <′ v₁) m p
