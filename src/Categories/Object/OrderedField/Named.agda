{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The vocabulary of an ordered field for the proof language with named
-- binders (Categories.Internal.Proof.Named): the order as a formula,
-- and facts as lemmas for get and eq. Only the facts in use; the
-- rest are in Categories.Object.OrderedField.Rules and come in by
-- restate (core …).
--
-- Facts have the names of the element-level lemmas they come from, so
-- open this module qualified or with using.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module Categories.Object.OrderedField.Named
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (F : OF.OrderedField regular extensive) where

open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian)
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩)
import Categories.Object.OrderedField.Rules regular extensive F as O
open import Categories.Object.OrderedField.Ring regular extensive (OF.OrderedField.commutativeRing F)
  using (ring; solved; _:+_; _:-_; _:=_)

private
  module F = OF.OrderedField F
  C = F.Carrier

infix 5.5 _<ⱽ_
_<ⱽ_ : Tmⱽ C → Tmⱽ C → Fmⱽ
s <ⱽ t = ‵⟨ s , t ⟩ ∈ⱽ F.<ₛ

<-irrefl : Lemma
<-irrefl = restate (core O.<-irrefl) (λ x → x <ⱽ x ⟹ ⊥ⱽ) refl refl

<-asym : Lemma
<-asym = restate (core O.<-asym) (λ x y → x <ⱽ y & y <ⱽ x ⟹ ⊥ⱽ) refl refl

<-trans : Lemma
<-trans = restate (core O.<-trans) (λ x y z → x <ⱽ y & y <ⱽ z ⟹ x <ⱽ z) refl refl

<-cotrans : Lemma
<-cotrans = restate (core O.<-cotrans) (λ x y z → x <ⱽ y ⟹ x <ⱽ z ∨ⱽ z <ⱽ y) refl refl

<⇒0<- : Lemma
<⇒0<- = restate (core O.<⇒0<-) (λ x y → x <ⱽ y ⟹ F.‵0 <ⱽ (y F.‵- x)) refl refl

+-mono-<-< : Lemma
+-mono-<-< = restate (core O.+-mono-<-<)
  (λ x x′ y y′ → x <ⱽ x′ & y <ⱽ y′ ⟹ (x F.‵+ y) <ⱽ (x′ F.‵+ y′)) refl refl

dense : Lemma
dense = restate (core O.dense)
  (λ x y → x <ⱽ y ⟹ ∃[ m ∶ C ] (x <ⱽ m ∧ⱽ m <ⱽ y)) refl refl

add-diff : Lemma
add-diff = ring 2 (λ a q → a :+ (q :- a) := q) solved
