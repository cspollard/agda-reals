{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The properties of a cut (L, U) as lemmas of the proof language with
-- named binders (Categories.Internal.Proof.Named), at parameterised
-- rationals: L [ p , q ] says that q is in L at the parameter p.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.CutFacts
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive using (Sub)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
import Categories.Object.Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Categories.Object.Reals.Properties.Locate regular extensive pnno isRationals using (Gap-elim; locate)

open Category 𝒞
open Equivalence using (to)
open BinaryProducts (Cartesian.products cartesian) using () renaming (_×_ to _×ᶜ_)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier

open import Categories.Object.OrderedField.Named regular extensive Qf
  using (_<ⱽ_; <-trans; <-cotrans)

infix 5.5 _[_,_]
_[_,_] : ∀ {P} → Sub (P ×ᶜ Qᶜ) → Tmⱽ P → Tmⱽ Qᶜ → Fmⱽ
L [ p , q ] = ‵⟨ p , q ⟩ ∈ⱽ L

module CutFacts {P} {L U : Sub (P ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module IC = S.IsCut ic

  inhabitedL : Lemma
  inhabitedL = fact (∙ ▹ P) (λ p → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] L [ p , q ]) refl
    λ p _ → Cuts.inhabited-at {φ = L} IC.inhabitedL p

  inhabitedU : Lemma
  inhabitedU = fact (∙ ▹ P) (λ p → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] U [ p , q ]) refl
    λ p _ → Cuts.inhabited-at {φ = U} IC.inhabitedU p

  roundL : Lemma
  roundL = fact (∙ ▹ P ▹ Qᶜ) (λ p q → L [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ L [ p , r ])) refl
    λ p q → to (IC.roundedL p q)

  roundU : Lemma
  roundU = fact (∙ ▹ P ▹ Qᶜ) (λ p q → U [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (r <ⱽ q ∧ⱽ U [ p , r ])) refl
    λ p q → to (IC.roundedU p q)

  downL : Lemma
  downL = fact (∙ ▹ P ▹ Qᶜ ▹ Qᶜ) (λ p q r → L [ p , r ] & q <ⱽ r ⟹ L [ p , q ]) refl
    λ p q r (l , q<r) → Cuts.L-down ic p l q<r

  upU : Lemma
  upU = fact (∙ ▹ P ▹ Qᶜ ▹ Qᶜ) (λ p q r → U [ p , q ] & q <ⱽ r ⟹ U [ p , r ]) refl
    λ p q r (u , q<r) → Cuts.U-up ic p u q<r

  L<U : Lemma
  L<U = fact (∙ ▹ P ▹ Qᶜ ▹ Qᶜ) (λ p r q → L [ p , r ] & U [ p , q ] ⟹ r <ⱽ q) refl
    λ p r q (l , u) → Cuts.L<U ic p l u

  located : Lemma
  located = fact (∙ ▹ P ▹ Qᶜ ▹ Qᶜ) (λ p q r → q <ⱽ r ⟹ L [ p , q ] ∨ⱽ U [ p , r ]) refl
    λ p q r → IC.located p

  gap : Lemma
  gap = fact (∙ ▹ P ▹ Qᶜ)
    (λ p ε → Q.‵0 <ⱽ ε ⟹ ∃[ a ∶ Qᶜ ] (L [ p , a ] ∧ⱽ U [ p , a Q.‵+ ε ])) refl
    λ p ε 0<ε → Gap-elim L U p ε (locate ic p 0<ε)

  -- L has a member above any two: round a up to r and a′ up to r′, and
  -- take r′ if a < a′, else r. Dually, U has one below any two.
  above₂ below₂ : Lemma
  above₂ = prove (∙ ▹ P ▹ Qᶜ ▹ Qᶜ)
    (λ p a a′ → L [ p , a ] & L [ p , a′ ] ⟹ ∃[ s ∶ Qᶜ ] ((a <ⱽ s ∧ⱽ a′ <ⱽ s) ∧ⱽ L [ p , s ]))
    (λ { p a a′ a∈ a′∈ → do
      (r , a<r , r∈)     ← get roundL a∈
      (r′ , a′<r′ , r′∈) ← get roundL a′∈
      side               ← get <-cotrans a<r
      cases side
        (λ a<a′ → do
          a<r′ ← get <-trans a<a′ a′<r′
          done (r′ , (a<r′ , a′<r′) , r′∈))
        (λ a′<r → done (r , (a<r , a′<r) , r∈)) })
    qed
  below₂ = prove (∙ ▹ P ▹ Qᶜ ▹ Qᶜ)
    (λ p b b′ → U [ p , b ] & U [ p , b′ ] ⟹ ∃[ s ∶ Qᶜ ] ((s <ⱽ b ∧ⱽ s <ⱽ b′) ∧ⱽ U [ p , s ]))
    (λ { p b b′ b∈ b′∈ → do
      (r , r<b , r∈)     ← get roundU b∈
      (r′ , r′<b′ , r′∈) ← get roundU b′∈
      side               ← get <-cotrans r<b
      cases side
        (λ r<b′ → done (r , (r<b , r<b′) , r∈))
        (λ b′<b → do
          r′<b ← get <-trans r′<b′ b′<b
          done (r′ , (r′<b , r′<b′) , r′∈)) })
    qed
