{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is disjoint, in Proof.Named.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module ProductDisjoint
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; _▸_; Locally; ⊩-resp-≈)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ; Q⁴)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)
open import ProductFacts regular extensive pnno isRationals
open import ProductSplit regular extensive pnno isRationals

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
open Q using (_‵·_)
open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)

open import ProductCutNamed regular extensive pnno isRationals using (common)

------------------------------------------------------------------------
-- The product

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where
  private
    L U : Sub (Γ ×ᶜ Qᶜ)
    L = MulLₛ L₁ U₁ L₂ U₂
    U = MulUₛ L₁ U₁ L₂ U₂
    module C₁ = CutFacts ic₁
    module C₂ = CutFacts ic₂

  -- two boxes, one with q below its corners and one with q above, share
  -- an interior point (s , t), where q < s t < q
  disjointˡ : Lemma
  disjointˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] & U [ p , q ] ⟹ ⊥ⱽ)
    (λ { p q q∈L q∈U → do
      (w , (ab , cd) , below)     ← get (splitL L₁ U₁ L₂ U₂) q∈L
      (v , (a′b′ , c′d′) , above) ← get (splitU L₁ U₁ L₂ U₂) q∈U
      (s , s∈ab , s∈a′b′)         ← get (common ic₁) ab a′b′
      (t , t∈cd , t∈c′d′)         ← get (common ic₂) cd c′d′
      q<st                        ← get interior-loⱽ s∈ab t∈cd below
      st<q                        ← get interior-hiⱽ s∈a′b′ t∈c′d′ above
      no                          ← get <-asym q<st st<q
      done no })
    qed

  disjoint-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂ → ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂ → IsInitial D
  disjoint-× g q l u = at-elements disjointˡ g q (l , u)
