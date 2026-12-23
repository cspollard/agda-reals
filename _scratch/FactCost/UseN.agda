{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What a fact's proof costs the theorems that use it (M23,
-- LogicDSL.md §17). Here: a one-step theorem that uses RowsN.add-below.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module UseN
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (_,_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; _▸_; ⊩-local; module Cover)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.Sum regular extensive pnno isRationals
  using (Sumₛ; split; join)
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ; Q⁴)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)
open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals
  using (lo₁; hi₁; lo₂; hi₂)
open import RowsN regular extensive pnno isRationals
  using (Inside; add-below; add-above)
open import Categories.Object.Reals.Properties.CutIncl regular extensive pnno isRationals using (_⊆_)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open Cover using (cover)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
open Q using (_‵+_)


open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals using (Belowⱽ)
use1 : Lemma
use1 = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Q⁴ ▹ Q⁴)
  (λ q r a b w v →
    Inside a w v & Inside b w v &
    Belowⱽ r (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) & Belowⱽ (q Q.‵- r) (lo₁ v) (hi₁ v) (lo₂ v) (hi₂ v) ⟹
    Belowⱽ q a b (lo₂ w ‵+ lo₂ v) (hi₂ w ‵+ hi₂ v))
  (λ { q r a b w v ina inb x y → do
    z ← get add-below ina inb x y
    done z })
  qed
