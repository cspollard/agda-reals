{-# OPTIONS --without-K --safe #-}

-- The exports of ProductCutNamed and ProductDisjoint have the types of
-- those of Categories.Object.Reals.Properties.ProductCut.

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module ProductExportsCheck
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive using (Sub)
open OF regular extensive using (cartesian; module CommutativeRing)
import Categories.Object.Reals.Specification regular extensive pnno as S
import Categories.Object.Reals.Properties.ProductCut regular extensive pnno isRationals as Library
import ProductCutNamed regular extensive pnno isRationals as Named
import ProductDisjoint regular extensive pnno isRationals as Disjoint

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using () renaming (_×_ to _×ᶜ_)

private
  Qᶜ = CommutativeRing.Carrier ℚ

  typeOf : ∀ {a} {A : Set a} → A → Set a
  typeOf {A = A} _ = A

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where

  same-inhabited-× : typeOf (Named.inhabited-× ic₁ ic₂) ≡ typeOf (Library.inhabited-× ic₁ ic₂)
  same-inhabited-× = refl
  same-inhabited-×U : typeOf (Named.inhabited-×U ic₁ ic₂) ≡ typeOf (Library.inhabited-×U ic₁ ic₂)
  same-inhabited-×U = refl
  same-roundedL-× : ∀ {D} → typeOf (Named.roundedL-× ic₁ ic₂ {D}) ≡ typeOf (Library.roundedL-× ic₁ ic₂ {D})
  same-roundedL-× = refl
  same-roundedU-× : ∀ {D} → typeOf (Named.roundedU-× ic₁ ic₂ {D}) ≡ typeOf (Library.roundedU-× ic₁ ic₂ {D})
  same-roundedU-× = refl
  same-disjoint-× : ∀ {D} → typeOf (Disjoint.disjoint-× ic₁ ic₂ {D}) ≡ typeOf (Library.disjoint-× ic₁ ic₂ {D})
  same-disjoint-× = refl
