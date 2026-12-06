{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Notation shared by MaxDedekind and SupDedekind: for Dedekind reals R,
-- the cut (Lₓ x, Uₓ x) of a real x (Dedekind.agda, taken with F = R)
-- and the rational embedding ⌜_⌝F into R.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Object.Reals.Specification as Spec

module Categories.Object.Reals.Properties.RealCuts
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (R : Spec.DedekindReals regular extensive pnno isRationals)
  where

open import Function.Bundles using (_⇔_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.Reals.Specification regular extensive pnno
import Categories.Object.Reals.Properties.Dedekind regular extensive pnno as Ded
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)

module R = DedekindReals R
RF = R.orderedField
arch = R.isArchimedean
module F = OrderedField RF
module ℚ = CommutativeRing ℚ
Qᶜ = ℚ.Carrier
C = F.Carrier
Qo = Ordered.orderedField isRationals
module Qo = OrderedField Qo

⌜_⌝F : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ C
⌜ q ⌝F = ⌜_⌝ isRationals RF q

hom< : ∀ {Δ} {q r : Δ ⇒ Qᶜ} → q Qo.< r → ⌜ q ⌝F F.< ⌜ r ⌝F
hom< = Ordered.hom-< isRationals RF (embed isRationals RF)

Lₓ Uₓ : ∀ {Γ} → Γ ⇒ C → Sub (Γ ×ᶜ Qᶜ)
Lₓ = Ded.Lₓ isRationals RF
Uₓ = Ded.Uₓ isRationals RF

⊩-Lₓ : ∀ {Γ Δ} {x : Γ ⇒ C} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lₓ x ⇔ ⌜ q ⌝F F.< x ∘ g
⊩-Lₓ = Ded.⊩-Lₓ isRationals RF

⊩-Uₓ : ∀ {Γ Δ} {x : Γ ⇒ C} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Uₓ x ⇔ x ∘ g F.< ⌜ q ⌝F
⊩-Uₓ = Ded.⊩-Uₓ isRationals RF

cutₓ : ∀ {Γ} (x : Γ ⇒ C) → IsCut isRationals (Lₓ x) (Uₓ x)
cutₓ = Ded.cutₓ isRationals RF arch

r3 : ∀ {A B D E X} {f : A ⇒ X} {g : B ⇒ A} {h : D ⇒ B} {k : E ⇒ D} →
     ((f ∘ g) ∘ h) ∘ k ≈ f ∘ ((g ∘ h) ∘ k)
r3 = assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)
