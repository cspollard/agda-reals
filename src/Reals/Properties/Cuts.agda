{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Elementary facts about cuts (M7): the upper part is closed upwards,
-- the lower part downwards, and every lower rational lies below every
-- upper one.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Cuts
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

-- Moving a fact about ⟨ g , q ⟩ to a later stage.
⊩-later : ∀ {X} {φ : Sub (Γ ×ᶜ X)} {D E} {g : D ⇒ Γ} {q : D ⇒ X} (h : E ⇒ D) →
          ⟨ g , q ⟩ ⊩ φ → ⟨ g ∘ h , q ∘ h ⟩ ⊩ φ
⊩-later {φ = φ} h p = ⊩-resp-≈ {φ = φ} ⟨⟩∘ (⊩-stable {φ = φ} h p)

-- Gluing a fact about a pair over a binary cover.
glue⟨⟩ : ∀ {X Y} {x : Γ ⇒ X} {y : Γ ⇒ Y} {φ : Sub (X ×ᶜ Y)} (c : BinaryCover Γ) →
         ⟨ x ∘ e₁ c , y ∘ e₁ c ⟩ ⊩ φ → ⟨ x ∘ e₂ c , y ∘ e₂ c ⟩ ⊩ φ → ⟨ x , y ⟩ ⊩ φ
glue⟨⟩ {φ = φ} c p q = ⊩-local′ {φ = φ} (BinaryCover.covers c)
  (⊩-[] {φ = φ} (⊩-resp-≈ (⟺ ⟨⟩∘) p) (⊩-resp-≈ (⟺ ⟨⟩∘) q))

module _ {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module IC = S.IsCut ic

  -- q ∈ U, q < r ⇒ r ∈ U
  U-up : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → ⟨ g , q ⟩ ⊩ U → q ℚo.< r → ⟨ g , r ⟩ ⊩ U
  U-up g {q} {r} u q<r = go (IC.located g q<r)
    where
    go : _ → ⟨ g , r ⟩ ⊩ U
    go (b , l , u′) = glue⟨⟩ {φ = U} b
      (⊩-initial (IC.disjoint (g ∘ e₁ b) (q ∘ e₁ b) l (⊩-later {φ = U} (e₁ b) u)))
      u′

  -- q < r, r ∈ L ⇒ q ∈ L
  L-down : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → ⟨ g , r ⟩ ⊩ L → q ℚo.< r → ⟨ g , q ⟩ ⊩ L
  L-down g {q} {r} l q<r = go (IC.located g q<r)
    where
    go : _ → ⟨ g , q ⟩ ⊩ L
    go (b , l′ , u) = glue⟨⟩ {φ = L} b
      l′
      (⊩-initial (IC.disjoint (g ∘ e₂ b) (r ∘ e₂ b) (⊩-later {φ = L} (e₂ b) l) u))

  -- r ∈ L, q ∈ U ⇒ r < q
  L<U : ∀ {Δ} (g : Δ ⇒ Γ) {r q : Δ ⇒ Qᶜ} → ⟨ g , r ⟩ ⊩ L → ⟨ g , q ⟩ ⊩ U → r ℚo.< q
  L<U g {r} {q} l u = go (to (IC.roundedL g r) l)
    where
    go : _ → r ℚo.< q
    go (c , r′ , r<r′ , l′) =
      ⊩-local {a = ⟨ r , q ⟩} {φ = ℚo.<ₛ} c (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ ⟨⟩∘) (split (ℚo.<-cotrans r<r′ (q ∘ C))))
      where
      C = cover c
      split : _ → (r ∘ C) ℚo.< (q ∘ C)
      split (b , rq , qr′) = glue⟨⟩ {φ = ℚo.<ₛ} b rq
        (⊩-initial (IC.disjoint ((g ∘ C) ∘ e₂ b) (r′ ∘ e₂ b) (⊩-later {φ = L} (e₂ b) l′)
          (U-up ((g ∘ C) ∘ e₂ b) (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ sym-assoc sym-assoc) (⊩-later {φ = U} (C ∘ e₂ b) u)) qr′)))
