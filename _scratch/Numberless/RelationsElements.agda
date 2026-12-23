{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Trial (M23, item 5), the version at elements: composition of
-- relations distributes over union. Compare Relations.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module RelationsElements
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive
open import Compose regular extensive

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian) using (⟨⟩∘) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

private
  variable
    X Y Z : Obj

⨾-distribˡ-∨ : (R : Sub (X ×ᶜ Y)) (S T : Sub (Y ×ᶜ Z)) → R ⨾ (S ∨ₛ T) ≅ₛ (R ⨾ S) ∨ₛ (R ⨾ T)
⨾-distribˡ-∨ R S T = ≤ₛ-antisym
  (≤-pairs {φ = R ⨾ (S ∨ₛ T)} {(R ⨾ S) ∨ₛ (R ⨾ T)} λ x z h →
    let c ▸ (y , xy , yz) = to (⊩-⨾ R (S ∨ₛ T)) h
        (b , yz₁ , yz₂)   = to (⊩-∨ {φ = S} {T}) yz
    in ⊩-local⟨⟩ {φ = (R ⨾ S) ∨ₛ (R ⨾ T)} c (from (⊩-∨ {φ = R ⨾ S} {R ⨾ T})
         ( b
         , ⊩-resp-≈ {φ = R ⨾ S} (⟺ ⟨⟩∘) (from (⊩-⨾ R S) (pureᴸ
             ( (y ∘ e₁ b) ∘ id
             , ⊩-later {φ = R} id (⊩-later {φ = R} (e₁ b) xy)
             , ⊩-later {φ = S} id (⊩-resp-≈ {φ = S} ⟨⟩∘ yz₁))))
         , ⊩-resp-≈ {φ = R ⨾ T} (⟺ ⟨⟩∘) (from (⊩-⨾ R T) (pureᴸ
             ( (y ∘ e₂ b) ∘ id
             , ⊩-later {φ = R} id (⊩-later {φ = R} (e₂ b) xy)
             , ⊩-later {φ = T} id (⊩-resp-≈ {φ = T} ⟨⟩∘ yz₂)))))))
  (≤-pairs {φ = (R ⨾ S) ∨ₛ (R ⨾ T)} {R ⨾ (S ∨ₛ T)} λ x z h →
    let (b , h₁ , h₂)       = to (⊩-∨ {φ = R ⨾ S} {R ⨾ T}) h
        c ▸ (y , xy , yz)   = to (⊩-⨾ R S) (⊩-resp-≈ {φ = R ⨾ S} ⟨⟩∘ h₁)
        d ▸ (y′ , xy′ , yz′) = to (⊩-⨾ R T) (⊩-resp-≈ {φ = R ⨾ T} ⟨⟩∘ h₂)
    in glue⟨⟩ {φ = R ⨾ (S ∨ₛ T)} b
         (from (⊩-⨾ R (S ∨ₛ T)) (c ▸ (y , xy , ⊩-∨₁ {φ = S} {T} yz)))
         (from (⊩-⨾ R (S ∨ₛ T)) (d ▸ (y′ , xy′ , ⊩-∨₂ {φ = S} {T} yz′))))
