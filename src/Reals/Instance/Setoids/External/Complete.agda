{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: an externally Cauchy complete ordered Heyting field is Cauchy
-- complete as an ordered field object in Setoids.
--
-- The limit is chosen on the discrete cover of the stage Γ, where a map
-- need not respect the equality of Γ, so it may use the sequence of a
-- chosen representative: a regular sequence x : Γ × N ⇒ A gives, for
-- each γ, a regular sequence xs γ of A, and its limit is the external
-- one. Internal Within, 1/(n+1) are compared with the external ones
-- pointwise (Reals.Instance.Setoids.External.Naturals).
------------------------------------------------------------------------

open import Level using (Level)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

module Reals.Instance.Setoids.External.Complete
  {ℓ : Level} (E : OrderedHeytingField ℓ ℓ ℓ ℓ) where

open import Level using (lift; lower)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

open import Reals.Instance.Setoids.External E
open import Reals.Instance.Setoids.External.Naturals E
open import Reals.Instance.Setoids.NaturalNumbers ℓ using (ℕₛ; Setoids-PNNO)
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ) using (cartesian)
import Categories.Object.Reals.Specification (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO as S
import Data.Real.Abstract.Complete (OrderedHeytingField.isOrderedHeytingField E) as XC

open Category 𝒮 using (Obj; _⇒_; _∘_; id)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; _⁂_) renaming (_×_ to _×ᶜ_)

private
  module A = OrderedHeytingField E

  inv : ∀ {Γ} → Γ ⇒ ℕₛ → Γ ⇒ ℝₛ
  inv n = S.1/[1+_] orderedField n

module Limit (cc : XC.IsCauchyComplete) {Γ : Obj} (x : Γ ×ᶜ ℕₛ ⇒ ℝₛ) (r : S.IsRegular orderedField x) where
  open S.IsRegular r

  xs : Setoid.Carrier Γ → ℕ → A.Carrier
  xs γ k = x ⟨$⟩ (γ , lift k)

  reg : ∀ (γ : Setoid.Carrier Γ) → XC.IsRegular (xs γ)
  reg γ m k = XC.Within-resp-≈
    (inv+inv-at (pt ℕₛ (lift m)) (pt ℕₛ (lift k)) tt)
    A.refl A.refl
    (within⇒ (modulus (pt Γ γ) (pt ℕₛ (lift m)) (pt ℕₛ (lift k))) tt)

  lim : discrete Γ ⇒ ℝₛ
  lim = record
    { to   = λ γ → proj₁ (XC.IsCauchyComplete.limit cc (xs γ) (reg γ))
    ; cong = λ { ≡.refl → A.refl } }

  converges : ∀ {Δ} (g : Δ ⇒ discrete Γ) (n : Δ ⇒ ℕₛ) →
              S.Within orderedField (inv n) ((x ∘ (Cover.cover (discreteCover Γ) ⁂ id)) ∘ ⟨ g , n ⟩) (lim ∘ g)
  converges {Δ} g n = ⇒within {Δ} {inv n} {(x ∘ (Cover.cover (discreteCover Γ) ⁂ id)) ∘ ⟨ g , n ⟩} {lim ∘ g} λ δ →
    XC.Within-resp-≈ (A.sym (inv-at n δ)) A.refl A.refl
      (proj₂ (XC.IsCauchyComplete.limit cc (xs (g ⟨$⟩ δ)) (reg (g ⟨$⟩ δ))) (lower (n ⟨$⟩ δ)))

isCauchyComplete : XC.IsCauchyComplete → S.IsCauchyComplete orderedField
isCauchyComplete cc = record { limit = λ {Γ} x r →
  discreteCover Γ ▸ (Limit.lim cc x r , record { converges = Limit.converges cc x r }) }
