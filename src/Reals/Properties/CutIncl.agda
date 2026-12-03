{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Two cuts with L ⊆ L′ and U ⊆ U′ are equal (M7): q ∈ L′ rounds up to
-- r ∈ L′, and locating (L, U) at q < r puts q in L or r in U ⊆ U′,
-- which is disjoint from L′. So each law of the reals needs one
-- inclusion on each side.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.CutIncl
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier

-- φ ⊆ ψ at every stage
_⊆_ : ∀ {Γ} → Sub (Γ ×ᶜ Qᶜ) → Sub (Γ ×ᶜ Qᶜ) → Set _
_⊆_ {Γ} φ ψ = ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ → ⟨ g , s ⟩ ⊩ ψ

module _ {Γ} {L U L′ U′ : Sub (Γ ×ᶜ Qᶜ)}
  (ic : S.IsCut isRationals L U) (ic′ : S.IsCut isRationals L′ U′)
  (l⊆ : L ⊆ L′) (u⊆ : U ⊆ U′) where

  L′⊆L : L′ ⊆ L
  L′⊆L {Δ} g s m = go (to (roundedL ic′ g s) m)
    where
    go : Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (s ∘ cover d ℚo.< r × ⟨ g ∘ cover d , r ⟩ ⊩ L′) →
         ⟨ g , s ⟩ ⊩ L
    go (d , r , s<r , rL′) =
      ⊩-local {a = ⟨ g , s ⟩} {φ = L} d (⊩-resp-≈ {φ = L} (⟺ ⟨⟩∘) (split (located ic (g ∘ cover d) s<r)))
      where
      split : Σ[ b ∈ BinaryCover (Γ′ d) ]
                (⟨ (g ∘ cover d) ∘ e₁ b , (s ∘ cover d) ∘ e₁ b ⟩ ⊩ L × ⟨ (g ∘ cover d) ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U) →
              ⟨ g ∘ cover d , s ∘ cover d ⟩ ⊩ L
      split (b , sL , rU) = Cuts.glue⟨⟩ {φ = L} b sL
        (⊩-initial (disjoint ic′ ((g ∘ cover d) ∘ e₂ b) (r ∘ e₂ b)
          (Cuts.⊩-later {φ = L′} (e₂ b) rL′) (u⊆ _ _ rU)))

  U′⊆U : U′ ⊆ U
  U′⊆U {Δ} g s m = go (to (roundedU ic′ g s) m)
    where
    go : Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (r ℚo.< s ∘ cover d × ⟨ g ∘ cover d , r ⟩ ⊩ U′) →
         ⟨ g , s ⟩ ⊩ U
    go (d , r , r<s , rU′) =
      ⊩-local {a = ⟨ g , s ⟩} {φ = U} d (⊩-resp-≈ {φ = U} (⟺ ⟨⟩∘) (split (located ic (g ∘ cover d) r<s)))
      where
      split : Σ[ b ∈ BinaryCover (Γ′ d) ]
                (⟨ (g ∘ cover d) ∘ e₁ b , r ∘ e₁ b ⟩ ⊩ L × ⟨ (g ∘ cover d) ∘ e₂ b , (s ∘ cover d) ∘ e₂ b ⟩ ⊩ U) →
              ⟨ g ∘ cover d , s ∘ cover d ⟩ ⊩ U
      split (b , rL , sU) = Cuts.glue⟨⟩ {φ = U} b
        (⊩-initial (disjoint ic′ ((g ∘ cover d) ∘ e₁ b) (r ∘ e₁ b)
          (l⊆ _ _ rL) (Cuts.⊩-later {φ = U′} (e₁ b) rU′)))
        sU

  incl-L : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ L ⇔ ⟨ g , s ⟩ ⊩ L′
  incl-L g s = mk⇔ (l⊆ g s) (L′⊆L g s)

  incl-U : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ U ⇔ ⟨ g , s ⟩ ⊩ U′
  incl-U g s = mk⇔ (u⊆ g s) (U′⊆U g s)

------------------------------------------------------------------------
-- An inclusion from cross-disjointness: if L ∩ U′ = ∅ then L ⊆ L′, and
-- if L′ ∩ U = ∅ then U ⊆ U′ (round, then locate in the other cut).

module _ {Γ} {L U L′ U′ : Sub (Γ ×ᶜ Qᶜ)}
  (ic : S.IsCut isRationals L U) (ic′ : S.IsCut isRationals L′ U′) where

  cross-L : (∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ L → ⟨ g , s ⟩ ⊩ U′ → IsInitial Δ) → L ⊆ L′
  cross-L dis {Δ} g s m = go (to (roundedL ic g s) m)
    where
    go : Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (s ∘ cover d ℚo.< r × ⟨ g ∘ cover d , r ⟩ ⊩ L) →
         ⟨ g , s ⟩ ⊩ L′
    go (d , r , s<r , rL) =
      ⊩-local {a = ⟨ g , s ⟩} {φ = L′} d (⊩-resp-≈ {φ = L′} (⟺ ⟨⟩∘) (split (located ic′ (g ∘ cover d) s<r)))
      where
      split : Σ[ b ∈ BinaryCover (Γ′ d) ]
                (⟨ (g ∘ cover d) ∘ e₁ b , (s ∘ cover d) ∘ e₁ b ⟩ ⊩ L′ × ⟨ (g ∘ cover d) ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U′) →
              ⟨ g ∘ cover d , s ∘ cover d ⟩ ⊩ L′
      split (b , sL′ , rU′) = Cuts.glue⟨⟩ {φ = L′} b sL′
        (⊩-initial (dis ((g ∘ cover d) ∘ e₂ b) (r ∘ e₂ b) (Cuts.⊩-later {φ = L} (e₂ b) rL) rU′))

  cross-U : (∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ L′ → ⟨ g , s ⟩ ⊩ U → IsInitial Δ) → U ⊆ U′
  cross-U dis {Δ} g s m = go (to (roundedU ic g s) m)
    where
    go : Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (r ℚo.< s ∘ cover d × ⟨ g ∘ cover d , r ⟩ ⊩ U) →
         ⟨ g , s ⟩ ⊩ U′
    go (d , r , r<s , rU) =
      ⊩-local {a = ⟨ g , s ⟩} {φ = U′} d (⊩-resp-≈ {φ = U′} (⟺ ⟨⟩∘) (split (located ic′ (g ∘ cover d) r<s)))
      where
      split : Σ[ b ∈ BinaryCover (Γ′ d) ]
                (⟨ (g ∘ cover d) ∘ e₁ b , r ∘ e₁ b ⟩ ⊩ L′ × ⟨ (g ∘ cover d) ∘ e₂ b , (s ∘ cover d) ∘ e₂ b ⟩ ⊩ U′) →
              ⟨ g ∘ cover d , s ∘ cover d ⟩ ⊩ U′
      split (b , rL′ , sU′) = Cuts.glue⟨⟩ {φ = U′} b
        (⊩-initial (dis ((g ∘ cover d) ∘ e₁ b) (r ∘ e₁ b) rL′ (Cuts.⊩-later {φ = U} (e₁ b) rU)))
        sU′
