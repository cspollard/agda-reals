{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The algebra of covers (Johnstone, Elephant A1.3, C2.1): covers of a
-- stage compose, pull back along any map, and are effective, so that an
-- element given on a cover and unique there descends.
--
-- Cover and BinaryCover themselves are defined in Subobject.Base, beside
-- the local character of forcing (⊩-local).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Cover
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (_,_; Σ-syntax)

open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Diagram.Coequalizer 𝒞 using (IsCoequalizer)
open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)

open import Categories.Internal.Image regular using (RegularEpi-∘; RegularEpi-resp-≈; IsIso⇒RegularEpi)
open import Categories.Internal.Subobject.Base regular extensive using (Cover; BinaryCover)

open Category 𝒞
open HomReasoning
open Cocartesian (Extensive.cocartesian extensive)
  using (∘[]; [_,_]; inject₁; inject₂; []-cong₂; +-swap; +-swap∘swap)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ X : Obj

------------------------------------------------------------------------
-- Identity and composition: a cover of a piece of a cover is a cover.
-- This is how several local steps (each ∃ or ∨) chain into one.
-- Both are records, so cover idᶜ = id and cover (c ⊙ d) = cover c ∘
-- cover d hold definitionally.

idᶜ : Cover Γ
idᶜ = record { cover = id ; covers = id-regular }
  where
  -- id is the coequaliser of id and id.
  id-regular : RegularEpi id
  id-regular = record
    { h = id ; g = id
    ; coequalizer = record
      { equality   = refl
      ; coequalize = λ {_} {k} _ → k
      ; universal  = sym identityʳ
      ; unique     = λ eq → sym identityʳ ○ sym eq
      }
    }
    where open Equiv

infixr 9 _⊙_ _⊙ᵇ_
_⊙_ : (c : Cover Γ) → Cover (Γ′ c) → Cover Γ
c ⊙ d = record
  { cover  = cover c ∘ cover d
  ; covers = RegularEpi-∘ (Cover.covers d) (Cover.covers c)
  }

-- A binary cover of the piece of a cover is a binary cover.
_⊙ᵇ_ : (c : Cover Γ) → BinaryCover (Γ′ c) → BinaryCover Γ
c ⊙ᵇ b = record
  { e₁     = cover c ∘ e₁ b
  ; e₂     = cover c ∘ e₂ b
  ; covers = RegularEpi-resp-≈ ∘[] (RegularEpi-∘ (BinaryCover.covers b) (Cover.covers c))
  }

-- The two pieces of a binary cover, swapped.
swapᵇ : BinaryCover Γ → BinaryCover Γ
swapᵇ b = record
  { e₁     = e₂ b
  ; e₂     = e₁ b
  ; covers = RegularEpi-resp-≈ eq (RegularEpi-∘ sw (BinaryCover.covers b))
  }
  where
  sw = IsIso⇒RegularEpi (record { inv = +-swap ; iso = record { isoˡ = +-swap∘swap ; isoʳ = +-swap∘swap } })
  eq : [ e₁ b , e₂ b ] ∘ +-swap ≈ [ e₂ b , e₁ b ]
  eq = ∘[] ○ []-cong₂ inject₂ inject₁

------------------------------------------------------------------------
-- Covers pull back along any map.

pullback-cover : ∀ {Δ} (c : Cover Γ) (g : Δ ⇒ Γ) →
                 Σ[ d ∈ Cover Δ ] Σ[ k ∈ Γ′ d ⇒ Γ′ c ] g ∘ cover d ≈ cover c ∘ k
pullback-cover c g =
    record { cover  = P.p₂
           ; covers = Regular.pullback-of-regularepi-is-regularepi regular (cover c) (Cover.covers c) pb }
  , P.p₁ , ⟺ P.commute
  where
  pb = FinitelyComplete.pullback (Regular.finitely-complete regular) (cover c) g
  module P = Pullback pb

------------------------------------------------------------------------
-- Descent (unique choice, HoTT book §3.9): an element on a cover that
-- agrees with itself wherever two stages of the cover lie over the same
-- stage of Γ comes from Γ, and covers are epi.

module _ {X} (c : Cover Γ) where
  private
    module c = Cover c
    module R = RegularEpi c.covers
    module Q = IsCoequalizer R.coequalizer

  descend : (x : c.Γ′ ⇒ X) →
            (∀ {D} (h g : D ⇒ c.Γ′) → c.cover ∘ h ≈ c.cover ∘ g → x ∘ h ≈ x ∘ g) →
            Σ[ y ∈ Γ ⇒ X ] y ∘ c.cover ≈ x
  descend x agree = Q.coequalize (agree R.h R.g Q.equality) , ⟺ Q.universal

  cover-epi : ∀ {y z : Γ ⇒ X} → y ∘ c.cover ≈ z ∘ c.cover → y ≈ z
  cover-epi {y} {z} eq = Q.unique {eq = eq′} (⟺ eq) ○ ⟺ (Q.unique {eq = eq′} Equiv.refl)
    where
    eq′ : (z ∘ c.cover) ∘ R.h ≈ (z ∘ c.cover) ∘ R.g
    eq′ = assoc ○ (refl⟩∘⟨ Q.equality) ○ sym-assoc
