{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The algebra of covers (Johnstone, Elephant A1.3, C2.1): covers of a
-- stage compose, pull back along any map, and are effective, so that an
-- element given on a cover and unique there descends.
--
-- pullback-cover c g returns a PulledBack record, pulled d m square,
-- with square : g ∘ cover d ≈ cover c ∘ m.
--
-- Cover and BinaryCover themselves are defined in Subobject.Base, beside
-- the local character of forcing (⊩-local).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Cover
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (_,_; Σ-syntax)

open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Diagram.Coequalizer 𝒞 using (IsCoequalizer)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)
open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi; RegularEpi⇒Epi)

open import Categories.Internal.Image regular using (RegularEpi-∘; RegularEpi-resp-≈; IsIso⇒RegularEpi; id-RegularEpi)
open import Categories.Internal.Subobject.Base regular extensive using (Cover; BinaryCover)

open Category 𝒞
open HomReasoning
open Cocartesian (Extensive.cocartesian extensive)
  using (∘[]; [_,_]; inject₁; inject₂; []-cong₂; +-swap; +-swap∘swap;
         i₁; i₂; _+₁_; +₁∘i₁; +₁∘i₂; +₁∘+₁; +₁-cong₂; []∘+₁; +-g-η)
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
idᶜ = record { cover = id ; covers = id-RegularEpi }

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

-- Coproducts of regular epis are regular epis: coproducts of
-- coequalizer diagrams are coequalizer diagrams (colimits commute with
-- colimits).
RegularEpi-+₁ : ∀ {A B C D} {f : A ⇒ B} {g : C ⇒ D} → RegularEpi f → RegularEpi g → RegularEpi (f +₁ g)
RegularEpi-+₁ {f = f} {g} rf rg = record
  { h           = F.h +₁ G.h
  ; g           = F.g +₁ G.g
  ; coequalizer = record
    { equality   = +₁∘+₁ ○ +₁-cong₂ QF.equality QG.equality ○ ⟺ +₁∘+₁
    ; coequalize = λ eq → [ QF.coequalize (at₁ eq) , QG.coequalize (at₂ eq) ]
    ; universal  = ⟺ +-g-η ○ []-cong₂ QF.universal QG.universal ○ ⟺ []∘+₁
    ; unique     = λ eq → ⟺ +-g-η ○ []-cong₂ (QF.unique (piece₁ eq)) (QG.unique (piece₂ eq))
    }
  }
  where
  module F = RegularEpi rf
  module G = RegularEpi rg
  module QF = IsCoequalizer F.coequalizer
  module QG = IsCoequalizer G.coequalizer
  at₁ : ∀ {Z} {q : _ ⇒ Z} → q ∘ (F.h +₁ G.h) ≈ q ∘ (F.g +₁ G.g) → (q ∘ i₁) ∘ F.h ≈ (q ∘ i₁) ∘ F.g
  at₁ eq = pullʳ (⟺ +₁∘i₁) ○ pullˡ eq ○ pullʳ +₁∘i₁ ○ sym-assoc
  at₂ : ∀ {Z} {q : _ ⇒ Z} → q ∘ (F.h +₁ G.h) ≈ q ∘ (F.g +₁ G.g) → (q ∘ i₂) ∘ G.h ≈ (q ∘ i₂) ∘ G.g
  at₂ eq = pullʳ (⟺ +₁∘i₂) ○ pullˡ eq ○ pullʳ +₁∘i₂ ○ sym-assoc
  piece₁ : ∀ {Z} {q : _ ⇒ Z} {w} → q ≈ w ∘ (f +₁ g) → q ∘ i₁ ≈ (w ∘ i₁) ∘ f
  piece₁ eq = (eq ⟩∘⟨refl) ○ pullʳ +₁∘i₁ ○ sym-assoc
  piece₂ : ∀ {Z} {q : _ ⇒ Z} {w} → q ≈ w ∘ (f +₁ g) → q ∘ i₂ ≈ (w ∘ i₂) ∘ g
  piece₂ eq = (eq ⟩∘⟨refl) ○ pullʳ +₁∘i₂ ○ sym-assoc

-- Covers of the two pieces of a binary cover make one cover of Γ, with
-- cover [ e₁ ∘ cover c₁ , e₂ ∘ cover c₂ ] definitionally.
glue-cover : (b : BinaryCover Γ) → Cover (BinaryCover.Γ₁ b) → Cover (BinaryCover.Γ₂ b) → Cover Γ
glue-cover b c₁ c₂ = record
  { cover  = [ e₁ b ∘ cover c₁ , e₂ b ∘ cover c₂ ]
  ; covers = RegularEpi-resp-≈ []∘+₁ (RegularEpi-∘ (RegularEpi-+₁ (Cover.covers c₁) (Cover.covers c₂)) (BinaryCover.covers b))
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

-- Pullbacks, opaque so that conversion never unfolds agda-categories'
-- product-and-equaliser construction (as in Subobject.Lattice).
private
  opaque
    pullback : ∀ {A B C} (f : A ⇒ C) (g : B ⇒ C) → Pullback f g
    pullback = FinitelyComplete.pullback (Regular.finitely-complete regular)

-- A cover d of Δ over the cover c of Γ, along g : Δ ⇒ Γ.
record PulledBack {Δ} (c : Cover Γ) (g : Δ ⇒ Γ) : Set (o ⊔ ℓ ⊔ e) where
  constructor pulled
  field
    cov    : Cover Δ
    lift   : Γ′ cov ⇒ Γ′ c
    square : g ∘ cover cov ≈ cover c ∘ lift

pullback-cover : ∀ {Δ} (c : Cover Γ) (g : Δ ⇒ Γ) → PulledBack c g
pullback-cover c g = pulled
  (record { cover  = P.p₂
          ; covers = Regular.pullback-of-regularepi-is-regularepi regular (cover c) (Cover.covers c) pb })
  P.p₁ (⟺ P.commute)
  where
  pb = pullback (cover c) g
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
  cover-epi eq = RegularEpi⇒Epi c.covers _ _ eq
