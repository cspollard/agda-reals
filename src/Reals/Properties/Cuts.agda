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

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Internal.Image regular using (RegularEpi-∘; RegularEpi-resp-≈; IsIso⇒RegularEpi)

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
open Cocartesian (Extensive.cocartesian extensive)
  using (∘[]; [_,_]; i₁; i₂; inject₁; inject₂; []-cong₂; +-swap; +-swap∘swap)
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

-- A binary cover of the piece of a cover is a binary cover.
infixr 9 _⊙ᵇ_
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

-- A locally inhabited formula is locally inhabited at every stage.
inhabited-at : ∀ {X} {φ : Sub (Γ ×ᶜ X)} →
               (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ X ] ⟨ cover c , q ⟩ ⊩ φ) →
               ∀ {D} (g : D ⇒ Γ) → Σ[ d ∈ Cover D ] Σ[ q ∈ Γ′ d ⇒ X ] ⟨ g ∘ cover d , q ⟩ ⊩ φ
inhabited-at {X = X} {φ} (c , q , m) {D} g = go (pullback-cover c g)
  where
  go : Σ[ d ∈ Cover D ] Σ[ k ∈ Γ′ d ⇒ Γ′ c ] g ∘ cover d ≈ cover c ∘ k →
       Σ[ d ∈ Cover D ] Σ[ q ∈ Γ′ d ⇒ X ] ⟨ g ∘ cover d , q ⟩ ⊩ φ
  go (d , k , eq) = d , q ∘ k , ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ eq) refl) (⊩-later {φ = φ} k m)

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

------------------------------------------------------------------------
-- Being a cut depends only on the forcing clauses of L and U.

module _ {L U L′ U′ : Sub (Γ ×ᶜ Qᶜ)}
  (eL : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L ⇔ ⟨ g , q ⟩ ⊩ L′)
  (eU : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U ⇔ ⟨ g , q ⟩ ⊩ U′)
  where
  private
    inh : ∀ {φ ψ : Sub (Γ ×ᶜ Qᶜ)} →
          (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ φ ⇔ ⟨ g , q ⟩ ⊩ ψ) →
          (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ φ) →
          (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ ψ)
    inh e (c , q , m) = c , q , to (e (cover c) q) m

    -- a rounding witness, moved along e
    Rnd : ∀ {Δ} (φ : Sub (Γ ×ᶜ Qᶜ)) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
          (∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
    Rnd {Δ} φ g q R = Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (R (q ∘ cover c) r × ⟨ g ∘ cover c , r ⟩ ⊩ φ)

    rnd : ∀ {φ ψ : Sub (Γ ×ᶜ Qᶜ)} →
          (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ φ ⇔ ⟨ g , q ⟩ ⊩ ψ) →
          ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)) →
          Rnd φ g q R → Rnd ψ g q R
    rnd e g q R (c , r , lt , m) = c , r , lt , to (e (g ∘ cover c) r) m

    sym⇔ : ∀ {φ ψ : Sub (Γ ×ᶜ Qᶜ)} →
           (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ φ ⇔ ⟨ g , q ⟩ ⊩ ψ) →
           (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ ψ ⇔ ⟨ g , q ⟩ ⊩ φ)
    sym⇔ e g q = mk⇔ (from (e g q)) (to (e g q))

    _<′_ _>′_ : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
    a <′ b = a ℚo.< b
    a >′ b = b ℚo.< a

  IsCut-resp : S.IsCut isRationals L U → S.IsCut isRationals L′ U′
  IsCut-resp ic = record
    { inhabitedL = inh eL IC.inhabitedL
    ; inhabitedU = inh eU IC.inhabitedU
    ; roundedL   = λ {Δ} g q → mk⇔
        (λ m → rnd eL g q _<′_ (to (IC.roundedL g q) (from (eL g q) m)))
        (λ w → to (eL g q) (from (IC.roundedL g q) (rnd (sym⇔ eL) g q _<′_ w)))
    ; roundedU   = λ {Δ} g q → mk⇔
        (λ m → rnd eU g q _>′_ (to (IC.roundedU g q) (from (eU g q) m)))
        (λ w → to (eU g q) (from (IC.roundedU g q) (rnd (sym⇔ eU) g q _>′_ w)))
    ; disjoint   = λ {Δ} g q l u → IC.disjoint g q (from (eL g q) l) (from (eU g q) u)
    ; located    = λ {Δ} g {q} {r} lt → loc g (IC.located g lt)
    }
    where
    module IC = S.IsCut ic
    loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} →
          (Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ L × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U)) →
          (Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ L′ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U′))
    loc g {q} {r} (b , l , u) = b , to (eL (g ∘ e₁ b) (q ∘ e₁ b)) l , to (eU (g ∘ e₂ b) (r ∘ e₂ b)) u
