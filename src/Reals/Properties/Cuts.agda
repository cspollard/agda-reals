{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Elementary facts about cuts (M7): the upper part is closed upwards,
-- the lower part downwards, and every lower rational lies below every
-- upper one; being a cut is stable under reindexing (IsCut-^*) and
-- depends only on the forcing clauses (IsCut-resp).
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

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂; _⁂_) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj




-- A locally inhabited formula is locally inhabited at every stage.
inhabited-at : ∀ {X} {φ : Sub (Γ ×ᶜ X)} →
               Locally (λ k → Σ[ q ∈ _ ⇒ X ] ⟨ k , q ⟩ ⊩ φ) →
               ∀ {D} (g : D ⇒ Γ) → Locally (λ k → Σ[ q ∈ _ ⇒ X ] ⟨ g ∘ k , q ⟩ ⊩ φ)
inhabited-at {X = X} {φ} (c ▸ (q , m)) {D} g = go (pullback-cover c g)
  where
  go : Σ[ d ∈ Cover D ] Σ[ k ∈ Γ′ d ⇒ Γ′ c ] g ∘ cover d ≈ cover c ∘ k →
       Locally (λ k → Σ[ q ∈ _ ⇒ X ] ⟨ g ∘ k , q ⟩ ⊩ φ)
  go (d , k , eq) = d ▸ (q ∘ k , ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ eq) refl) (⊩-later {φ = φ} k m))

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
    go (c ▸ (r′ , r<r′ , l′)) =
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
          Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ φ) →
          Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ ψ)
    inh e (c ▸ (q , m)) = c ▸ (q , to (e (cover c) q) m)

    -- a rounding witness, moved along e
    Rnd : ∀ {Δ} (φ : Sub (Γ ×ᶜ Qᶜ)) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
          (∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)) → Set (o ⊔ ℓ ⊔ e)
    Rnd {Δ} φ g q R = Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R (q ∘ k) r × ⟨ g ∘ k , r ⟩ ⊩ φ))

    rnd : ∀ {φ ψ : Sub (Γ ×ᶜ Qᶜ)} →
          (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ φ ⇔ ⟨ g , q ⟩ ⊩ ψ) →
          ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)) →
          Rnd φ g q R → Rnd ψ g q R
    rnd e g q R (c ▸ (r , lt , m)) = c ▸ (r , lt , to (e (g ∘ cover c) r) m)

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

------------------------------------------------------------------------
-- Cuts are stable under reindexing the parameters.

module _ {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module IC = S.IsCut ic

  IsCut-^* : ∀ {Δ} (h : Δ ⇒ Γ) → S.IsCut isRationals ((h ⁂ id) ^* L) ((h ⁂ id) ^* U)
  IsCut-^* {Δ} h = record
    { inhabitedL = inh {φ = L} (inhabited-at {φ = L} IC.inhabitedL h)
    ; inhabitedU = inh {φ = U} (inhabited-at {φ = U} IC.inhabitedU h)
    ; roundedL   = λ g q → mk⇔
        (λ m → rnd {φ = L} g (to (IC.roundedL (h ∘ g) q) (to (⊩-⁂ {φ = L} h g q) m)))
        (λ w → from (⊩-⁂ {φ = L} h g q) (from (IC.roundedL (h ∘ g) q) (dnr {φ = L} g w)))
    ; roundedU   = λ g q → mk⇔
        (λ m → rnd {φ = U} g (to (IC.roundedU (h ∘ g) q) (to (⊩-⁂ {φ = U} h g q) m)))
        (λ w → from (⊩-⁂ {φ = U} h g q) (from (IC.roundedU (h ∘ g) q) (dnr {φ = U} g w)))
    ; disjoint   = λ g q l u → IC.disjoint (h ∘ g) q (to (⊩-⁂ {φ = L} h g q) l) (to (⊩-⁂ {φ = U} h g q) u)
    ; located    = λ g lt → loc g (IC.located (h ∘ g) lt)
    }
    where
    -- ⟨ g , q ⟩ in the pullback is ⟨ h ∘ g , q ⟩ in φ
    pull : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {D E} (g : D ⇒ Δ) (k : E ⇒ D) (r : E ⇒ Qᶜ) →
           ⟨ (h ∘ g) ∘ k , r ⟩ ⊩ φ → ⟨ g ∘ k , r ⟩ ⊩ (h ⁂ id) ^* φ
    pull {φ} g k r m = from (⊩-⁂ {φ = φ} h (g ∘ k) r) (⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ assoc refl) m)

    push : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {D E} (g : D ⇒ Δ) (k : E ⇒ D) (r : E ⇒ Qᶜ) →
           ⟨ g ∘ k , r ⟩ ⊩ (h ⁂ id) ^* φ → ⟨ (h ∘ g) ∘ k , r ⟩ ⊩ φ
    push {φ} g k r m = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ sym-assoc refl) (to (⊩-⁂ {φ = φ} h (g ∘ k) r) m)

    inh : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} → Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ h ∘ k , q ⟩ ⊩ φ) →
          Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ (h ⁂ id) ^* φ)
    inh {φ} = mapᴸ λ k (q , m) → q , from (⊩-⁂ {φ = φ} h k q) m

    rnd : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {D} (g : D ⇒ Δ) {R : ∀ {E} → E ⇒ D → E ⇒ Qᶜ → Set (ℓ ⊔ e)} →
          Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R k r × ⟨ (h ∘ g) ∘ k , r ⟩ ⊩ φ)) →
          Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R k r × ⟨ g ∘ k , r ⟩ ⊩ (h ⁂ id) ^* φ))
    rnd {φ} g = mapᴸ λ k (r , lt , m) → r , lt , pull {φ} g k r m

    dnr : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {D} (g : D ⇒ Δ) {R : ∀ {E} → E ⇒ D → E ⇒ Qᶜ → Set (ℓ ⊔ e)} →
          Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R k r × ⟨ g ∘ k , r ⟩ ⊩ (h ⁂ id) ^* φ)) →
          Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R k r × ⟨ (h ∘ g) ∘ k , r ⟩ ⊩ φ))
    dnr {φ} g = mapᴸ λ k (r , lt , m) → r , lt , push {φ} g k r m

    loc : ∀ {D} (g : D ⇒ Δ) {q r : D ⇒ Qᶜ} →
          Σ[ b ∈ BinaryCover D ] (⟨ (h ∘ g) ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ L × ⟨ (h ∘ g) ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U) →
          Σ[ b ∈ BinaryCover D ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ (h ⁂ id) ^* L ×
                                  ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ (h ⁂ id) ^* U)
    loc g {q} {r} (b , l , u) = b , pull {L} g (e₁ b) (q ∘ e₁ b) l , pull {U} g (e₂ b) (r ∘ e₂ b) u
