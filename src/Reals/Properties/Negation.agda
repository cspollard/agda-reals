{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The negation of a cut (M7; HoTT book §11.2.1): L₋ = { q | −q ∈ U }, U₋ = { q | −q ∈ L }.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Negation
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.AbelianGroup as AGP

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
open import Reals.Properties.Cuts regular extensive pnno isRationals using (swapᵇ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  module QP (Γ : Obj) = AGP (CommutativeRingᴬ.+-abelianGroup (ℚ.homRing Γ))
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  inv : ∀ {D} (q : D ⇒ Qᶜ) → ℚ.- (ℚ.- q) ≈ q
  inv {D} q = QP.⁻¹-involutive D q

  neg-anti : ∀ {D} {x y : D ⇒ Qᶜ} → x ℚo.< y → ℚ.- y ℚo.< ℚ.- x
  neg-anti {D} {x} {y} p = OFP.0<-⇒< Qf (ℚo.<-resp-≈ refl eq (OFP.<⇒0<- Qf p))
    where
    eq : y ℚ.- x ≈ (ℚ.- x) ℚ.- (ℚ.- y)
    eq = QH.+-comm D y (ℚ.- x) ○ QH.+-congˡ D (QH.sym D (inv y))

------------------------------------------------------------------------
-- The formula "−q ∈ φ"

module _ {Γ} (φ : Sub (Γ ×ᶜ Qᶜ)) where
  opaque
    Negₛ : Sub (Γ ×ᶜ Qᶜ)
    Negₛ = ⟨ π₁ , ℚ.- π₂ ⟩ ^* φ

    ⊩-Neg : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Negₛ ⇔ ⟨ g , ℚ.- q ⟩ ⊩ φ
    ⊩-Neg {Δ} g q = mk⇔
      (λ m → ⊩-resp-≈ {φ = φ} eq (to (⊩-^* {a = ⟨ g , q ⟩} ⟨ π₁ , ℚ.- π₂ ⟩ {φ}) m))
      (λ m → from (⊩-^* {a = ⟨ g , q ⟩} ⟨ π₁ , ℚ.- π₂ ⟩ {φ}) (⊩-resp-≈ {φ = φ} (⟺ eq) m))
      where
      eq : ⟨ π₁ , ℚ.- π₂ ⟩ ∘ ⟨ g , q ⟩ ≈ ⟨ g , ℚ.- q ⟩
      eq = ⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℚ.∘-- π₂ ⟨ g , q ⟩ ○ QH.-‿cong Δ project₂)

  -- −q ∈ φ, with q given as a negation
  ⊩-Neg-neg : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , ℚ.- q ⟩ ⊩ Negₛ ⇔ ⟨ g , q ⟩ ⊩ φ
  ⊩-Neg-neg g q = mk⇔
    (λ m → ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ refl (inv q)) (to (⊩-Neg g (ℚ.- q)) m))
    (λ m → from (⊩-Neg g (ℚ.- q)) (⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ refl (QH.sym _ (inv q))) m))

------------------------------------------------------------------------
-- The negation of a cut is a cut.

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module IC = S.IsCut ic

    inh : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} → (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ φ) →
          Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Negₛ φ
    inh {φ} (c , q , m) = c , ℚ.- q , from (⊩-Neg-neg φ (cover c) q) m

    RL RU : ∀ {Δ} (φ : Sub (Γ ×ᶜ Qᶜ)) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Set _
    RL {Δ} φ g q = Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ φ)
    RU {Δ} φ g q = Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ φ)

    -- rounding of −U from rounding of U
    rL→ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → RU U g (ℚ.- q) → RL (Negₛ U) g q
    rL→ g q (c , r , lt , m) =
        c , ℚ.- r
      , ℚo.<-resp-≈ (inv (q ∘ cover c)) refl (neg-anti (ℚo.<-resp-≈ refl (ℚ.∘-- q (cover c)) lt))
      , from (⊩-Neg-neg U (g ∘ cover c) r) m

    rL← : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → RL (Negₛ U) g q → RU U g (ℚ.- q)
    rL← g q (c , r , lt , m) =
        c , ℚ.- r
      , ℚo.<-resp-≈ refl (QH.sym _ (ℚ.∘-- q (cover c))) (neg-anti lt)
      , to (⊩-Neg U (g ∘ cover c) r) m

    rU→ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → RL L g (ℚ.- q) → RU (Negₛ L) g q
    rU→ g q (c , r , lt , m) =
        c , ℚ.- r
      , ℚo.<-resp-≈ refl (inv (q ∘ cover c)) (neg-anti (ℚo.<-resp-≈ (ℚ.∘-- q (cover c)) refl lt))
      , from (⊩-Neg-neg L (g ∘ cover c) r) m

    rU← : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → RU (Negₛ L) g q → RL L g (ℚ.- q)
    rU← g q (c , r , lt , m) =
        c , ℚ.- r
      , ℚo.<-resp-≈ (QH.sym _ (ℚ.∘-- q (cover c))) refl (neg-anti lt)
      , to (⊩-Neg L (g ∘ cover c) r) m

    loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} →
          Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , (ℚ.- r) ∘ e₁ b ⟩ ⊩ L × ⟨ g ∘ e₂ b , (ℚ.- q) ∘ e₂ b ⟩ ⊩ U) →
          Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ Negₛ U × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ Negₛ L)
    loc g {q} {r} (b , l , u) =
        swapᵇ b
      , from (⊩-Neg U (g ∘ e₂ b) (q ∘ e₂ b)) (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ refl (ℚ.∘-- q (e₂ b))) u)
      , from (⊩-Neg L (g ∘ e₁ b) (r ∘ e₁ b)) (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ refl (ℚ.∘-- r (e₁ b))) l)

  IsCut-neg : S.IsCut isRationals (Negₛ U) (Negₛ L)
  IsCut-neg = record
    { inhabitedL = inh IC.inhabitedU
    ; inhabitedU = inh IC.inhabitedL
    ; roundedL   = λ g q → mk⇔
        (λ m → rL→ g q (to (IC.roundedU g (ℚ.- q)) (to (⊩-Neg U g q) m)))
        (λ w → from (⊩-Neg U g q) (from (IC.roundedU g (ℚ.- q)) (rL← g q w)))
    ; roundedU   = λ g q → mk⇔
        (λ m → rU→ g q (to (IC.roundedL g (ℚ.- q)) (to (⊩-Neg L g q) m)))
        (λ w → from (⊩-Neg L g q) (from (IC.roundedL g (ℚ.- q)) (rU← g q w)))
    ; disjoint   = λ g q l u → IC.disjoint g (ℚ.- q) (to (⊩-Neg L g q) u) (to (⊩-Neg U g q) l)
    ; located    = λ g lt → loc g (IC.located g (neg-anti lt))
    }
