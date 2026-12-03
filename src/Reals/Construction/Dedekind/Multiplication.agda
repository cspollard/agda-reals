{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: multiplication of Dedekind reals. x · y is the cut whose lower
-- (upper) set is the q below (above) all four corner products of some
-- box a < x < b, c < y < d (Reals.Properties.Product). It is natural in
-- the stage, so it is an internal map ℝᴰ × ℝᴰ ⇒ ℝᴰ, and it is
-- commutative.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Internal.PowerObject as PO

module Reals.Construction.Dedekind.Multiplication
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing)
import Reals.Specification regular extensive pnno as S
open import Reals.Properties.Product regular extensive pnno isRationals using (MulLₛ; MulUₛ)
open import Reals.Properties.ProductLocated regular extensive pnno isRationals using (IsCut-·)
open import Reals.Properties.ProductShift regular extensive pnno isRationals using (module Lo; module Up)
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  module ℚ = CommutativeRing ℚ
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

  ⇔-trans : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → A ⇔ B → B ⇔ C → A ⇔ C
  ⇔-trans f g = mk⇔ (λ x → to g (to f x)) (λ z → from f (from g z))

  ⇔-sym : ∀ {a b} {A : Set a} {B : Set b} → A ⇔ B → B ⇔ A
  ⇔-sym f = mk⇔ (from f) (to f)

  Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  Lo x = lower (cutOf x)
  Up x = upper (cutOf x)

------------------------------------------------------------------------
-- The product

infixl 7 _·ᴰ_

private
  ML MU : Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  ML x y = MulLₛ (Lo x) (Up x) (Lo y) (Up y)
  MU x y = MulUₛ (Lo x) (Up x) (Lo y) (Up y)

opaque
  _·ᴰ_ : Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ
  x ·ᴰ y = make (ML x y) (MU x y) (IsCut-· (isCut x) (isCut y))

  lower-· : ∀ (x y : Γ ⇒ ℝᴰ) (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
            ⟨ g , s ⟩ ⊩ Lo (x ·ᴰ y) ⇔ ⟨ g , s ⟩ ⊩ ML x y
  lower-· x y g s = lower-make (ML x y) (MU x y) (IsCut-· (isCut x) (isCut y)) g s

  upper-· : ∀ (x y : Γ ⇒ ℝᴰ) (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
            ⟨ g , s ⟩ ⊩ Up (x ·ᴰ y) ⇔ ⟨ g , s ⟩ ⊩ MU x y
  upper-· x y g s = upper-make (ML x y) (MU x y) (IsCut-· (isCut x) (isCut y)) g s

------------------------------------------------------------------------
-- Naturality, the internal map, congruence

·ᴰ-∘ : ∀ (x y : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) → (x ·ᴰ y) ∘ h ≈ (x ∘ h) ·ᴰ (y ∘ h)
·ᴰ-∘ x y h = ℝᴰ-ext lw up
  where
  lw : ∀ {D} (g : D ⇒ _) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Lo ((x ·ᴰ y) ∘ h) ⇔ ⟨ g , s ⟩ ⊩ Lo ((x ∘ h) ·ᴰ (y ∘ h))
  lw g s = ⇔-trans (lower-∘ (x ·ᴰ y) h g s)
          (⇔-trans (lower-· x y (h ∘ g) s)
          (⇔-trans (⇔-sym (Lo.shift h (lower-∘ x h) (upper-∘ x h) (lower-∘ y h) (upper-∘ y h) g s))
                   (⇔-sym (lower-· (x ∘ h) (y ∘ h) g s))))
  up : ∀ {D} (g : D ⇒ _) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Up ((x ·ᴰ y) ∘ h) ⇔ ⟨ g , s ⟩ ⊩ Up ((x ∘ h) ·ᴰ (y ∘ h))
  up g s = ⇔-trans (upper-∘ (x ·ᴰ y) h g s)
          (⇔-trans (upper-· x y (h ∘ g) s)
          (⇔-trans (⇔-sym (Up.shift h (lower-∘ x h) (upper-∘ x h) (lower-∘ y h) (upper-∘ y h) g s))
                   (⇔-sym (upper-· (x ∘ h) (y ∘ h) g s))))

·ᴰ-cong : ∀ {x x′ y y′ : Γ ⇒ ℝᴰ} → x ≈ x′ → y ≈ y′ → x ·ᴰ y ≈ x′ ·ᴰ y′
·ᴰ-cong {x = x} {x′} {y} {y′} ex ey = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-· x y g s)
             (⇔-trans (Lo.cong (lo′ ex) (hi′ ex) (lo′ ey) (hi′ ey) g s) (⇔-sym (lower-· x′ y′ g s))))
  (λ g s → ⇔-trans (upper-· x y g s)
             (⇔-trans (Up.cong (lo′ ex) (hi′ ex) (lo′ ey) (hi′ ey) g s) (⇔-sym (upper-· x′ y′ g s))))
  where
  lo′ : ∀ {a b : Γ ⇒ ℝᴰ} → a ≈ b → ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Lo a ⇔ ⟨ id ∘ g , s ⟩ ⊩ Lo b
  lo′ {b = b} e g s = mk⇔
    (λ m → ⊩-resp-≈ {φ = Lo b} (⟨⟩-cong₂ (⟺ identityˡ) refl) (lower-resp (refl⟩∘⟨ e) g s m))
    (λ m → lower-resp (refl⟩∘⟨ ⟺ e) g s (⊩-resp-≈ {φ = Lo b} (⟨⟩-cong₂ identityˡ refl) m))
  hi′ : ∀ {a b : Γ ⇒ ℝᴰ} → a ≈ b → ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Up a ⇔ ⟨ id ∘ g , s ⟩ ⊩ Up b
  hi′ {b = b} e g s = mk⇔
    (λ m → ⊩-resp-≈ {φ = Up b} (⟨⟩-cong₂ (⟺ identityˡ) refl) (upper-resp (refl⟩∘⟨ e) g s m))
    (λ m → upper-resp (refl⟩∘⟨ ⟺ e) g s (⊩-resp-≈ {φ = Up b} (⟨⟩-cong₂ identityˡ refl) m))

-- Multiplication as an internal map.
mulᴰ : ℝᴰ ×ᶜ ℝᴰ ⇒ ℝᴰ
mulᴰ = π₁ ·ᴰ π₂

·ᴰ-via-mul : ∀ (x y : Γ ⇒ ℝᴰ) → mulᴰ ∘ ⟨ x , y ⟩ ≈ x ·ᴰ y
·ᴰ-via-mul x y = ·ᴰ-∘ π₁ π₂ ⟨ x , y ⟩ ○ ·ᴰ-cong project₁ project₂

------------------------------------------------------------------------
-- Commutativity

·ᴰ-comm : ∀ (x y : Γ ⇒ ℝᴰ) → x ·ᴰ y ≈ y ·ᴰ x
·ᴰ-comm x y = ℝᴰ-ext
  (λ g s → mk⇔ (λ m → from (lower-· y x g s) (Lo.comm (Lo x) (Up x) (Lo y) (Up y) g s (to (lower-· x y g s) m)))
               (λ m → from (lower-· x y g s) (Lo.comm (Lo y) (Up y) (Lo x) (Up x) g s (to (lower-· y x g s) m))))
  (λ g s → mk⇔ (λ m → from (upper-· y x g s) (Up.comm (Lo x) (Up x) (Lo y) (Up y) g s (to (upper-· x y g s) m)))
               (λ m → from (upper-· x y g s) (Up.comm (Lo y) (Up y) (Lo x) (Up x) g s (to (upper-· y x g s) m))))
