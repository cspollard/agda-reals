{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: negation of Dedekind reals. −x is the cut
--   ({ q | −q ∈ U x }, { q | −q ∈ L x })
-- (Reals.Properties.Negation), natural in the stage. Also 0 < 1.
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

module Reals.Construction.Dedekind.Negation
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
open import Reals.Properties.Negation regular extensive pnno isRationals using (Negₛ; ⊩-Neg; IsCut-neg)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ using (_<_)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘) renaming (_×_ to _×ᶜ_)

private
  module ℚ = CommutativeRing ℚ
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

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
-- Negation

infix 8 -ᴰ_

opaque
  -ᴰ_ : Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ
  -ᴰ x = make (Negₛ (Up x)) (Negₛ (Lo x)) (IsCut-neg (isCut x))

  lower-neg : ∀ (x : Γ ⇒ ℝᴰ) (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
              ⟨ g , s ⟩ ⊩ Lo (-ᴰ x) ⇔ ⟨ g , ℚ.- s ⟩ ⊩ Up x
  lower-neg x g s = ⇔-trans (lower-make (Negₛ (Up x)) (Negₛ (Lo x)) (IsCut-neg (isCut x)) g s)
                            (⊩-Neg (Up x) g s)

  upper-neg : ∀ (x : Γ ⇒ ℝᴰ) (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
              ⟨ g , s ⟩ ⊩ Up (-ᴰ x) ⇔ ⟨ g , ℚ.- s ⟩ ⊩ Lo x
  upper-neg x g s = ⇔-trans (upper-make (Negₛ (Up x)) (Negₛ (Lo x)) (IsCut-neg (isCut x)) g s)
                            (⊩-Neg (Lo x) g s)

-ᴰ-∘ : ∀ (x : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) → (-ᴰ x) ∘ h ≈ -ᴰ (x ∘ h)
-ᴰ-∘ x h = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-∘ (-ᴰ x) h g s) (⇔-trans (lower-neg x (h ∘ g) s)
             (⇔-trans (⇔-sym (upper-∘ x h g (ℚ.- s))) (⇔-sym (lower-neg (x ∘ h) g s)))))
  (λ g s → ⇔-trans (upper-∘ (-ᴰ x) h g s) (⇔-trans (upper-neg x (h ∘ g) s)
             (⇔-trans (⇔-sym (lower-∘ x h g (ℚ.- s))) (⇔-sym (upper-neg (x ∘ h) g s)))))

-- Negation as an internal map.
negᴰ : ℝᴰ ⇒ ℝᴰ
negᴰ = -ᴰ id

-ᴰ-via-neg : ∀ (x : Γ ⇒ ℝᴰ) → negᴰ ∘ x ≈ -ᴰ x
-ᴰ-via-neg x = -ᴰ-∘ id x ○ ℝᴰ-ext
  (λ g s → ⇔-trans (lower-neg (id ∘ x) g s) (⇔-trans (mk⇔ (upper-resp (refl⟩∘⟨ identityˡ) g (ℚ.- s))
                                                           (upper-resp (refl⟩∘⟨ ⟺ identityˡ) g (ℚ.- s)))
                                                 (⇔-sym (lower-neg x g s))))
  (λ g s → ⇔-trans (upper-neg (id ∘ x) g s) (⇔-trans (mk⇔ (lower-resp (refl⟩∘⟨ identityˡ) g (ℚ.- s))
                                                           (lower-resp (refl⟩∘⟨ ⟺ identityˡ) g (ℚ.- s)))
                                                 (⇔-sym (upper-neg x g s))))

------------------------------------------------------------------------
-- 0 < 1

0<1ᴰ : ⌜ ℚ.0# {Γ} ⌝ᴰ < ⌜ ℚ.1# ⌝ᴰ
0<1ᴰ = ⌜⌝-mono-< (OFP.0<1′ Qf)
