{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: negation of Dedekind reals. −x is the cut
--   ({ q | −q ∈ U x }, { q | −q ∈ L x })
-- (Categories.Object.Reals.Properties.Negation), natural in the stage.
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

module Categories.Object.Reals.Construction.Dedekind.Negation
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Function.Bundles using (_⇔_)
open import Function.Construct.Symmetry using (⇔-sym)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing)
open import Categories.Object.Reals.Properties.Negation regular extensive pnno isRationals using (Negₛ; ⊩-Neg; IsCut-neg)
open import Categories.Object.Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)

private
  module ℚ = CommutativeRing ℚ
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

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
  (λ g s → ⇔-trans (lower-neg (id ∘ x) g s) (⇔-trans (Up-resp identityˡ g (ℚ.- s)) (⇔-sym (lower-neg x g s))))
  (λ g s → ⇔-trans (upper-neg (id ∘ x) g s) (⇔-trans (Lo-resp identityˡ g (ℚ.- s)) (⇔-sym (upper-neg x g s))))
