{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- Image factorisation in a regular category (Johnstone, Elephant A1.3;
-- Borceux, Handbook of Categorical Algebra 2, §2.1).
--
-- Every f factors as a regular epi (a cover) followed by a mono, and the
-- mono is the least subobject that f factors through. The image is
-- built as the coequaliser of the kernel pair of f.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)

module Categories.Internal.Image {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax)

open import Categories.Morphism 𝒞 using (_↣_; Mono; _≅_)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)

open Category 𝒞
open _↣_

private
  variable
    A B C : Obj
    f g : A ⇒ B

------------------------------------------------------------------------
-- Image factorisations

record Image (f : A ⇒ B) : Set (o ⊔ ℓ ⊔ e) where
  field
    {Im}          : Obj
    cover         : A ⇒ Im
    incl          : Im ↣ B
    cover-regular : RegularEpi cover
    factors       : mor incl ∘ cover ≈ f
    -- The image is the least subobject that f factors through.
    least         : ∀ {C} (m : C ↣ B) {g : A ⇒ C} → mor m ∘ g ≈ f →
                    Σ[ h ∈ Im ⇒ C ] mor m ∘ h ≈ mor incl

image : (f : A ⇒ B) → Image f
image = {!!}

------------------------------------------------------------------------
-- Covers (regular epis) in a regular category (Elephant A1.3.4–5)

-- Covers compose.
RegularEpi-∘ : RegularEpi f → RegularEpi g → RegularEpi (g ∘ f)
RegularEpi-∘ = {!!}

-- If g ∘ f is a cover, so is g.
RegularEpi-cancelʳ : RegularEpi (g ∘ f) → RegularEpi g
RegularEpi-cancelʳ = {!!}

-- A cover that is also mono is an isomorphism.
RegularEpi∧Mono⇒Iso : RegularEpi f → Mono f → Σ[ i ∈ A ≅ B ] _≅_.from i ≈ f
RegularEpi∧Mono⇒Iso = {!!}
