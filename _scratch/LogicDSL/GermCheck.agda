{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Can an ∃ witness be a value "defined on some cover", combined with
-- others on a common refinement?  No.  Such a value x, used twice, is
-- restricted along the two projections of the refinement.  If even
-- x − x = 0 holds there, then x was already defined on Γ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module GermCheck {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (Σ-syntax; _,_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Group as GroupProperties
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)
open import Categories.Diagram.Coequalizer 𝒞 using (IsCoequalizer)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive using (module CommutativeRing; CommutativeRing)

open Category 𝒞
open HomReasoning
open Cover using (Γ′; cover; covers)

module _ (R : CommutativeRing) where
  private
    module R = CommutativeRing R

  self-difference⇒descends :
    ∀ {Γ} (c : Cover Γ) (x : Γ′ c ⇒ R.Carrier) →
    let K = FinitelyComplete.pullback (Regular.finitely-complete regular) (cover c) (cover c)
        open Pullback K using (p₁; p₂)
    in (x ∘ p₁) R.- (x ∘ p₂) ≈ R.0# →
       Σ[ y ∈ Γ ⇒ R.Carrier ] y ∘ cover c ≈ x
  self-difference⇒descends {Γ} c x x−x≈0 =
    coequalize same , ⟺ universal
    where
    K = FinitelyComplete.pullback (Regular.finitely-complete regular) (cover c) (cover c)
    open Pullback K using (P; p₁; p₂; p₁∘universal≈h₁; p₂∘universal≈h₂)
    module G = GroupProperties (CommutativeRingᴬ.+-group (R.homRing P))
    open RegularEpi (covers c) using (h; g; coequalizer)
    open IsCoequalizer coequalizer using (equality; coequalize; universal)

    agree : x ∘ p₁ ≈ x ∘ p₂
    agree = G.x∙y⁻¹≈ε⇒x≈y _ _ x−x≈0

    -- (h , g) factors through the kernel pair
    same : x ∘ h ≈ x ∘ g
    same = (refl⟩∘⟨ ⟺ (p₁∘universal≈h₁ {eq = equality}))
         ○ sym-assoc ○ (agree ⟩∘⟨refl) ○ assoc
         ○ (refl⟩∘⟨ p₂∘universal≈h₂ {eq = equality})
