{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Induction for subobjects of A × N (Johnstone, Elephant A2.5.2).
--
-- If φ ↣ A × N contains the zero section and is closed under the
-- successor, it contains everything: ⟨ a , n ⟩ ⊩ φ at every stage. The
-- proof is Recursion.Induction with the subobject's mono in place of an
-- equaliser: recursion gives h : A × N ⇒ dom φ, and ι ∘ h = id by
-- uniqueness of the recursor.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.Induction
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ)

open import Categories.Internal.Logic regular extensive

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N; s; zero; suc)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⟨⟩∘; ⟨⟩-cong₂; g-η) renaming (_×_ to _×ᶜ_)
open ParametrizedNNO pnno using (universal; commute₁; commute₂) renaming (unique to nno-unique)
open _⊩_ using (witness; factors)

N-ind-⊩ : ∀ {A} (φ : Sub (A ×ᶜ N)) →
          (∀ {Γ} (a : Γ ⇒ A) → ⟨ a , zero ⟩ ⊩ φ) →
          (∀ {Γ} (a : Γ ⇒ A) (n : Γ ⇒ N) → ⟨ a , n ⟩ ⊩ φ → ⟨ a , suc n ⟩ ⊩ φ) →
          ∀ {Γ} (a : Γ ⇒ A) (n : Γ ⇒ N) → ⟨ a , n ⟩ ⊩ φ
N-ind-⊩ {A} φ hz hs a n = mk⊩ (h ∘ ⟨ a , n ⟩) (pullˡ eh ○ identityˡ)
  where
  ι = ιₛ φ
  base-⊩ = hz (id {A})
  step-⊩ = hs (π₁ ∘ ι) (π₂ ∘ ι) (⊩-resp-≈ {φ = φ} (⟺ g-η) (⊩-ι φ))
  base = witness base-⊩
  step = witness step-⊩

  step-ι : (id ⁂ s) ∘ ι ≈ ι ∘ step
  step-ι = ⟨⟩∘ ○ ⟨⟩-cong₂ (identityˡ ⟩∘⟨refl) assoc ○ ⟺ (factors step-⊩)

  h = universal base step

  -- ι ∘ h and id are both universal ⟨ id , zero ⟩ (id ⁂ s).
  eh : ι ∘ h ≈ id
  eh = nno-unique (⟺ (factors base-⊩) ○ (refl⟩∘⟨ commute₁) ○ sym-assoc)
                  (sym-assoc ○ (step-ι ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ commute₂) ○ sym-assoc)
     ○ ⟺ (nno-unique (⟺ identityˡ) (identityʳ ○ ⟺ identityˡ))
