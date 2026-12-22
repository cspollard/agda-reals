{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shared proof kit, part 2: helpers that use absolute value (Lattice.Max).
-- See Categories.Object.Reals.Analysis.Kit.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.KitMax
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈)
open import Categories.Object.Reals.Specification regular extensive pnno using (Within)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F using (within⇔dist)
open import Categories.Object.Reals.Analysis.Kit regular extensive pnno F using (minus0)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (≤-ind)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
open Lattice.Lattice regular extensive F M using (∣_∣; ∘-∣∣; ∣∣-cong)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩)
  renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

W-abs : ∀ {ε u : Γ ⇒ C} → W ε u 0# ⇔ ∣ u ∣ ≤ ε
W-abs {u = u} = mk⇔ (λ w → ≤-resp-≈ F (∣∣-cong (minus0 u)) refl (to (within⇔dist M) w))
                    (λ p → from (within⇔dist M) (≤-resp-≈ F (∣∣-cong (⟺ (minus0 u))) refl p))

-- Induction on N for |u n| ≤ ε n.
within-ind : ∀ {A} (ε u : A ×ᶜ N ⇒ C) →
  (∀ {Δ} (a : Δ ⇒ A) → W (ε ∘ ⟨ a , ℕ.zero ⟩) (u ∘ ⟨ a , ℕ.zero ⟩) 0#) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → W (ε ∘ ⟨ a , n ⟩) (u ∘ ⟨ a , n ⟩) 0# →
     W (ε ∘ ⟨ a , ℕ.suc n ⟩) (u ∘ ⟨ a , ℕ.suc n ⟩) 0#) →
  ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → W (ε ∘ ⟨ a , n ⟩) (u ∘ ⟨ a , n ⟩) 0#
within-ind ε u base step a n =
  from W-abs (≤-resp-≈ F (∘-∣∣ u _) refl (≤-ind ∣ u ∣ ε
    (λ b → ≤-resp-≈ F (⟺ (∘-∣∣ u _)) refl (to W-abs (base b)))
    (λ b m p → ≤-resp-≈ F (⟺ (∘-∣∣ u _)) refl
                 (to W-abs (step b m (from W-abs (≤-resp-≈ F (∘-∣∣ u _) refl p)))))
    a n))
