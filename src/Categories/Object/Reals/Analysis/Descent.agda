{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Descent of limits.
--
-- Convergence is local (limit-local): a sequence that converges on a
-- cover of Γ converges over Γ. Limits are unique (limit-unique), so a
-- limit that exists only locally, as Cauchy completeness and
-- Archimedes provide it, agrees with itself on overlaps and descends to
-- a global morphism (limit-descend; unique choice, Cover.descend).
--
-- This is how a function defined by a series (exp) becomes a morphism
-- C ⇒ C even though its convergence index is chosen only locally.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Analysis.Descent
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Cover using (Γ′; cover)

private
  variable
    Γ : Obj

  pos∘′ : ∀ {Δ E} {x : Δ ⇒ Carrier} (k : E ⇒ Δ) → 0# < x → 0# < x ∘ k
  pos∘′ k p = <-resp-≈ (∘-0 k) refl (<-stable k p)

-- Convergence on a cover is convergence.
limit-local : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} (c : Cover Γ) →
              Converges (x ∘ (cover c ⁂ id)) (l ∘ cover c) → Converges x l
limit-local {Γ} {x} {l} c cx {Δ} g ε p = go (pullback-cover c g)
  where
  Goal : ∀ {D} → D ⇒ Δ → Set _
  Goal k = Σ[ M ∈ _ ⇒ N ] Tail x l (g ∘ k) (ε ∘ k) M

  go : PulledBack c g → Locally Goal
  go (pulled d m eq) = fix (cx m (ε ∘ cover d) (pos∘′ (cover d) p))
    where
    cd = cover d
    cc = cover c

    fix : Locally (λ j → Σ[ M ∈ _ ⇒ N ] Tail (x ∘ (cc ⁂ id)) (l ∘ cc) (m ∘ j) ((ε ∘ cd) ∘ j) M) →
          Locally Goal
    fix (e′ ▸ (M , t)) = (d ⊙ e′) ▸ (M , mkTail λ h j →
        within-resp (assoc ⟩∘⟨refl)
          (assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ (sym-assoc ○ (⟺ E ⟩∘⟨refl)) identityˡ)))
          (assoc ○ (refl⟩∘⟨ (sym-assoc ○ (⟺ E ⟩∘⟨refl))))
          (tail t h j))
      where
      ce = cover e′
      E : g ∘ (cd ∘ ce) ≈ cc ∘ (m ∘ ce)
      E = sym-assoc ○ (eq ⟩∘⟨refl) ○ assoc

-- A limit that exists locally exists globally.
limit-descend : ∀ {x : Γ ×ᶜ N ⇒ Carrier} →
                Locally (λ k → Σ[ l ∈ _ ⇒ Carrier ] Converges (x ∘ (k ⁂ id)) l) →
                Σ[ l ∈ Γ ⇒ Carrier ] Converges x l
limit-descend {Γ} {x} (c ▸ (l , cl)) =
  proj₁ d , limit-local c (limit-resp refl (⟺ (proj₂ d)) cl)
  where
  cc = cover c

  X : ∀ {D} (h : D ⇒ Γ′ c) → (x ∘ (cc ⁂ id)) ∘ (h ⁂ id) ≈ x ∘ ((cc ∘ h) ⁂ id)
  X h = assoc ○ (refl⟩∘⟨ (⁂∘⁂ ○ ⁂-cong₂ refl identity²))

  d : Σ[ y ∈ Γ ⇒ Carrier ] y ∘ cc ≈ l
  d = descend c l λ h g eq →
    limit-unique (limit-resp (X h) refl (limit-stable h cl))
                 (limit-resp (X g ○ (refl⟩∘⟨ ⁂-cong₂ (⟺ eq) refl)) refl (limit-stable g cl))
