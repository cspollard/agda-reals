{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Terms over a stage, as syntax (Johnstone, Elephant D1.2: terms of the
-- internal language; Crole, Categories for Types, ch. 4).
--
-- A generalised element is a morphism Δ ⇒ X, so restricting it along
-- k : Δ′ ⇒ Δ is composition, and pushing k through an expression such as
-- x ∘ ⟨ a , n ⟩ + ε n costs an equation per operation (⟨⟩∘, assoc, …).
-- Here such an expression is a term t : Tm Δ X: leaves are generalised
-- elements (‵ m) and constants (‵! c), nodes apply a morphism (f ⊚ t) or
-- pair (‵⟨ s , t ⟩). Restriction t [ k ] moves k to the leaves, and one
-- lemma, ⟦⟧-∘, is the equation for every expression:
--
--   ⟦ t ⟧ ∘ k ≈ ⟦ t [ k ] ⟧
--
-- ⟦_⟧ and _[_] compute on concrete terms, so ⟦ t [ k ] ⟧ is
-- definitionally the restricted expression as one would write it, with
-- composites nested to the right (g ∘ k ∘ j). For ring operations, which
-- are add ∘ ⟨ _ , _ ⟩ and so on, see the term syntax in CommutativeRing.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)

module Categories.Internal.Term
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where

open import Level using (_⊔_)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian) using (_×_; ⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique₂)

private
  variable
    Δ Δ′ Δ″ X Y : Obj

infixr 9 _⊚_
infixl 10 _[_]

data Tm (Δ : Obj) : Obj → Set (o ⊔ ℓ) where
  ‵_     : (m : Δ ⇒ X) → Tm Δ X                 -- a generalised element
  ‵!     : (c : ⊤ ⇒ X) → Tm Δ X                 -- a global constant, c ∘ !
  _⊚_    : (f : Y ⇒ X) → Tm Δ Y → Tm Δ X        -- f ∘ t
  ‵⟨_,_⟩ : Tm Δ X → Tm Δ Y → Tm Δ (X × Y)      -- ⟨ s , t ⟩

⟦_⟧ : Tm Δ X → Δ ⇒ X
⟦ ‵ m ⟧        = m
⟦ ‵! c ⟧       = c ∘ !
⟦ f ⊚ t ⟧      = f ∘ ⟦ t ⟧
⟦ ‵⟨ s , t ⟩ ⟧ = ⟨ ⟦ s ⟧ , ⟦ t ⟧ ⟩

-- Restriction along k: precompose every generalised element with k. A
-- leaf m becomes m ⊚ ‵ k, so restricting along k and then j interprets
-- as m ∘ k ∘ j, right-nested like composites of covers and of the
-- stages in Locally: ⟦ t [ k ] [ j ] ⟧ and ⟦ t [ k ∘ j ] ⟧ agree
-- definitionally on concrete terms.
_[_] : Tm Δ X → Δ′ ⇒ Δ → Tm Δ′ X
(‵ m) [ k ]        = m ⊚ ‵ k
‵! c [ k ]         = ‵! c
(f ⊚ t) [ k ]      = f ⊚ t [ k ]
‵⟨ s , t ⟩ [ k ]   = ‵⟨ s [ k ] , t [ k ] ⟩

------------------------------------------------------------------------
-- Headline lemmas.

-- Substitution: restriction commutes with interpretation.
⟦⟧-∘ : (t : Tm Δ X) (k : Δ′ ⇒ Δ) → ⟦ t ⟧ ∘ k ≈ ⟦ t [ k ] ⟧
⟦⟧-∘ (‵ m)        k = Equiv.refl
⟦⟧-∘ (‵! c)       k = assoc ○ (refl⟩∘⟨ !-unique₂)
⟦⟧-∘ (f ⊚ t)      k = assoc ○ (refl⟩∘⟨ ⟦⟧-∘ t k)
⟦⟧-∘ ‵⟨ s , t ⟩   k = ⟨⟩∘ ○ ⟨⟩-cong₂ (⟦⟧-∘ s k) (⟦⟧-∘ t k)

-- Restricting twice is restricting along the composite.
[]-∘ : (t : Tm Δ X) (k : Δ′ ⇒ Δ) (j : Δ″ ⇒ Δ′) → ⟦ t [ k ] [ j ] ⟧ ≈ ⟦ t [ k ∘ j ] ⟧
[]-∘ (‵ m)        k j = Equiv.refl
[]-∘ (‵! c)       k j = Equiv.refl
[]-∘ (f ⊚ t)      k j = refl⟩∘⟨ []-∘ t k j
[]-∘ ‵⟨ s , t ⟩   k j = ⟨⟩-cong₂ ([]-∘ s k j) ([]-∘ t k j)
