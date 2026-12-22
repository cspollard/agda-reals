{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- do-notation for regular logic (⊤ ∧ ∃ ≐): a bind takes a local
-- witness, giving the new stage k and the value,
--
--   do k , n , p ← obtain h         -- h : ρ ⊪ ∃ᶠ N φ
--      give (f ∘ n) (… (q ↑ k) …)
--
-- and the rest of the block proves the goal at stage k. The result
-- descends along the cover by itself, whatever the goal is. Any library
-- statement of the form Locally P binds the same way.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Do.Regular
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁)
open import Categories.Internal.Logic regular extensive

open import Categories.Internal.Do.Base regular extensive public

open Category 𝒞
open Cover using (cover)

private variable
  Γ : Obj
  p : Level

infixl 1 _>>=_
_>>=_ : {g : Goal Γ} {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Locally P →
        (∀ {Δ} (kx : Σ[ k ∈ Δ ⇒ Γ ] P k) → ⊢ g ↾ proj₁ kx) → ⊢ g
_>>=_ {g = g} (c ▸ x) f = descend∃ g c (f (cover c , x))
