{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- The concrete Z = N + N of Categories.Object.Integers is an integers
-- object: an initial commutative ring object.
--
-- The map into a ring object R sends n ↦ n · 1 and negsuc n ↦ -((n+1) · 1).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Integers.Universal
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)

import Categories.Object.Integers
module ℤ = Categories.Object.Integers regular extensive pnno
open ℤ using (Z; fromℕ; ℤ)
open ℤ.ℕ using (cartesian; s)

open import Categories.Object.CommutativeRing cartesian
open import Categories.Object.NumberObjects cartesian pnno

open Category 𝒞
open HomReasoning
open Cocartesian (Extensive.cocartesian extensive) using ([_,_]; i₁)
open CommutativeRing⇒ using (arr)

-- n ↦ n · 1 in ℤ is the inclusion of N.
fromℕᴿ-ℤ : fromℕᴿ ℤ ≈ fromℕ
fromℕᴿ-ℤ = {!!}

module _ (R : CommutativeRing) where
  open CommutativeRing R using (neg)

  toRing : Z ⇒ CommutativeRing.Carrier R
  toRing = [ fromℕᴿ R , neg ∘ fromℕᴿ R ∘ s ]

  toRing⇒ : CommutativeRing⇒ ℤ R
  toRing⇒ = record
    { arr           = toRing
    ; preserves-add = {!!}
    ; preserves-mul = {!!}
    ; preserves-0   = {!!}
    ; preserves-1   = {!!}
    }

  -- Any ring map out of ℤ agrees with toRing: both send i₁ n to n · 1
  -- (fromℕᴿ-natural, fromℕᴿ-ℤ), and i₂ n = -(i₁ (n+1)).
  toRing-unique : ∀ (f : CommutativeRing⇒ ℤ R) → arr f ≈ toRing
  toRing-unique = {!!}

isIntegers : IsIntegers ℤ
isIntegers = record
  { hom    = toRing⇒
  ; unique = λ {R} f g → toRing-unique R f ○ ⟺ (toRing-unique R g)
  }
