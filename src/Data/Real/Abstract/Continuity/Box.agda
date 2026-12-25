{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Uniform continuity on a box Πᵢ<d [ l i , u i ] in modulus form
-- (Bishop–Bridges, Constructive Analysis: uniform continuity on a
-- compact set, with the ℓ∞ distance), over an ordered Heyting field with
-- a pseudo-ordered lattice.  The one-variable case is
-- Data.Real.Abstract.Continuity.
--
--   Point                   a point of Aᵈ, as a family ℕ → A of which
--                           the coordinates i < d count (so the finite
--                           sums Σ[< n ] of Series.Base apply, with their
--                           lemmas)
--   x ∈ᴮ[ l , u ]           x lies in the box
--   Close d δ x y           ∣ x i - y i ∣ ≤ δ for every i < d
--   IsUniformlyContinuousᴮ  a modulus ω with Close d 1/[1+ ω n ] x y →
--                           ∣ f x - f y ∣ ≤ 1/[1+ n ] on the box
--   Within d n l u f g      ∣ f x - g x ∣ ≤ 1/[1+ n ] on the box
--
-- At d = 1, box continuity of x ↦ f (x 0) is exactly the
-- IsUniformlyContinuous of f, with the same modulus (uc⇒ucᴮ, ucᴮ⇒uc).
--
-- Moved from agda-nn (https://github.com/cspollard/agda-nn, UAT.Base).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Continuity.Box
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base using (ℕ; zero; s≤s; z≤n) renaming (_<_ to _<ℕ_)
open import Level using () renaming (_⊔_ to _⊔ˡ_)

open IsOrderedHeytingField F using (_≤_; _-_)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)

------------------------------------------------------------------------
-- Points, boxes, distances

Point : Set a
Point = ℕ → A

-- x lies in the box Πᵢ<d [ l i , u i ].
infix 4 _∈ᴮ[_,_]
_∈ᴮ[_,_] : {d : ℕ} → Point → Point → Point → Set ℓ₃
_∈ᴮ[_,_] {d} x l u = ∀ i → i <ℕ d → x i ∈[ l i , u i ]

Close : (d : ℕ) → A → Point → Point → Set ℓ₃
Close d δ x y = ∀ i → i <ℕ d → ∣ x i - y i ∣ ≤ δ

------------------------------------------------------------------------
-- Uniform continuity and approximation

record IsUniformlyContinuousᴮ (d : ℕ) (l u : Point) (f : Point → A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → _∈ᴮ[_,_] {d} x l u → _∈ᴮ[_,_] {d} y l u →
          Close d 1/[1+ ω n ] x y → ∣ f x - f y ∣ ≤ 1/[1+ n ]

Within : (d n : ℕ) (l u : Point) → (Point → A) → (Point → A) → Set (a ⊔ˡ ℓ₃)
Within d n l u f g = ∀ x → _∈ᴮ[_,_] {d} x l u → ∣ f x - g x ∣ ≤ 1/[1+ n ]

------------------------------------------------------------------------
-- One variable

module _ {l u : Point} {f : A → A} where

  uc⇒ucᴮ : IsUniformlyContinuous (l 0) (u 0) f →
           IsUniformlyContinuousᴮ 1 l u (λ x → f (x 0))
  uc⇒ucᴮ uc = record
    { ω   = ω
    ; est = λ n x y x∈ y∈ c →
        est n (x 0) (y 0) (x∈ 0 (s≤s z≤n)) (y∈ 0 (s≤s z≤n)) (c 0 (s≤s z≤n))
    }
    where open IsUniformlyContinuous uc

  ucᴮ⇒uc : IsUniformlyContinuousᴮ 1 l u (λ x → f (x 0)) →
           IsUniformlyContinuous (l 0) (u 0) f
  ucᴮ⇒uc uc = record
    { ω   = ω
    ; est = λ n x y x∈ y∈ h →
        est n (λ _ → x) (λ _ → y) (const∈ x∈) (const∈ y∈) (const-close h)
    }
    where
    open IsUniformlyContinuousᴮ uc

    const∈ : ∀ {x} → x ∈[ l 0 , u 0 ] → _∈ᴮ[_,_] {1} (λ _ → x) l u
    const∈ x∈ zero (s≤s z≤n) = x∈

    const-close : ∀ {x y δ} → ∣ x - y ∣ ≤ δ → Close 1 δ (λ _ → x) (λ _ → y)
    const-close h zero (s≤s z≤n) = h
