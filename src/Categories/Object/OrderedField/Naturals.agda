{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The naturals in an ordered field object: n + 1 > 0, so every n + 1 is
-- invertible (the field is a PositivesInvertible ring, NumberObjects).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.OrderedField.Naturals
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; s) renaming (zero to zeroᴺ; suc to sucᴺ)
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₂; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)

private
  variable
    Γ : Obj

-- n + 1 > 0 in any ordered field, by induction on the subobject
-- {n | 0 < n + 1} of ⊤ × N.
fromℕ-suc-pos : (F : OrderedField) (n : Γ ⇒ N) →
                OrderedField._<_ F (OrderedField.0# F) (fromℕᴿ (OrderedField.commutativeRing F) ∘ sucᴺ n)
fromℕ-suc-pos F n = out ! n (N-ind-⊩ φ base step ! n)
  where
  module F = OrderedField F
  ι = fromℕᴿ F.commutativeRing

  ψ : ⊤ ×ᶜ N ⇒ F.Carrier ×ᶜ F.Carrier
  ψ = ⟨ F.0# , ι ∘ s ∘ π₂ ⟩

  φ : Sub (⊤ ×ᶜ N)
  φ = ψ ^* F.<ₛ

  ψ-at : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → ψ ∘ ⟨ a , m ⟩ ≈ ⟨ F.0# , ι ∘ sucᴺ m ⟩
  ψ-at a m = ⟨⟩∘ ○ ⟨⟩-cong₂ (F.∘-0 _) (pullʳ (pullʳ project₂))

  into : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → F.0# F.< ι ∘ sucᴺ m → ⟨ a , m ⟩ ⊩ φ
  into a m p = from (⊩-^* ψ {F.<ₛ}) (⊩-resp-≈ (⟺ (ψ-at a m)) p)

  out : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → ⟨ a , m ⟩ ⊩ φ → F.0# F.< ι ∘ sucᴺ m
  out a m q = ⊩-resp-≈ (ψ-at a m) (to (⊩-^* ψ {F.<ₛ}) q)

  0<1 : ∀ {Δ} → F.0# {Δ} F.< F.1#
  0<1 = F.<-resp-≈ (F.∘-0 !) (F.∘-1 !) (F.<-stable ! F.0<1)

  base : ∀ {Δ} (a : Δ ⇒ ⊤) → ⟨ a , zeroᴺ ⟩ ⊩ φ
  base {Δ} a = into a zeroᴺ (F.<-resp-≈ refl (⟺ one) 0<1)
    where
    module H = CommutativeRingᴬ (F.homRing Δ)
    one : ι ∘ sucᴺ zeroᴺ ≈ F.1#
    one = fromℕᴿ-suc {F.commutativeRing} zeroᴺ ○ H.+-congʳ (fromℕᴿ-zero {F.commutativeRing}) ○ H.+-identityˡ F.1#

  step : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → ⟨ a , m ⟩ ⊩ φ → ⟨ a , sucᴺ m ⟩ ⊩ φ
  step {Δ} a m q = into a (sucᴺ m)
    (F.<-resp-≈ refl (⟺ (fromℕᴿ-suc {F.commutativeRing} (sucᴺ m))) (F.<-trans (out a m q) x<x+1))
    where
    module H = CommutativeRingᴬ (F.homRing Δ)
    x = ι ∘ sucᴺ m
    x<x+1 : x F.< x F.+ F.1#
    x<x+1 = F.<-resp-≈ (H.+-identityˡ x) (H.+-comm F.1# x) (F.+-mono-< x 0<1)

-- So n + 1 is apart from 0, and has a (global) inverse. Opaque: the
-- inverse is built by descent along a cover, and unfolding it in the
-- types below (1/[1+ n ], embed) runs out of heap.
opaque
  positivesInvertible : (F : OrderedField) → PositivesInvertible (OrderedField.commutativeRing F)
  positivesInvertible F = F.inverse {x = x} x#0
    where
    module F = OrderedField F
    -- Implicits given explicitly, so that fromℕᴿ is not unfolded.
    x : N ⇒ F.Carrier
    x = fromℕᴿ F.commutativeRing ∘ s
    x#0 : x F.# F.0#
    x#0 = F.#-inr {x = x} {y = F.0#}
            (F.<-resp-≈ {x = F.0#} {x′ = F.0#} {y = fromℕᴿ F.commutativeRing ∘ sucᴺ id} {y′ = x}
               refl (refl⟩∘⟨ identityʳ) (fromℕ-suc-pos F id))
