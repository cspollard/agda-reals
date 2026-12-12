{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: a pseudo-ordered lattice (Data.Real.Abstract.Lattice) on the
-- order of an external ordered Heyting field gives binary maxima in the
-- ordered field object of Setoids (Categories.Object.OrderedField.Lattice.Max).
--
-- max is the join, as a setoid map A × A ⇒ A (an opaque copy, so that a
-- pointwise step stops at it, as for the ring operations), and its
-- universal property
--
--   max x y < z  ⇔  x < z ∧ y < z
--
-- is pointwise the lattice axioms (x ≤ x ⊔ y, ⊔-lub-<); the second
-- clause of IsMax follows from the first (mkIsMax).
------------------------------------------------------------------------

open import Level using (Level)
open import Algebra.Core using (Op₂)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

module Reals.Instance.Setoids.External.Lattice
  {ℓ : Level} (E : OrderedHeytingField ℓ ℓ ℓ ℓ) where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_; _⇔_; mk⇔; module Equivalence)

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

open import Reals.Instance.Setoids.External E
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ) using (cartesian)
import Categories.Object.OrderedField.Lattice (Setoids-Regular ℓ) (Setoids-Extensive ℓ) orderedField as Lat
open import Data.Real.Abstract.Lattice.Structures (OrderedHeytingField._≈_ E) using (IsPseudoOrderedLattice)

open Category 𝒮 using (Obj; _⇒_; _∘_)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)

private
  module A = OrderedHeytingField E

module Max (_⊔_ _⊓_ : Op₂ A.Carrier) (L : IsPseudoOrderedLattice A._<_ _⊔_ _⊓_) where

  open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub-<)
  open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; ⊔-cong; ≤-<-trans)

  private
    variable
      Γ : Obj

  opaque
    max′ : A.Carrier → A.Carrier → A.Carrier
    max′ = _⊔_

    max′-≈ : ∀ a b → max′ a b A.≈ (a ⊔ b)
    max′-≈ _ _ = A.refl

    max′-cong : ∀ {a a′ b b′} → a A.≈ a′ → b A.≈ b′ → max′ a b A.≈ max′ a′ b′
    max′-cong = ⊔-cong

  maxₛ : ℝₛ ×ᶜ ℝₛ ⇒ ℝₛ
  maxₛ = record { to = λ p → max′ (proj₁ p) (proj₂ p) ; cong = λ (p , q) → max′-cong p q }

  max-pt : ∀ (x y : Γ ⇒ ℝₛ) γ → (maxₛ ∘ ⟨ x , y ⟩) ⟨$⟩ γ A.≈ ((x ⟨$⟩ γ) ⊔ (y ⟨$⟩ γ))
  max-pt x y γ = max′-≈ (x ⟨$⟩ γ) (y ⟨$⟩ γ)

  max-< : ∀ {x y z : Γ ⇒ ℝₛ} → maxₛ ∘ ⟨ x , y ⟩ < z ⇔ (x < z × y < z)
  max-< {Γ} {x} {y} {z} = mk⇔
    (λ p → from (<⇔ {Γ} {x} {z}) (λ γ → ≤-<-trans {x ⟨$⟩ γ} {(x ⟨$⟩ γ) ⊔ (y ⟨$⟩ γ)} {z ⟨$⟩ γ} (x≤x⊔y (x ⟨$⟩ γ) (y ⟨$⟩ γ))
              (A.<-respˡ-≈ (max-pt x y γ) (to (<⇔ {Γ} {maxₛ ∘ ⟨ x , y ⟩} {z}) p γ)))
         , from (<⇔ {Γ} {y} {z}) (λ γ → ≤-<-trans {y ⟨$⟩ γ} {(x ⟨$⟩ γ) ⊔ (y ⟨$⟩ γ)} {z ⟨$⟩ γ} (y≤x⊔y (x ⟨$⟩ γ) (y ⟨$⟩ γ))
              (A.<-respˡ-≈ (max-pt x y γ) (to (<⇔ {Γ} {maxₛ ∘ ⟨ x , y ⟩} {z}) p γ))))
    (λ (p , q) → from (<⇔ {Γ} {maxₛ ∘ ⟨ x , y ⟩} {z}) (λ γ →
       A.<-respˡ-≈ (A.sym (max-pt x y γ))
         (⊔-lub-< (to (<⇔ {Γ} {x} {z}) p γ) (to (<⇔ {Γ} {y} {z}) q γ))))

  max : Lat.Max
  max = record { maxᶜ = maxₛ ; isMax = Lat.mkIsMax (λ {Γ} {x} {y} {z} → max-< {Γ} {x} {y} {z}) }
