{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Ordered Heyting fields: a commutative ring with an apartness
-- pseudo-order, 0 < 1, translation-invariant and multiplicatively
-- closed on positives, in which exactly the elements apart from 0 are
-- invertible (Troelstra–van Dalen, Constructivism in Mathematics I,
-- §5.2; Bridges–Vîță, Techniques of Constructive Analysis, §2.1).
-- Parameters are in the order of
-- Algebra.Apartness.Structures.IsHeytingField, followed by _<_.
--
-- The record has no redundant fields: stdlib's IsHeytingField is
-- derived (isHeytingField), the apartness axioms following from
-- #⇔<⊎>, and the invertibility of  x - y  for  x # y  from that of
-- elements apart from 0, via  x # y ⇔ x - y # 0.
------------------------------------------------------------------------

open import Relation.Binary.Core using (Rel)

module Data.Real.Abstract.Field.Structures
  {a ℓ} {A : Set a} (_≈_ : Rel A ℓ) where

open import Level using (_⊔_)
open import Algebra.Core using (Op₁; Op₂)
open import Algebra.Definitions _≈_ using (Invertible)
open import Algebra.Structures _≈_ using (IsCommutativeRing)
open import Algebra.Apartness.Structures
  using (IsHeytingField; IsHeytingCommutativeRing)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

open import Data.Real.Abstract.Order.Structures _≈_
  using (IsApartnessPseudoOrder)

record IsOrderedHeytingField
         {ℓ₂ ℓ₃} (_#_ : Rel A ℓ₂) (_+_ _*_ : Op₂ A) (-_ : Op₁ A) (0# 1# : A)
         (_<_ : Rel A ℓ₃) : Set (a ⊔ ℓ ⊔ ℓ₂ ⊔ ℓ₃) where
  field
    isCommutativeRing      : IsCommutativeRing _+_ _*_ -_ 0# 1#
    isApartnessPseudoOrder : IsApartnessPseudoOrder _#_ _<_
    0<1                    : 0# < 1#
    +-mono-<               : ∀ {x y} z → x < y → (x + z) < (y + z)
    *-pos                  : ∀ {x y} → 0# < x → 0# < y → 0# < (x * y)
    #⇒invertible           : ∀ {x} → x # 0# → Σ[ y ∈ A ] (x * y) ≈ 1#
    invertible⇒#           : ∀ {x y} → (x * y) ≈ 1# → x # 0#

  open IsCommutativeRing isCommutativeRing public
  open IsApartnessPseudoOrder isApartnessPseudoOrder public
    renaming (trans to <-trans)
    hiding (isEquivalence)

  private
    open Reasoning setoid

    to : ∀ {x y} → x # y → x < y ⊎ y < x
    to {x} {y} = Equivalence.to (#⇔<⊎> {x} {y})

    from : ∀ {x y} → x < y ⊎ y < x → x # y
    from {x} {y} = Equivalence.from (#⇔<⊎> {x} {y})

    x-y+y≈x : ∀ x y → ((x - y) + y) ≈ x
    x-y+y≈x x y = begin
      (x - y) + y     ≈⟨ +-assoc x (- y) y ⟩
      x + ((- y) + y)   ≈⟨ +-cong refl (-‿inverseˡ y) ⟩
      x + 0#          ≈⟨ +-identityʳ x ⟩
      x               ∎

  x<y⇔x-y<0 : ∀ {x y} → x < y ⇔ (x - y) < 0#
  x<y⇔x-y<0 {x} {y} = mk⇔
    (λ x<y → <-respʳ-≈ (-‿inverseʳ y) (+-mono-< (- y) x<y))
    (λ h → <-respʳ-≈ (+-identityˡ y)
             (<-respˡ-≈ (x-y+y≈x x y) (+-mono-< y h)))

  y<x⇔0<x-y : ∀ {x y} → y < x ⇔ 0# < (x - y)
  y<x⇔0<x-y {x} {y} = mk⇔
    (λ y<x → <-respˡ-≈ (-‿inverseʳ y) (+-mono-< (- y) y<x))
    (λ h → <-respˡ-≈ (+-identityˡ y)
             (<-respʳ-≈ (x-y+y≈x x y) (+-mono-< y h)))

  #⇔-#0 : ∀ {x y} → x # y ⇔ (x - y) # 0#
  #⇔-#0 {x} {y} = mk⇔
    (λ p → from (map (Equivalence.to x<y⇔x-y<0) (Equivalence.to y<x⇔0<x-y) (to p)))
    (λ q → from (map (Equivalence.from x<y⇔x-y<0) (Equivalence.from y<x⇔0<x-y) (to q)))

  isHeytingField : IsHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1#
  isHeytingField = record
    { isHeytingCommutativeRing = record
      { isCommutativeRing = isCommutativeRing
      ; isApartnessRelation = isApartnessRelation
      ; #⇒invertible = λ {x} {y} p →
          let z , e = #⇒invertible (Equivalence.to #⇔-#0 p)
          in z , trans (*-comm z (x - y)) e , e
      ; invertible⇒# = λ { (z , _ , e) → Equivalence.from #⇔-#0 (invertible⇒# e) }
      }
    ; tight = #-tight
    }
