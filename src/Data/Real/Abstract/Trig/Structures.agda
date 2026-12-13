{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sine and cosine on an ordered Heyting field with a pseudo-ordered
-- lattice, stated by their properties only (PLAN.md M17b): no
-- completeness, no series.
--
--   IsTrig F L sin cos
--     sin-cong, cos-cong     congruence
--     sin-+                  sin (x + y) ≈ sin x * cos y + cos x * sin y
--     cos-+                  cos (x + y) ≈ cos x * cos y - sin x * sin y
--     sin²+cos²              sin x * sin x + cos x * cos x ≈ 1#
--     sin-small, cos-small   for ∣ h ∣ ≤ 1#:
--                              ∣ sin h - h ∣ ≤ h * h   and   ∣ cos h - 1# ∣ ≤ h * h
--
-- The small-angle bounds are the analogue of  1 + x ≤ exp x : the
-- addition formulas alone are satisfied by sin (c x), cos (c x) for every
-- c, and the bounds pin c down to 1.  They are the weakest form that still
-- gives the derivatives (stage c): with h = y - x,
--     sin y - sin x - h cos x = sin x (cos h - 1) + cos x (sin h - h),
--     cos y - cos x + h sin x = cos x (cos h - 1) - sin x (sin h - h),
-- and both are bounded by (∣ sin x ∣ + ∣ cos x ∣) h², which is o(h).
-- (Any constant instead of 1 in  h * h  would do; 1 matches the series.)
-- sin 0 ≈ 0 and cos 0 ≈ 1 are the bounds at h = 0, so they are not fields.
--
-- Smart constructor mkIsTrig: parity (sin (- x) ≈ - sin x, cos (- x) ≈ cos x)
-- may be given in place of the Pythagorean identity, which then follows
-- from cos (x + - x) = cos 0 = 1, as exp-0 follows from 1 + x ≤ exp x.
-- (The identity does not follow from the addition formulas and the bounds
-- alone without an Archimedean argument, so one of the two is a field.)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Trig.Structures
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A} where

open import Level using () renaming (_⊔_ to _⊔ˡ_)

module _ (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
         (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

  open IsOrderedHeytingField F using (_≤_; _-_)
  open import Data.Real.Abstract.Field.Abs F L using (∣_∣)

  record IsTrig (sin cos : Op₁ A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
    field
      sin-cong  : ∀ {x y} → x ≈ y → sin x ≈ sin y
      cos-cong  : ∀ {x y} → x ≈ y → cos x ≈ cos y
      sin-+     : ∀ x y → sin (x + y) ≈ ((sin x * cos y) + (cos x * sin y))
      cos-+     : ∀ x y → cos (x + y) ≈ ((cos x * cos y) - (sin x * sin y))
      sin²+cos² : ∀ x → ((sin x * sin x) + (cos x * cos x)) ≈ 1#
      sin-small : ∀ h → ∣ h ∣ ≤ 1# → ∣ sin h - h ∣ ≤ (h * h)
      cos-small : ∀ h → ∣ h ∣ ≤ 1# → ∣ cos h - 1# ∣ ≤ (h * h)

  private
    module Derive
      {sin cos : Op₁ A}
      (cos-cong : ∀ {x y} → x ≈ y → cos x ≈ cos y)
      (cos-+ : ∀ x y → cos (x + y) ≈ ((cos x * cos y) - (sin x * sin y)))
      (sin-neg : ∀ x → sin (- x) ≈ (- sin x))
      (cos-neg : ∀ x → cos (- x) ≈ cos x)
      (cos-small : ∀ h → ∣ h ∣ ≤ 1# → ∣ cos h - 1# ∣ ≤ (h * h)) where

      open IsOrderedHeytingField F hiding (_≤_; _-_)
      open import Data.Real.Abstract.Field.Properties F
      open import Data.Real.Abstract.Field.Abs F L using (∣∣≤⇔; ∣∣≤-intro; ∣∣≤-lower; -0≈0)
      open import Algebra.Bundles using (CommutativeRing)
      open import Function.Bundles using (module Equivalence)
      open import Data.Product.Base using (proj₁; proj₂)
      import Relation.Binary.Reasoning.Setoid as Reasoning
      open Reasoning setoid

      private
        CR : CommutativeRing a ℓ
        CR = record { isCommutativeRing = isCommutativeRing }

      open import Data.Real.Abstract.Solver.Ring CR

      ∣0∣≤1 : ∣ 0# ∣ ≤ 1#
      ∣0∣≤1 = ∣∣≤-intro (<⇒≤ 0<1) (≤-respˡ-≈ (sym -0≈0) (<⇒≤ 0<1))

      ∣∣≤0⇒≈0 : ∀ {t} → ∣ t ∣ ≤ 0# → t ≈ 0#
      ∣∣≤0⇒≈0 {t} h = ≤-antisym (∣∣≤-lower h) (≤-respˡ-≈ -0≈0 (proj₁ (Equivalence.to ∣∣≤⇔ h)))

      cos-0 : cos 0# ≈ 1#
      cos-0 = trans (sym (x-y+y≈x (cos 0#) 1#))
                (trans (+-cong (∣∣≤0⇒≈0 (≤-respʳ-≈ (zeroˡ 0#) (cos-small 0# ∣0∣≤1))) refl) (+-identityˡ 1#))

      pyth : ∀ x → ((sin x * sin x) + (cos x * cos x)) ≈ 1#
      pyth x = begin
        (sin x * sin x) + (cos x * cos x)
          ≈⟨ solve 2 (λ s c → s :* s :+ c :* c := c :* c :- s :* (:- s)) refl (sin x) (cos x) ⟩
        (cos x * cos x) - (sin x * (- sin x))
          ≈⟨ +-cong (*-cong refl (sym (cos-neg x))) (-‿cong (*-cong refl (sym (sin-neg x)))) ⟩
        (cos x * cos (- x)) - (sin x * sin (- x))
          ≈˘⟨ cos-+ x (- x) ⟩
        cos (x + (- x))
          ≈⟨ cos-cong (-‿inverseʳ x) ⟩
        cos 0#
          ≈⟨ cos-0 ⟩
        1#
          ∎

  mkIsTrig : ∀ {sin cos : Op₁ A} →
    (∀ {x y} → x ≈ y → sin x ≈ sin y) →
    (∀ {x y} → x ≈ y → cos x ≈ cos y) →
    (∀ x y → sin (x + y) ≈ ((sin x * cos y) + (cos x * sin y))) →
    (∀ x y → cos (x + y) ≈ ((cos x * cos y) - (sin x * sin y))) →
    (∀ x → sin (- x) ≈ (- sin x)) →
    (∀ x → cos (- x) ≈ cos x) →
    (∀ h → ∣ h ∣ ≤ 1# → ∣ sin h - h ∣ ≤ (h * h)) →
    (∀ h → ∣ h ∣ ≤ 1# → ∣ cos h - 1# ∣ ≤ (h * h)) →
    IsTrig sin cos
  mkIsTrig sin-cong cos-cong sin-+ cos-+ sin-neg cos-neg sin-small cos-small = record
    { sin-cong  = sin-cong
    ; cos-cong  = cos-cong
    ; sin-+     = sin-+
    ; cos-+     = cos-+
    ; sin²+cos² = Derive.pyth cos-cong cos-+ sin-neg cos-neg cos-small
    ; sin-small = sin-small
    ; cos-small = cos-small
    }
