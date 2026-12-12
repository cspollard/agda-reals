{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Square roots and n-th roots on an ordered Heyting field with a
-- pseudo-ordered lattice, as total functions (PLAN.md M15b).  Following
-- the exponential (Data.Real.Abstract.Exp.Structures) the field is a
-- parameter of the record, and the root is a function A → A:
--
--   IsSqrt F L √_
--     √-cong     √ is a congruence
--     √-nonneg   0 ≤ √ x
--     √-square   0 ≤ x → √ x * √ x ≈ x
--     √-clamp    √ x ≈ √ (x ⊔ 0)         (negative arguments go to 0)
--
--   IsRoot F L n r      r is the (n + 1)-th root, same shape with
--                       r x ^ suc n ≈ x on 0 ≤ x (so n ≥ 1 is automatic).
--
-- No proof argument enters either, so a root is an ordinary function and
-- its laws hold for all arguments.  √-clamp is what makes it total: √ x
-- is the root of the positive part x ⊔ 0.  The conversion
-- IsSqrt ⇔ IsRoot 1 uses  x ^ 2 ≈ x * x  for the stdlib power of the
-- underlying semiring (Algebra.Properties.Semiring.Exp).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Root.Structures
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Nat.Base using (ℕ; suc)

open IsOrderedHeytingField F

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

-- stdlib's repeated multiplication: x ^ zero = 1#, x ^ suc n = x * x ^ n
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring CR) public
  using (_^_)

record IsSqrt (√_ : A → A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    √-cong   : ∀ {x y} → x ≈ y → (√ x) ≈ (√ y)
    √-nonneg : ∀ x → 0# ≤ √ x
    √-square : ∀ {x} → 0# ≤ x → ((√ x) * (√ x)) ≈ x
    √-clamp  : ∀ x → (√ x) ≈ (√ (x ⊔ 0#))

-- IsRoot n r: r is the (suc n)-th root.
record IsRoot (n : ℕ) (r : A → A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    root-cong   : ∀ {x y} → x ≈ y → r x ≈ r y
    root-nonneg : ∀ x → 0# ≤ r x
    root-pow    : ∀ {x} → 0# ≤ x → (r x ^ suc n) ≈ x
    root-clamp  : ∀ x → r x ≈ r (x ⊔ 0#)
