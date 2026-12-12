{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Exponential and logarithm on an ordered Heyting field, stated by
-- their properties only: a homomorphism from (A, +, 0#) to (A, *, 1#)
-- that preserves and reflects <, and, optionally, a two-sided inverse of it
-- on the positives.  No completeness or Archimedean property is
-- assumed, and no series.
--
-- The field is a module parameter F (as in Data.Real.Abstract.
-- Field.Lattice) rather than being unfolded into its relations and
-- operations: the exponential adds one operation and axioms about the
-- field's own _+_, _*_, _<_, so no combined record is needed.  The
-- operations exp and log are parameters of the records, as in
-- Algebra.Structures; log takes the positivity of its argument as an
-- explicit proof.
--
-- exp-reflects-< (strong extensionality of exp) is an axiom: it does
-- not follow constructively from the others, which give only
-- exp x < exp y → ¬ y < x. It holds in any model with continuous exp,
-- and is needed for exp-mono-≤ and log-mono-<.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Abstract.Exp.Structures
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} where

open import Level using (_⊔_)

record IsExp (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
             (exp : Op₁ A) : Set (a ⊔ ℓ ⊔ ℓ₃) where
  field
    exp-cong   : ∀ {x y} → x ≈ y → exp x ≈ exp y
    exp-0      : exp 0# ≈ 1#
    exp-+      : ∀ x y → exp (x + y) ≈ (exp x * exp y)
    exp-mono-<     : ∀ {x y} → x < y → exp x < exp y
    exp-reflects-< : ∀ {x y} → exp x < exp y → x < y

record IsLog (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
             (exp : Op₁ A) (log : (x : A) → 0# < x → A)
             : Set (a ⊔ ℓ ⊔ ℓ₃) where
  field
    isExp    : IsExp F exp
    log-cong : ∀ {x y} → x ≈ y → (p : 0# < x) (q : 0# < y) → log x p ≈ log y q
    exp-log  : ∀ {x} (p : 0# < x) → exp (log x p) ≈ x
    log-exp  : ∀ x (p : 0# < exp x) → log (exp x) p ≈ x

  open IsExp isExp public
