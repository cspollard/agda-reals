{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- x ^ʳ (1/2) = √ x  (PLAN.md M15c).
--
-- Stated for any h with  h + h ≈ 1#  (pow-sqrt), which needs no choice of
-- the half; pow-half is the instance for  h = (1 + 1)⁻¹.  The proof is
-- that  x ^ʳ h  is nonnegative with square
--   exp (h * log x) * exp (h * log x) = exp ((h + h) * log x) = x,
-- so it is the square root by uniqueness of nonnegative square roots
-- (Data.Real.Abstract.Root.Properties.unique-sqrt).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Structures using (IsLog)

module Data.Real.Abstract.Exp.Power.Sqrt
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} {log : (x : A) → 0# < x → A} (Lg : IsLog F exp log) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open IsLog Lg
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos)
open import Data.Real.Abstract.Exp.Power Lg
open import Data.Real.Abstract.Root.Structures F L using (IsSqrt; module IsSqrt)
open import Data.Real.Abstract.Root.Properties F L using (unique-sqrt)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

pow-sqrt : ∀ {√_ : A → A} → IsSqrt √_ → ∀ x (p : 0# < x) {h} → (h + h) ≈ 1# →
           (x ^ʳ⟨ p ⟩ h) ≈ (√ x)
pow-sqrt {√_} S x p {h} hh =
  unique-sqrt (<⇒≤ (pow-pos x p h)) (√-nonneg x) (trans ss (sym (√-square (<⇒≤ p))))
  where
  open IsSqrt S using (√-nonneg; √-square)

  ss : ((x ^ʳ⟨ p ⟩ h) * (x ^ʳ⟨ p ⟩ h)) ≈ x
  ss = trans (sym (exp-+ (h * log x p) (h * log x p)))
         (trans (exp-cong (trans (sym (proj₂ distrib (log x p) h h)) (*-cong hh refl)))
                (trans (exp-cong (*-identityˡ (log x p))) (exp-log p)))

pow-half : ∀ {√_ : A → A} → IsSqrt √_ → ∀ x (p : 0# < x) →
           (x ^ʳ⟨ p ⟩ ((1# + 1#) ⁻¹[ 0<⇒#0 (0<+0< 0<1 0<1) ])) ≈ (√ x)
pow-half S x p = pow-sqrt S x p hh
  where
  two#0 : (1# + 1#) # 0#
  two#0 = 0<⇒#0 (0<+0< 0<1 0<1)

  hh : (((1# + 1#) ⁻¹[ two#0 ]) + ((1# + 1#) ⁻¹[ two#0 ])) ≈ 1#
  hh = trans (solve 1 (λ h → h :+ h := (con (+ 1) :+ con (+ 1)) :* h) refl ((1# + 1#) ⁻¹[ two#0 ]))
             (⁻¹-inverse two#0)
