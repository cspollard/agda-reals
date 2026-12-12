{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The natural exponential: an IsExp together with the lower bound
--
--   1 + x ≤ exp x      for every x,
--
-- which pins the base of the exponential to e: IsExp alone is also
-- satisfied by a^x for any base a > 1.  This is a refinement of IsExp,
-- not a change to it, and a smart constructor derives the other IsExp
-- fields from exp-cong, exp-+ and 1+≤exp:
--
--   exp-0           1 ≤ exp 0 and exp 0 = exp 0 * exp 0, so exp 0 = 1;
--   0 < exp x       1 + x ≤ exp x on -1 < x, and exp x * exp (- x) = 1
--                   with 1 - x ≤ exp (- x) on x < 1 (cotransitivity);
--   exp-mono-<      0 < d gives exp d ≥ 1 + d > 1, and exp y = exp d * exp x;
--   exp-reflects-<  exp d > 1 gives exp (- d) < 1, and 1 - d ≤ exp (- d).
--
-- The upper bound on  exp x  follows from  1 - x ≤ exp (- x):
--
--   exp x * (1 - x) ≤ 1                                (all x)
--   exp x ≤ div 1 (1 - x) q                            (x < 1)
--
-- so 1 + h ≤ exp h ≤ 1 / (1 - h) for h < 1, the squeeze that gives the
-- derivative of exp at 0.  The first form needs no hypothesis and no
-- division; the second is its quotient (the plan's exp ≤ 1/(1 - x)).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Structures using (IsExp)

module Data.Real.Abstract.Exp.Natural
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} where

open import Level using (_⊔_)

record IsNaturalExp (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
                    (exp : Op₁ A) : Set (a ⊔ ℓ ⊔ ℓ₃) where
  open IsOrderedHeytingField F using (_≤_)
  field
    isExp  : IsExp F exp
    1+≤exp : ∀ x → (1# + x) ≤ exp x

  open IsExp isExp public

open import Relation.Nullary.Negation using (¬_)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

private
  module Derive
    {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
    {exp : Op₁ A}
    (exp-cong : ∀ {x y} → x ≈ y → exp x ≈ exp y)
    (exp-+ : ∀ x y → exp (x + y) ≈ (exp x * exp y))
    (1+≤exp : ∀ x → ¬ (exp x < (1# + x))) where  -- that is, 1# + x ≤ exp x

    open IsOrderedHeytingField F
    open import Data.Real.Abstract.Field.Properties F
    open Reasoning setoid

    exp-0 : exp 0# ≈ 1#
    exp-0 = begin
      e              ≈⟨ sym (*-identityʳ e) ⟩
      e * 1#         ≈⟨ *-cong refl (sym (⁻¹-inverse e#0)) ⟩
      e * (e * q)    ≈⟨ sym (*-assoc e e q) ⟩
      (e * e) * q    ≈⟨ *-cong (sym e≈ee) refl ⟩
      e * q          ≈⟨ ⁻¹-inverse e#0 ⟩
      1#             ∎
      where
      e : A
      e = exp 0#

      1≤e : 1# ≤ e
      1≤e = ≤-respˡ-≈ (+-identityʳ 1#) (1+≤exp 0#)

      e#0 : e # 0#
      e#0 = 0<⇒#0 (<-≤-trans 0<1 1≤e)

      q : A
      q = e ⁻¹[ e#0 ]

      e≈ee : e ≈ (e * e)
      e≈ee = trans (exp-cong (sym (+-identityˡ 0#))) (exp-+ 0# 0#)

    exp-neg-inverse : ∀ x → (exp x * exp (- x)) ≈ 1#
    exp-neg-inverse x = begin
      exp x * exp (- x)    ≈⟨ sym (exp-+ x (- x)) ⟩
      exp (x + (- x))      ≈⟨ exp-cong (-‿inverseʳ x) ⟩
      exp 0#               ≈⟨ exp-0 ⟩
      1#                   ∎

    -1<1 : (- 1#) < 1#
    -1<1 = <-trans (0<⇒-<0 0<1) 0<1

    -- 0 < 1 + x ≤ exp x for -1 < x
    pos-gt : ∀ {x} → (- 1#) < x → 0# < exp x
    pos-gt {x} p = <-≤-trans 0<1+x (1+≤exp x)
      where
      0<1+x : 0# < (1# + x)
      0<1+x = <-respʳ-≈ (+-comm x 1#) (<-respˡ-≈ (-‿inverseˡ 1#) (+-mono-< 1# p))

    exp-pos : ∀ x → 0# < exp x
    exp-pos x = [ pos₁ , pos₂ ]′ (cotrans -1<1 x)
      where
      pos₁ : (- 1#) < x → 0# < exp x
      pos₁ = pos-gt

      -- x < 1 gives 0 < exp (- x), and exp x * exp (- x) = 1
      pos₂ : x < 1# → 0# < exp x
      pos₂ p = 0<*⇒0<ˡ (<-respʳ-≈ (sym (exp-neg-inverse x)) 0<1)
                       (<⇒≤ (pos-gt (-‿anti-< p)))

    -- 1 + d ≤ exp d, and 0 < d, give 1 < exp d
    1<exp : ∀ {d} → 0# < d → 1# < exp d
    1<exp {d} p = <-≤-trans (<-respˡ-≈ (+-identityʳ 1#) (+-mono-<ˡ 1# p)) (1+≤exp d)

    exp-diff : ∀ x y → (exp (y - x) * exp x) ≈ exp y
    exp-diff x y = trans (sym (exp-+ (y - x) x)) (exp-cong (x-y+y≈x y x))

    exp-mono-< : ∀ {x y} → x < y → exp x < exp y
    exp-mono-< {x} {y} x<y =
      <-respʳ-≈ (exp-diff x y)
        (<-respˡ-≈ (*-identityˡ (exp x))
          (*-mono-<-pos (exp-pos x) (1<exp (Equivalence.to x<y⇔0<y-x x<y))))

    exp-reflects-< : ∀ {x y} → exp x < exp y → x < y
    exp-reflects-< {x} {y} h = Equivalence.from x<y⇔0<y-x 0<d
      where
      d : A
      d = y - x

      -- exp x < exp y = exp d * exp x gives 1 < exp d
      1<ed : 1# < exp d
      1<ed = *-reflects-<-pos (exp-pos x)
               (<-respˡ-≈ (sym (*-identityˡ (exp x))) (<-respʳ-≈ (sym (exp-diff x y)) h))

      -- exp (- d) * 1 < exp (- d) * exp d = 1
      e<1 : exp (- d) < 1#
      e<1 = <-respʳ-≈ (exp-neg-inverse d)
              (<-respˡ-≈ (*-identityˡ (exp (- d)))
                (*-mono-<-pos {1#} {exp d} {exp (- d)} (exp-pos (- d)) 1<ed))

      -- 1 - d ≤ exp (- d) < 1 gives - d < 0
      -d<0 : (- d) < 0#
      -d<0 = +-reflects-< 1# (<-respˡ-≈ (+-comm 1# (- d))
               (<-respʳ-≈ (sym (+-identityˡ 1#)) (≤-<-trans (1+≤exp (- d)) e<1)))

      0<d : 0# < d
      0<d = <-respʳ-≈ (-‿involutive d) (<0⇒0<- -d<0)

module _ {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
         {exp : Op₁ A} where

  open IsOrderedHeytingField F using (_≤_)

  mkIsNaturalExp : (∀ {x y} → x ≈ y → exp x ≈ exp y) →
                   (∀ x y → exp (x + y) ≈ (exp x * exp y)) →
                   (∀ x → (1# + x) ≤ exp x) →
                   IsNaturalExp F exp
  mkIsNaturalExp exp-cong exp-+ 1+≤exp = record
    { isExp  = record
      { exp-cong       = exp-cong
      ; exp-0          = D.exp-0
      ; exp-+          = exp-+
      ; exp-mono-<     = D.exp-mono-<
      ; exp-reflects-< = D.exp-reflects-<
      }
    ; 1+≤exp = 1+≤exp
    }
    where
    module D = Derive {F = F} {exp = exp} exp-cong exp-+ 1+≤exp

module Properties
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

  open IsOrderedHeytingField F
  open import Data.Real.Abstract.Field.Properties F
  open IsNaturalExp N
  open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-neg-inverse)

  -- 1 - x ≤ exp (- x)
  1-x≤exp-x : ∀ x → (1# - x) ≤ exp (- x)
  1-x≤exp-x x = 1+≤exp (- x)

  -- exp x * (1 - x) ≤ 1, for every x
  exp*[1-x]≤1 : ∀ x → (exp x * (1# - x)) ≤ 1#
  exp*[1-x]≤1 x =
    ≤-respˡ-≈ (*-comm ((1# - x)) (exp x))
      (≤-respʳ-≈ (trans (*-comm (exp (- x)) (exp x)) (exp-neg-inverse x))
        (*-mono-≤-nonneg (<⇒≤ (exp-pos x)) (1-x≤exp-x x)))

  -- exp x ≤ 1 / (1 - x), for x < 1
  exp≤1/[1-x] : ∀ x (p : x < 1#) (q : (1# - x) # 0#) →
                exp x ≤ div 1# (1# - x) q
  exp≤1/[1-x] x p q =
    ≤-respˡ-≈ (*-⁻¹-cancelʳ q (exp x))
      (*-mono-≤-nonneg (<⇒≤ 0<w) (exp*[1-x]≤1 x))
    where
    0<c : 0# < (1# - x)
    0<c = Equivalence.to y<x⇔0<x-y p

    w : A
    w = (1# - x) ⁻¹[ q ]

    0<w : 0# < w
    0<w = 0<*⇒0<ʳ (<-respʳ-≈ (sym (⁻¹-inverse q)) 0<1) (<⇒≤ 0<c)
