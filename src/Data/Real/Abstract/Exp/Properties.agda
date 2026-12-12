{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Properties of the exponential and logarithm of an ordered Heyting
-- field: positivity, invertibility, exp (- x) = (exp x)⁻¹, exp of a
-- difference as a quotient, reflection of ≤, injectivity, monotonicity
-- of ≤ (from the axiom exp-reflects-<), and, for a logarithm, log of a
-- product and monotonicity.  Also the single-term shift invariance of
-- softmax, with arbitrary apartness proofs.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Structures using (IsExp; IsLog)

module Data.Real.Abstract.Exp.Properties
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {exp : Op₁ A} (E : IsExp F exp) where

open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open IsExp E

private
  open Reasoning setoid

  two : A
  two = 1# + 1#

  0<two : 0# < two
  0<two = 0<+0< 0<1 0<1

  two#0 : two # 0#
  two#0 = 0<⇒#0 0<two

  half : A → A
  half x = x * (two ⁻¹[ two#0 ])

  h+h≈1 : ((two ⁻¹[ two#0 ]) + (two ⁻¹[ two#0 ])) ≈ 1#
  h+h≈1 = trans (sym (trans (proj₂ distrib (two ⁻¹[ two#0 ]) 1# 1#)
                            (+-cong (*-identityˡ _) (*-identityˡ _))))
                (⁻¹-inverse two#0)

  half+half : ∀ x → (half x + half x) ≈ x
  half+half x = begin
    (x * h) + (x * h)  ≈⟨ sym (proj₁ distrib x h h) ⟩
    x * (h + h)      ≈⟨ *-cong refl h+h≈1 ⟩
    x * 1#           ≈⟨ *-identityʳ x ⟩
    x                ∎
    where
    h : A
    h = two ⁻¹[ two#0 ]

  *-swap : ∀ a b c d → ((a * b) * (c * d)) ≈ ((a * c) * (b * d))
  *-swap a b c d = begin
    (a * b) * (c * d)    ≈⟨ *-assoc a b (c * d) ⟩
    a * (b * (c * d))    ≈⟨ *-cong refl (sym (*-assoc b c d)) ⟩
    a * ((b * c) * d)    ≈⟨ *-cong refl (*-cong (*-comm b c) refl) ⟩
    a * ((c * b) * d)    ≈⟨ *-cong refl (*-assoc c b d) ⟩
    a * (c * (b * d))    ≈⟨ sym (*-assoc a c (b * d)) ⟩
    (a * c) * (b * d)    ∎

exp-neg-inverse : ∀ x → (exp x * exp (- x)) ≈ 1#
exp-neg-inverse x = begin
  exp x * exp (- x)    ≈⟨ sym (exp-+ x (- x)) ⟩
  exp (x + (- x))      ≈⟨ exp-cong (-‿inverseʳ x) ⟩
  exp 0#               ≈⟨ exp-0 ⟩
  1#                   ∎

exp-#0 : ∀ x → exp x # 0#
exp-#0 x = invertible⇒# (exp-neg-inverse x)

exp-pos : ∀ x → 0# < exp x
exp-pos x = 0≤∧#0⇒0< 0≤e (exp-#0 x)
  where
  e : A
  e = exp (half x)

  eq : exp x ≈ (e * e)
  eq = trans (exp-cong (sym (half+half x))) (exp-+ (half x) (half x))

  0≤e : 0# ≤ exp x
  0≤e = ≤-respʳ-≈ (sym eq) (square-nonneg e)

exp-neg : ∀ {x} (p : exp x # 0#) → exp (- x) ≈ (exp x ⁻¹[ p ])
exp-neg {x} p = inverse-unique {exp x} (exp-neg-inverse x) (⁻¹-inverse p)

exp-minus : ∀ x c → exp (x - c) ≈ (exp x * exp (- c))
exp-minus x c = exp-+ x (- c)

exp-‿ : ∀ x c (p : exp c # 0#) → exp (x - c) ≈ div (exp x) (exp c) p
exp-‿ x c p = trans (exp-minus x c) (*-cong refl (exp-neg p))

exp-reflects-≤ : ∀ {x y} → exp x ≤ exp y → x ≤ y
exp-reflects-≤ h y<x = h (exp-mono-< y<x)

exp-injective : ∀ {x y} → exp x ≈ exp y → x ≈ y
exp-injective {x} {y} h = ≤-antisym
  (λ y<x → irrefl (sym h) (exp-mono-< y<x))
  (λ x<y → irrefl h (exp-mono-< x<y))

exp-shift-div : ∀ {x y c} (p : exp y # 0#) (q : exp (y - c) # 0#) →
                div (exp (x - c)) (exp (y - c)) q ≈ div (exp x) (exp y) p
exp-shift-div {x} {y} {c} p q = begin
  exp (x - c) * (exp (y - c) ⁻¹[ q ])    ≈⟨ *-cong (exp-minus x c) (inverse-unique {exp (y - c)} (⁻¹-inverse q) inv) ⟩
  (exp x * e) * ((exp y ⁻¹[ p ]) * f)    ≈⟨ *-swap (exp x) e (exp y ⁻¹[ p ]) f ⟩
  (exp x * (exp y ⁻¹[ p ])) * (e * f)    ≈⟨ *-cong refl ef ⟩
  (exp x * (exp y ⁻¹[ p ])) * 1#         ≈⟨ *-identityʳ _ ⟩
  exp x * (exp y ⁻¹[ p ])                ∎
  where
  e f : A
  e = exp (- c)
  f = exp c

  ef : (e * f) ≈ 1#
  ef = trans (*-comm e f) (exp-neg-inverse c)

  inv : (exp (y - c) * ((exp y ⁻¹[ p ]) * f)) ≈ 1#
  inv = begin
    exp (y - c) * ((exp y ⁻¹[ p ]) * f)    ≈⟨ *-cong (exp-minus y c) refl ⟩
    (exp y * e) * ((exp y ⁻¹[ p ]) * f)    ≈⟨ *-swap (exp y) e (exp y ⁻¹[ p ]) f ⟩
    (exp y * (exp y ⁻¹[ p ])) * (e * f)    ≈⟨ *-cong (⁻¹-inverse p) ef ⟩
    1# * 1#                                ≈⟨ *-identityˡ 1# ⟩
    1#                                     ∎

exp-mono-≤ : ∀ {x y} → x ≤ y → exp x ≤ exp y
exp-mono-≤ x≤y h = x≤y (exp-reflects-< h)

exp-<⇔ : ∀ {x y} → x < y ⇔ exp x < exp y
exp-<⇔ = mk⇔ exp-mono-< exp-reflects-<

------------------------------------------------------------------------
-- Logarithm

module Log {log : (x : A) → 0# < x → A} (L : IsLog F exp log) where

  open IsLog L using (log-cong; exp-log; log-exp)

  log-injective : ∀ {x y} (p : 0# < x) (q : 0# < y) → log x p ≈ log y q → x ≈ y
  log-injective {x} {y} p q h = begin
    x                ≈⟨ sym (exp-log p) ⟩
    exp (log x p)    ≈⟨ exp-cong h ⟩
    exp (log y q)    ≈⟨ exp-log q ⟩
    y                ∎

  log-1 : ∀ (p : 0# < 1#) → log 1# p ≈ 0#
  log-1 p = exp-injective (trans (exp-log p) (sym exp-0))

  log-* : ∀ {x y} (p : 0# < x) (q : 0# < y) (r : 0# < (x * y)) →
          log (x * y) r ≈ (log x p + log y q)
  log-* {x} {y} p q r = exp-injective (begin
    exp (log (x * y) r)            ≈⟨ exp-log r ⟩
    x * y                          ≈⟨ *-cong (sym (exp-log p)) (sym (exp-log q)) ⟩
    exp (log x p) * exp (log y q)  ≈⟨ sym (exp-+ (log x p) (log y q)) ⟩
    exp (log x p + log y q)        ∎)

  log-mono-< : ∀ {x y} (p : 0# < x) (q : 0# < y) → x < y → log x p < log y q
  log-mono-< {x} {y} p q x<y =
    exp-reflects-< (<-respʳ-≈ (sym (exp-log q)) (<-respˡ-≈ (sym (exp-log p)) x<y))

  log-reflects-< : ∀ {x y} (p : 0# < x) (q : 0# < y) → log x p < log y q → x < y
  log-reflects-< {x} {y} p q h = <-respʳ-≈ (exp-log q) (<-respˡ-≈ (exp-log p) (exp-mono-< h))
