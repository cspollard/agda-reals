{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Consequences of IsTrig (PLAN.md M17b), with no completeness or
-- Archimedean property: sin 0 ≈ 0, cos 0 ≈ 1, parity, subtraction and
-- double-angle formulas, ∣ sin x ∣ ≤ 1 and ∣ cos x ∣ ≤ 1.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Properties
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Field.Abs F L
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
module EQ = SetoidReasoning setoid

private
  ∣0∣≤1 : ∣ 0# ∣ ≤ 1#
  ∣0∣≤1 = ∣∣≤-intro (<⇒≤ 0<1) (≤-respˡ-≈ (sym -0≈0) (<⇒≤ 0<1))

  ∣∣≤0⇒≈0 : ∀ {t} → ∣ t ∣ ≤ 0# → t ≈ 0#
  ∣∣≤0⇒≈0 {t} h = ≤-antisym (∣∣≤-lower h) (≤-respˡ-≈ -0≈0 (proj₁ (Equivalence.to ∣∣≤⇔ h)))

sin-0 : sin 0# ≈ 0#
sin-0 = trans (sym (x-y+y≈x (sin 0#) 0#))
          (trans (+-cong (∣∣≤0⇒≈0 (≤-respʳ-≈ (zeroˡ 0#) (sin-small 0# ∣0∣≤1))) refl) (+-identityˡ 0#))

cos-0 : cos 0# ≈ 1#
cos-0 = trans (sym (x-y+y≈x (cos 0#) 1#))
          (trans (+-cong (∣∣≤0⇒≈0 (≤-respʳ-≈ (zeroˡ 0#) (cos-small 0# ∣0∣≤1))) refl) (+-identityˡ 1#))

-- sin x u + cos x v = sin 0 = 0 and cos x u - sin x v = cos 0 = 1, for u = cos (- x), v = sin (- x);
-- then (sin x² + cos x²) u = cos x and (sin x² + cos x²) v = - sin x
private
  E1 : ∀ x → ((sin x * cos (- x)) + (cos x * sin (- x))) ≈ 0#
  E1 x = trans (sym (sin-+ x (- x))) (trans (sin-cong (-‿inverseʳ x)) sin-0)

  E2 : ∀ x → ((cos x * cos (- x)) - (sin x * sin (- x))) ≈ 1#
  E2 x = trans (sym (cos-+ x (- x))) (trans (cos-cong (-‿inverseʳ x)) cos-0)

cos-neg : ∀ x → cos (- x) ≈ cos x
cos-neg x = EQ.begin
  cos (- x)
    EQ.≈˘⟨ *-identityˡ (cos (- x)) ⟩
  1# * cos (- x)
    EQ.≈˘⟨ *-cong (sin²+cos² x) refl ⟩
  ((sin x * sin x) + (cos x * cos x)) * cos (- x)
    EQ.≈⟨ solve 4 (λ s c u v → (s :* s :+ c :* c) :* u := s :* (s :* u :+ c :* v) :+ c :* (c :* u :- s :* v)) refl
            (sin x) (cos x) (cos (- x)) (sin (- x)) ⟩
  (sin x * ((sin x * cos (- x)) + (cos x * sin (- x)))) + (cos x * ((cos x * cos (- x)) - (sin x * sin (- x))))
    EQ.≈⟨ +-cong (*-cong refl (E1 x)) (*-cong refl (E2 x)) ⟩
  (sin x * 0#) + (cos x * 1#)
    EQ.≈⟨ +-cong (zeroʳ (sin x)) (*-identityʳ (cos x)) ⟩
  0# + cos x
    EQ.≈⟨ +-identityˡ (cos x) ⟩
  cos x
    EQ.∎

sin-neg : ∀ x → sin (- x) ≈ (- sin x)
sin-neg x = EQ.begin
  sin (- x)
    EQ.≈˘⟨ *-identityˡ (sin (- x)) ⟩
  1# * sin (- x)
    EQ.≈˘⟨ *-cong (sin²+cos² x) refl ⟩
  ((sin x * sin x) + (cos x * cos x)) * sin (- x)
    EQ.≈⟨ solve 4 (λ s c u v → (s :* s :+ c :* c) :* v := c :* (s :* u :+ c :* v) :- s :* (c :* u :- s :* v)) refl
            (sin x) (cos x) (cos (- x)) (sin (- x)) ⟩
  (cos x * ((sin x * cos (- x)) + (cos x * sin (- x)))) - (sin x * ((cos x * cos (- x)) - (sin x * sin (- x))))
    EQ.≈⟨ +-cong (*-cong refl (E1 x)) (-‿cong (*-cong refl (E2 x))) ⟩
  (cos x * 0#) - (sin x * 1#)
    EQ.≈⟨ +-cong (zeroʳ (cos x)) (-‿cong (*-identityʳ (sin x))) ⟩
  0# + (- sin x)
    EQ.≈⟨ +-identityˡ (- sin x) ⟩
  - sin x
    EQ.∎

sin-- : ∀ x y → sin (x - y) ≈ ((sin x * cos y) - (cos x * sin y))
sin-- x y = trans (sin-+ x (- y))
  (+-cong (*-cong refl (cos-neg y))
          (trans (*-cong refl (sin-neg y)) (solve 2 (λ c s → c :* :- s := :- (c :* s)) refl (cos x) (sin y))))

cos-- : ∀ x y → cos (x - y) ≈ ((cos x * cos y) + (sin x * sin y))
cos-- x y = trans (cos-+ x (- y))
  (+-cong (*-cong refl (cos-neg y))
          (trans (-‿cong (*-cong refl (sin-neg y))) (solve 2 (λ s t → :- (s :* :- t) := s :* t) refl (sin x) (sin y))))

sin-double : ∀ x → sin (x + x) ≈ ((sin x * cos x) + (sin x * cos x))
sin-double x = trans (sin-+ x x) (+-cong refl (*-comm (cos x) (sin x)))

cos-double : ∀ x → cos (x + x) ≈ ((cos x * cos x) - (sin x * sin x))
cos-double x = cos-+ x x

cos-double-sin : ∀ x → cos (x + x) ≈ (1# - ((sin x * sin x) + (sin x * sin x)))
cos-double-sin x = trans (cos-+ x x)
  (trans (solve 2 (λ s c → c :* c :- s :* s := (s :* s :+ c :* c) :- (s :* s :+ s :* s)) refl (sin x) (cos x))
         (+-cong (sin²+cos² x) refl))

cos-double-cos : ∀ x → cos (x + x) ≈ (((cos x * cos x) + (cos x * cos x)) - 1#)
cos-double-cos x = trans (cos-+ x x)
  (trans (solve 2 (λ s c → c :* c :- s :* s := (c :* c :+ c :* c) :- (s :* s :+ c :* c)) refl (sin x) (cos x))
         (+-cong refl (-‿cong (sin²+cos² x))))

-- t * t ≤ 1# gives ∣ t ∣ ≤ 1#
sq≤1⇒≤1 : ∀ {t} → (t * t) ≤ 1# → t ≤ 1#
sq≤1⇒≤1 {t} h 1<t = h (<-trans 1<t (<-respˡ-≈ (*-identityˡ t) (*-mono-<-pos {1#} {t} {t} (<-trans 0<1 1<t) 1<t)))

sq≤1⇒∣∣≤1 : ∀ {t} → (t * t) ≤ 1# → ∣ t ∣ ≤ 1#
sq≤1⇒∣∣≤1 {t} h = ∣∣≤-intro (sq≤1⇒≤1 h)
  (sq≤1⇒≤1 {(- t)} (≤-respˡ-≈ (solve 1 (λ t → t :* t := :- t :* :- t) refl t) h))

∣sin∣≤1 : ∀ x → ∣ sin x ∣ ≤ 1#
∣sin∣≤1 x = sq≤1⇒∣∣≤1 (≤-trans {sin x * sin x} {(sin x * sin x) + (cos x * cos x)} {1#}
  (≤-respˡ-≈ (+-identityʳ (sin x * sin x)) (+-mono-≤ˡ (sin x * sin x) (square-nonneg (cos x))))
  (≤-respʳ-≈ (sin²+cos² x) ≤-refl))

∣cos∣≤1 : ∀ x → ∣ cos x ∣ ≤ 1#
∣cos∣≤1 x = sq≤1⇒∣∣≤1 (≤-trans {cos x * cos x} {(sin x * sin x) + (cos x * cos x)} {1#}
  (≤-respˡ-≈ (+-identityˡ (cos x * cos x)) (+-mono-≤ (cos x * cos x) (square-nonneg (sin x))))
  (≤-respʳ-≈ (sin²+cos² x) ≤-refl))
