{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The tangent over an IsTrig (PLAN.md M17e): tan x p = sin x / cos x for
-- a proof p : 0 < cos x, proof-carrying like Exp.Log.log, and a total
-- version tan⁺ m 0<m x = sin x / (cos x ⊔ m) for a fixed 0 < m, which
-- agrees with tan wherever m ≤ cos x.  The total version is what the
-- exact intermediate value theorem and the derivative lemmas consume: it
-- is a function A → A, congruent for every pair x ≈ y, and its division is
-- by an element apart from 0 whose proof does not depend on x.
--
--   tan-cong, tan-0, tan-neg, tan-spec (tan x p * cos x ≈ sin x)
--   tan⁺-cong, tan⁺-spec, tan⁺-neg
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Tan.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open IsPseudoOrderedLattice L using (⊔-cong; x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Trig.Properties T
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- tan x p

tan : ∀ x → 0# < cos x → A
tan x p = div (sin x) (cos x) (0<⇒#0 p)

tan-cong : ∀ {x y} → x ≈ y → (p : 0# < cos x) (q : 0# < cos y) → tan x p ≈ tan y q
tan-cong e p q = div-cong (sin-cong e) (cos-cong e) (0<⇒#0 p) (0<⇒#0 q)

tan-spec : ∀ x (p : 0# < cos x) → (tan x p * cos x) ≈ sin x
tan-spec x p = div-*-cancel (0<⇒#0 p)

tan-0 : (p : 0# < cos 0#) → tan 0# p ≈ 0#
tan-0 p = trans (*-cong (sin-0) refl) (zeroˡ _)

tan-neg : ∀ x (p : 0# < cos x) (q : 0# < cos (- x)) → tan (- x) q ≈ (- tan x p)
tan-neg x p q =
  trans (*-cong (sin-neg x) (⁻¹-cong (cos-neg x) (0<⇒#0 q) (0<⇒#0 p)))
        (solve 2 (λ s i → (:- s) :* i := :- (s :* i)) refl (sin x) (cos x ⁻¹[ 0<⇒#0 p ]))

------------------------------------------------------------------------
-- The total version, dividing by cos x ⊔ m

private
  pos⊔ : ∀ {m} → 0# < m → ∀ x → 0# < (cos x ⊔ m)
  pos⊔ {m} 0<m x = <-≤-trans {0#} {m} {cos x ⊔ m} 0<m (y≤x⊔y (cos x) m)

tan⁺ : (m : A) → 0# < m → A → A
tan⁺ m 0<m x = div (sin x) (cos x ⊔ m) (0<⇒#0 (pos⊔ 0<m x))

tan⁺-cong : ∀ {m} (0<m : 0# < m) {x y} → x ≈ y → tan⁺ m 0<m x ≈ tan⁺ m 0<m y
tan⁺-cong 0<m e = div-cong (sin-cong e) (⊔-cong (cos-cong e) refl) (0<⇒#0 (pos⊔ 0<m _)) (0<⇒#0 (pos⊔ 0<m _))

-- where m ≤ cos x, the total version is tan
tan⁺-spec : ∀ {m} (0<m : 0# < m) {x} → m ≤ cos x → (p : 0# < cos x) → tan⁺ m 0<m x ≈ tan x p
tan⁺-spec {m} 0<m {x} m≤c p =
  div-cong refl (≤-antisym (⊔-lub {cos x} {m} {cos x} ≤-refl m≤c) (x≤x⊔y (cos x) m))
           (0<⇒#0 (pos⊔ 0<m x)) (0<⇒#0 p)

tan⁺-neg : ∀ {m} (0<m : 0# < m) x → tan⁺ m 0<m (- x) ≈ (- tan⁺ m 0<m x)
tan⁺-neg 0<m x =
  trans (*-cong (sin-neg x) (⁻¹-cong (⊔-cong (cos-neg x) refl) (0<⇒#0 (pos⊔ 0<m (- x))) (0<⇒#0 (pos⊔ 0<m x))))
        (solve 2 (λ s i → (:- s) :* i := :- (s :* i)) refl (sin x) ((cos x ⊔ _) ⁻¹[ 0<⇒#0 (pos⊔ 0<m x) ]))
