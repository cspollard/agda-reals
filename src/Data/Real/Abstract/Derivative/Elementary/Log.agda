{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- log′ = 1 / x on [ a , b ] with 0 < a, for the logarithm of a natural
-- exponential (Data.Real.Abstract.Exp.Log, any IsLog).
--
-- The logarithm of Exp.Log is built pointwise (one exact-ivt for each x), so
-- it is not Inverse.f⁻¹.  Rather than show that it agrees with an f⁻¹ and
-- transport the derivative, the inverse rule of Derivative.Inverse is
-- applied to  g = log  directly: that rule only asks for a right inverse
-- of  exp  on [ a , b ]  with values in  [ l , u ] = [ - a⁻¹ , b ] ,  where
-- exp is strictly increasing with  exp′ = exp ≥ exp l > 0.  The range is
-- the content of exp (- a⁻¹) ≤ a (Exp.Log.exp-bounds) and  y ≤ b ≤ exp b.
--
-- log takes a proof 0 < x, so it is not a function A → A.  The statement is
-- therefore about any total function lg that agrees with log on [ a , b ]
-- (lg x ≈ log x p), for instance the clamped logarithm
--
--   log⁺ a 0<a x = log (x ⊔ a) _
--
-- (log⁺-spec), and its derivative is given by specification lg′ x * x ≈ 1#.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Exp.Structures using (IsLog)

module Data.Real.Abstract.Derivative.Elementary.Log
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) {log : (x : A) → 0# < x → A} (Lg : IsLog F exp log) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (small-ℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsDerivative)
open import Data.Real.Abstract.Derivative.Inverse F L using (inverse-derivative)
open import Data.Real.Abstract.Derivative.Exp F L using (exp-derivative)
open import Data.Real.Abstract.Exp.Log F L N using (exp-strictly-increasing; exp-bounds)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open IsNaturalExp N
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤; exp-reflects-≤)

-- the clamped logarithm
log⁺ : ∀ {a} → 0# < a → A → A
log⁺ {a} 0<a x = log (x ⊔ a) (<-≤-trans 0<a (y≤x⊔y x a))

log⁺-spec : ∀ {a x} (0<a : 0# < a) (p : 0# < x) → a ≤ x → log⁺ 0<a x ≈ log x p
log⁺-spec {a} {x} 0<a p a≤x = IsLog.log-cong Lg x⊔a≈x (<-≤-trans 0<a (y≤x⊔y x a)) p
  where
  x⊔a≈x : (x ⊔ a) ≈ x
  x⊔a≈x = ≤-antisym (⊔-lub {x} {a} {x} ≤-refl a≤x) (x≤x⊔y x a)

log-derivative : IsArchimedean → ∀ {a b} → 0# < a → ∀ lg lg′ →
                 (∀ x (p : 0# < x) → x ∈[ a , b ] → lg x ≈ log x p) →
                 (∀ x → x ∈[ a , b ] → (lg′ x * x) ≈ 1#) → IsDerivative a b lg lg′
log-derivative arch {a} {b} 0<a lg lg′ lgspec lg′spec =
  inverse-derivative arch {l = l} {u = b} {c = a} {d = b} {f = exp} {f′ = exp} {g = lg} {g′ = lg′}
    (exp-strictly-increasing arch l b) (exp-derivative N arch l b) (proj₁ mb) lb gmaps ginv spec
  where
  l : A
  l = - (a ⁻¹[ 0<⇒#0 0<a ])

  mb : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ exp l)
  mb = small-ℕ arch (exp-pos l)

  lb : ∀ x → x ∈[ l , b ] → 1/[1+ proj₁ mb ] ≤ exp x
  lb x x∈ = ≤-trans {1/[1+ proj₁ mb ]} {exp l} {exp x} (proj₂ mb) (exp-mono-≤ (_∈[_,_].lo x∈))

  0<y : ∀ {y} → y ∈[ a , b ] → 0# < y
  0<y y∈ = <-≤-trans 0<a (_∈[_,_].lo y∈)

  ginv : ∀ y → y ∈[ a , b ] → exp (lg y) ≈ y
  ginv y y∈ = trans (exp-cong (lgspec y (0<y y∈) y∈)) (IsLog.exp-log Lg (0<y y∈))

  -- exp l ≤ a ≤ y = exp (lg y) ≤ b ≤ exp b
  gmaps : ∀ y → y ∈[ a , b ] → lg y ∈[ l , b ]
  gmaps y y∈ = mk∈ lo hi
    where
    lo : l ≤ lg y
    lo = exp-reflects-≤ (≤-trans {exp l} {y} {exp (lg y)} (≤-trans {exp l} {a} {y} (proj₁ (exp-bounds 0<a)) (_∈[_,_].lo y∈))
                           (≤-reflexive (sym (ginv y y∈))))

    b≤exp-b : b ≤ exp b
    b≤exp-b = ≤-trans {b} {1# + b} {exp b} (≤-respˡ-≈ (+-identityˡ b) (+-mono-≤ b (<⇒≤ 0<1))) (1+≤exp b)

    hi : lg y ≤ b
    hi = exp-reflects-≤ (≤-trans {exp (lg y)} {y} {exp b} (≤-reflexive (ginv y y∈))
                           (≤-trans {y} {b} {exp b} (_∈[_,_].hi y∈) b≤exp-b))

  spec : ∀ y → y ∈[ a , b ] → (lg′ y * exp (lg y)) ≈ 1#
  spec y y∈ = trans (*-cong refl (ginv y y∈)) (lg′spec y y∈)

-- the clamped logarithm on [ a , b ]
log⁺-derivative : IsArchimedean → ∀ {a b} (0<a : 0# < a) → ∀ {lg′} →
                  (∀ x → x ∈[ a , b ] → (lg′ x * x) ≈ 1#) → IsDerivative a b (log⁺ 0<a) lg′
log⁺-derivative arch {a} {b} 0<a {lg′} spec =
  log-derivative arch 0<a (log⁺ 0<a) lg′ (λ x p x∈ → log⁺-spec 0<a p (_∈[_,_].lo x∈)) spec
