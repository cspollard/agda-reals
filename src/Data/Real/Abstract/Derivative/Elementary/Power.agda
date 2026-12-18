{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derivatives of the real power  x ^ʳ y = exp (y * log x)  in each
-- argument (Data.Real.Abstract.Exp.Power), over an Archimedean ordered
-- Heyting field with a natural exponential and a logarithm.  Both are the
-- chain rule without bounds (Derivative.BoundFree) for  exp ∘ φ  on an
-- interval with l < u,  where  φ y = y * c  with c = log x  (in the
-- exponent) respectively  φ x = y * log x  (in the base); the interval
-- for exp is  [ - B , B ]  for a natural bound B of φ
-- (Theorems.derivative⇒bounded-f), so that exp′ = exp
-- (Derivative.Exp) applies there.
--
--   pow-derivative-ʸ  ∂ᵧ (x ^ʳ y) = log x * x ^ʳ y             for y ∈ [ l , u ]
--   pow-derivative-ˣ  ∂ₓ (x ^ʳ y) = y * x ^ʳ (y - 1)           for x ∈ [ a , b ], 0 < a < b
--
-- Since x ^ʳ y needs a proof 0 < x, both are stated about a total function P
-- that agrees with the power on the interval (P y ≈ x ^ʳ⟨ p ⟩ y), and in the
-- second case the derivative P′ agrees with  y * x ^ʳ⟨ p ⟩ (y - 1#).  The
-- base case goes through the clamped logarithm  log⁺ a  of Elementary.Log and
-- its derivative  (x ⊔ a)⁻¹ ;  x ^ʳ y = x ^ʳ (y - 1) * x  turns
-- exp (y log x) * (y / x)  into  y * x ^ʳ (y - 1).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Exp.Structures using (IsLog)

module Data.Real.Abstract.Derivative.Elementary.Power
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) {log : (x : A) → 0# < x → A} (Lg : IsLog F exp log) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0<fromℕ-suc)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Rules F L
  using (derivative-const-*; derivative-id; derivative-resp-f; derivative-resp-f′)
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative⇒bounded-f)
open import Data.Real.Abstract.Derivative.BoundFree F L using (derivative-∘′)
open import Data.Real.Abstract.Derivative.Exp F L using (exp-derivative)
open import Data.Real.Abstract.Derivative.Elementary.Log F L N Lg using (log⁺; log⁺-spec; log-derivative)
open import Data.Real.Abstract.Exp.Power Lg using (_^ʳ⟨_⟩_; pow-cong; pow-+; pow-1)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open IsNaturalExp N using (exp-cong)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

-- a function with a derivative on [ l , u ] stays in a symmetric interval [ - B , B ],
-- on which exp is differentiable
private
  box : IsArchimedean → ∀ {l u φ φ′} → l < u → IsDerivative l u φ φ′ →
        Σ[ B ∈ ℕ ] (∀ x → x ∈[ l , u ] → φ x ∈[ - fromℕ (suc B) , fromℕ (suc B) ])
  box arch l<u D = proj₁ b , λ x x∈ →
    let lo , hi = Equivalence.to ∣∣≤⇔ (proj₂ b x x∈)
    in mk∈ (≤-trans (-‿anti-≤ (fromℕ≤suc (proj₁ b))) lo) (≤-trans hi (fromℕ≤suc (proj₁ b)))
    where
    b = derivative⇒bounded-f arch l<u D

  -B<B : ∀ B → (- fromℕ (suc B)) < fromℕ (suc B)
  -B<B B = <-trans (0<⇒-<0 (0<fromℕ-suc B)) (0<fromℕ-suc B)

  -- exp ∘ φ
  chain : ∀ (arch : IsArchimedean) {l u φ φ′} → l < u → (D : IsDerivative l u φ φ′) →
          IsDerivative l u (λ x → exp (φ x)) (λ x → exp (φ x) * φ′ x)
  chain arch l<u D = derivative-∘′ arch l<u (-B<B (proj₁ bx)) (proj₂ bx) D
                       (exp-derivative N arch (- fromℕ (suc (proj₁ bx))) (fromℕ (suc (proj₁ bx))))
    where
    bx = box arch l<u D

pow-derivative-ʸ : IsArchimedean → ∀ {l u} → l < u → ∀ x (p : 0# < x) → ∀ {P} →
                   (∀ y → y ∈[ l , u ] → P y ≈ (x ^ʳ⟨ p ⟩ y)) →
                   IsDerivative l u P (λ y → log x p * P y)
pow-derivative-ʸ arch {l} {u} l<u x p {P} Pspec =
  derivative-resp-f′ {f = P} (λ y y∈ → sym (trans (*-cong refl (P≈ y y∈))
                                              (solve 2 (λ c e → c :* e := e :* (c :* con (+ 1))) refl (log x p) (exp (log x p * y)))))
    (derivative-resp-f (λ y y∈ → sym (P≈ y y∈)) (chain arch l<u Dlin))
  where
  Kc : Σ[ K ∈ ℕ ] (∣ log x p ∣ ≤ fromℕ K)
  Kc = bound-ℕ arch ∣ log x p ∣

  Dlin : IsDerivative l u (λ y → log x p * y) (λ y → log x p * 1#)
  Dlin = derivative-const-* (log x p) (proj₁ Kc) (proj₂ Kc) (derivative-id {l} {u})

  P≈ : ∀ y → y ∈[ l , u ] → P y ≈ exp (log x p * y)
  P≈ y y∈ = trans (Pspec y y∈) (exp-cong (*-comm y (log x p)))

pow-derivative-ˣ : IsArchimedean → ∀ {a b} → 0# < a → a < b → ∀ {y} {P} {P′} →
                   (∀ x (p : 0# < x) → x ∈[ a , b ] → P x ≈ (x ^ʳ⟨ p ⟩ y)) →
                   (∀ x (p : 0# < x) → x ∈[ a , b ] → P′ x ≈ (y * (x ^ʳ⟨ p ⟩ (y - 1#)))) →
                   IsDerivative a b P P′
pow-derivative-ˣ arch {a} {b} 0<a a<b {y} {P} {P′} Pspec P′spec =
  derivative-resp-f′ {f = P} (λ x x∈ → chain-eq x∈)
    (derivative-resp-f (λ x x∈ → sym (P≈ x x∈)) (chain arch a<b Dlin))
  where
  0<x : ∀ {x} → x ∈[ a , b ] → 0# < x
  0<x x∈ = <-≤-trans 0<a (_∈[_,_].lo x∈)

  ⊔≥ : ∀ x → (x ⊔ a) # 0#
  ⊔≥ x = 0<⇒#0 (<-≤-trans 0<a (y≤x⊔y x a))

  inv⁺ : A → A
  inv⁺ x = (x ⊔ a) ⁻¹[ ⊔≥ x ]

  x⊔a≈x : ∀ {x} → a ≤ x → (x ⊔ a) ≈ x
  x⊔a≈x {x} a≤x = ≤-antisym (⊔-lub {x} {a} {x} ≤-refl a≤x) (x≤x⊔y x a)

  inv⁺-spec : ∀ x → x ∈[ a , b ] → (inv⁺ x * x) ≈ 1#
  inv⁺-spec x x∈ = trans (*-cong refl (sym (x⊔a≈x (_∈[_,_].lo x∈)))) (⁻¹-inverseˡ (⊔≥ x))

  Dlog : IsDerivative a b (log⁺ 0<a) inv⁺
  Dlog = log-derivative arch 0<a (log⁺ 0<a) inv⁺ (λ x p x∈ → log⁺-spec 0<a p (_∈[_,_].lo x∈)) inv⁺-spec

  Ky : Σ[ K ∈ ℕ ] (∣ y ∣ ≤ fromℕ K)
  Ky = bound-ℕ arch ∣ y ∣

  Dlin : IsDerivative a b (λ x → y * log⁺ 0<a x) (λ x → y * inv⁺ x)
  Dlin = derivative-const-* y (proj₁ Ky) (proj₂ Ky) Dlog

  -- exp (y * log⁺ x) ≈ P x
  P≈ : ∀ x → x ∈[ a , b ] → P x ≈ exp (y * log⁺ 0<a x)
  P≈ x x∈ = trans (Pspec x (0<x x∈) x∈) (exp-cong (*-cong refl (sym (log⁺-spec 0<a (0<x x∈) (_∈[_,_].lo x∈)))))

  -- x ^ʳ y = x ^ʳ (y - 1) * x
  split : ∀ x (p : 0# < x) → (x ^ʳ⟨ p ⟩ y) ≈ ((x ^ʳ⟨ p ⟩ (y - 1#)) * x)
  split x p = trans (pow-cong p p refl (sym (x-y+y≈x y 1#)))
                (trans (pow-+ x p (y - 1#) 1#) (*-cong refl (pow-1 x p)))

  chain-eq : ∀ {x} → x ∈[ a , b ] → (exp (y * log⁺ 0<a x) * (y * inv⁺ x)) ≈ P′ x
  chain-eq {x} x∈ =
    trans (*-cong (sym (P≈ x x∈)) refl)
      (trans (*-cong (trans (Pspec x p x∈) (split x p)) refl)
        (trans (solve 4 (λ Q x y I → (Q :* x) :* (y :* I) := (y :* Q) :* (I :* x)) refl (x ^ʳ⟨ p ⟩ (y - 1#)) x y (inv⁺ x))
          (trans (*-cong refl (inv⁺-spec x x∈))
            (trans (*-identityʳ (y * (x ^ʳ⟨ p ⟩ (y - 1#)))) (sym (P′spec x p x∈))))))
    where
    p : 0# < x
    p = 0<x x∈
