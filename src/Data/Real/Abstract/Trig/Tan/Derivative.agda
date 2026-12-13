{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- tan′ = 1 + tan² and the strict increase of tan on [ - c , c ] for
-- c < π/2 (PLAN.md M17e), over an IsTrig with  cos 2 < 0  (as Trig.Pi).
--
-- On [ - c , c ] with 0 < c < π/2,  cos x ≥ cos c > 0  (Trig.Pi.cos-ge and
-- cos-pos), so the quotient rule of Derivative.BoundFree applies to
-- tan = sin / cos.  As for log (Derivative.Elementary.Log) the statement is
-- by specification: any total function tn agreeing with tan on [ - c , c ]
-- (tn x ≈ tan x p) and any tn′ with tn′ x ≈ 1 + tn x * tn x there.  The
-- total function  tan⁺ (cos c)  of Tan.Base is the canonical choice.
--
--   tan-derivative         IsDerivative (- c) c tn tn′
--   tan-strictly-increasing  IsStrictlyIncreasing (- c) c tn  for tn congruent
--       (derivative⇒strictly-increasing with the bound tn′ ≥ 1 = 1/[1+ 0 ])
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Tan.Derivative
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (small-ℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsDerivative)
open import Data.Real.Abstract.Derivative.BoundFree F L using (derivative-/′)
open import Data.Real.Abstract.Derivative.Increasing F L using (derivative⇒strictly-increasing)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing)
open import Data.Real.Abstract.Trig.Tan.Base T
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Pi.Interval T using (two; e0≈1)
open import Data.Real.Abstract.Trig.Pi T using (module Pis)
open import Data.Real.Abstract.Derivative.Trig T using (sin-derivative; cos-derivative)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Tans (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#) where

  open Pis arch C cos2

  private
    abs-nonneg : ∀ {c} → 0# ≤ c → ∣ c ∣ ≈ c
    abs-nonneg {c} 0≤c = ≤-antisym (∣∣≤-nonneg 0≤c) (x≤∣x∣ c)

    -c<c : ∀ {c} → 0# < c → (- c) < c
    -c<c 0<c = <-trans (0<⇒-<0 0<c) 0<c

  -- windows [ - c , c ]
  cos-pos-nonneg : ∀ {c} → 0# ≤ c → c < π/2 → 0# < cos c
  cos-pos-nonneg {c} 0≤c c<z = cos-pos (<-respˡ-≈ (sym (abs-nonneg 0≤c)) c<z)

  cos-window : ∀ {c} → 0# ≤ c → c < π/2 → ∀ {x} → x ∈[ - c , c ] → cos c ≤ cos x
  cos-window {c} 0≤c c<z {x} (mk∈ lo hi) =
    cos-ge (<⇒≤ c<z) (∣∣≤-intro hi (≤-respʳ-≈ (-‿involutive c) (-‿anti-≤ lo)))

  pos-window : ∀ {c} → 0# ≤ c → c < π/2 → ∀ {x} → x ∈[ - c , c ] → 0# < cos x
  pos-window {c} 0≤c c<z {x} x∈ = <-≤-trans {0#} {cos c} {cos x} (cos-pos-nonneg 0≤c c<z) (cos-window 0≤c c<z x∈)

  -- tan′ = 1 + tan² on [ - c , c ]
  tan-derivative : ∀ {c} → 0# < c → c < π/2 → ∀ (tn tn′ : A → A) →
                   (∀ x (p : 0# < cos x) → x ∈[ - c , c ] → tn x ≈ tan x p) →
                   (∀ x → x ∈[ - c , c ] → tn′ x ≈ (1# + (tn x * tn x))) →
                   IsDerivative (- c) c tn tn′
  tan-derivative {c} 0<c c<z tn tn′ tnspec tn′spec =
    derivative-/′ arch (-c<c 0<c) {f = sin} {f′ = cos} {g = cos} {g′ = λ x → - sin x} {h = tn} {h′ = tn′}
      (proj₁ mb) lb hspec h′spec (sin-derivative arch (- c) c) (cos-derivative arch (- c) c)
    where
    0≤c : 0# ≤ c
    0≤c = <⇒≤ 0<c

    mb : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ cos c)
    mb = small-ℕ arch (cos-pos-nonneg 0≤c c<z)

    lb : ∀ x → x ∈[ - c , c ] → 1/[1+ proj₁ mb ] ≤ ∣ cos x ∣
    lb x x∈ = ≤-trans {1/[1+ proj₁ mb ]} {cos c} {∣ cos x ∣} (proj₂ mb)
                (≤-trans {cos c} {cos x} {∣ cos x ∣} (cos-window 0≤c c<z x∈) (x≤∣x∣ (cos x)))

    hspec : ∀ x → x ∈[ - c , c ] → (tn x * cos x) ≈ sin x
    hspec x x∈ = trans (*-cong (tnspec x (pos-window 0≤c c<z x∈) x∈) refl) (tan-spec x (pos-window 0≤c c<z x∈))

    h′spec : ∀ x → x ∈[ - c , c ] → (tn′ x * (cos x * cos x)) ≈ ((cos x * cos x) - (sin x * (- sin x)))
    h′spec x x∈ =
      trans (*-cong (tn′spec x x∈) refl)
        (trans (solve 2 (λ t c → (con (+ 1) :+ t :* t) :* (c :* c) := c :* c :+ (t :* c) :* (t :* c)) refl (tn x) (cos x))
          (trans (+-cong refl (*-cong (hspec x x∈) (hspec x x∈)))
                 (solve 2 (λ c s → c :* c :+ s :* s := c :* c :- s :* (:- s)) refl (cos x) (sin x))))

  tan-strictly-increasing : ∀ {c} → 0# < c → c < π/2 → ∀ (tn tn′ : A → A) →
                   (∀ {x y} → x ≈ y → tn x ≈ tn y) →
                   (∀ x (p : 0# < cos x) → x ∈[ - c , c ] → tn x ≈ tan x p) →
                   (∀ x → x ∈[ - c , c ] → tn′ x ≈ (1# + (tn x * tn x))) →
                   IsStrictlyIncreasing (- c) c tn
  tan-strictly-increasing {c} 0<c c<z tn tn′ cong tnspec tn′spec =
    derivative⇒strictly-increasing arch (tan-derivative 0<c c<z tn tn′ tnspec tn′spec) 0 lb (-c<c 0<c) cong
    where
    lb : ∀ x → x ∈[ - c , c ] → 1/[1+ 0 ] ≤ tn′ x
    lb x x∈ = ≤-trans {1/[1+ 0 ]} {1# + (tn x * tn x)} {tn′ x}
                (≤-trans {1/[1+ 0 ]} {1# + 0#} {1# + (tn x * tn x)}
                  (≤-reflexive (trans e0≈1 (sym (+-identityʳ 1#))))
                  (+-mono-≤ˡ 1# (square-nonneg (tn x))))
                (≤-reflexive (sym (tn′spec x x∈)))

  -- the canonical total tangent on [ - c , c ]
  tanW : ∀ {c} → 0# ≤ c → c < π/2 → A → A
  tanW 0≤c c<z = tan⁺ (cos _) (cos-pos-nonneg 0≤c c<z)

  tanW-spec : ∀ {c} (0≤c : 0# ≤ c) (c<z : c < π/2) {x} → x ∈[ - c , c ] → (p : 0# < cos x) →
              tanW 0≤c c<z x ≈ tan x p
  tanW-spec 0≤c c<z x∈ p = tan⁺-spec (cos-pos-nonneg 0≤c c<z) (cos-window 0≤c c<z x∈) p

  tanW-derivative : ∀ {c} (0<c : 0# < c) (c<z : c < π/2) →
                    IsDerivative (- c) c (tanW (<⇒≤ 0<c) c<z) (λ x → 1# + (tanW (<⇒≤ 0<c) c<z x * tanW (<⇒≤ 0<c) c<z x))
  tanW-derivative 0<c c<z =
    tan-derivative 0<c c<z (tanW (<⇒≤ 0<c) c<z) (λ x → 1# + (tanW (<⇒≤ 0<c) c<z x * tanW (<⇒≤ 0<c) c<z x))
      (λ x p x∈ → tanW-spec (<⇒≤ 0<c) c<z x∈ p) (λ x _ → refl)

  tanW-strictly-increasing : ∀ {c} (0<c : 0# < c) (c<z : c < π/2) →
                             IsStrictlyIncreasing (- c) c (tanW (<⇒≤ 0<c) c<z)
  tanW-strictly-increasing 0<c c<z =
    tan-strictly-increasing 0<c c<z (tanW (<⇒≤ 0<c) c<z) (λ x → 1# + (tanW (<⇒≤ 0<c) c<z x * tanW (<⇒≤ 0<c) c<z x))
      (tan⁺-cong (cos-pos-nonneg (<⇒≤ 0<c) c<z)) (λ x p x∈ → tanW-spec (<⇒≤ 0<c) c<z x∈ p) (λ x _ → refl)
