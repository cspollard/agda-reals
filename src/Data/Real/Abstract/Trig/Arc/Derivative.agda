{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- arcsin′ = 1 / √ (1 - x²) and arccos′ = - 1 / √ (1 - x²) away from ±1
-- (PLAN.md M17f), over an IsTrig with  cos 2 < 0  (as Trig.Pi) and any
-- IsSqrt.
--
-- The derivatives exist only on intervals [ a , b ] with  - 1 < a  and
-- b < 1  (they are not uniformly differentiable at ±1).  For such an
-- interval let  e = 1/[1+ k ] ≤ 1 - (b ⊔ - a)  and  c = π/2 - e.  Then
-- sin c = cos e ≥ 1 - e ≥ b ⊔ - a, so arcsin maps [ a , b ] into
-- [ - c , c ] with 0 < c < π/2, where  cos ≥ cos c > 0  bounds the
-- derivative of sin away from 0, and the inverse rule
-- (Derivative.Inverse) applies to f = sin on [ - c , c ].  As for log′ and
-- arctan′ the derivative is stated by specification,
--
--   g′ x * √ (1# - x * x) ≈ 1#       (arcsin),
--   h′ x * √ (1# - x * x) ≈ - 1#     (arccos),
--
-- using  cos (arcsin x) ≈ √ (1 - x²)  (sin² + cos² = 1, cos ≥ 0 on
-- [ - π/2 , π/2 ], uniqueness of square roots).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)
open import Data.Real.Abstract.Root.Structures using (IsSqrt)

module Data.Real.Abstract.Trig.Arc.Derivative
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (small-ℕ; 1/[1+]≤1; 0≤1/[1+])
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsDerivative)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-neg; derivative-const; derivative-+; derivative-resp-f′)
open import Data.Real.Abstract.Derivative.Inverse F L using (inverse-derivative; strictly-increasing-mono)
open import Data.Real.Abstract.Derivative.Trig T using (sin-derivative)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing; strict-<)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub-<)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Root.Properties F L using (unique-sqrt)
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Lipschitz T using (cos-lower)
open import Data.Real.Abstract.Trig.Pi.Interval T using (two; q; 0≤q; 0<q; q+q≈1)
open import Data.Real.Abstract.Trig.Pi T using (module Pis)
open import Data.Real.Abstract.Trig.Arc.Base T using (module Sins)
open import Data.Real.Abstract.Trig.Arc T using (module Arcs)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module ArcDerivatives (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#)
                      {√_ : A → A} (R : IsSqrt F L √_) where

  open Pis arch C cos2
  open Sins arch C cos2
  open Arcs arch C cos2
  open IsSqrt R

  private
    0<π/2 : 0# < π/2
    0<π/2 = <-trans 0<1 1<π/2

  -- cos ≥ 0 on [ - π/2 , π/2 ]
  cos-nonneg : ∀ {t} → t ∈[ - π/2 , π/2 ] → 0# ≤ cos t
  cos-nonneg {t} (mk∈ lo hi) =
    ≤-respˡ-≈ cos-π/2 (cos-ge {π/2} {t} ≤-refl (∣∣≤-intro hi (≤-respʳ-≈ (-‿involutive π/2) (-‿anti-≤ lo))))

  cos-arcsin : ∀ {x} → x ∈[ - 1# , 1# ] → cos (arcsin x) ≈ (√ (1# - (x * x)))
  cos-arcsin {x} x∈ = unique-sqrt (cos-nonneg (arcsin-∈ x)) (√-nonneg (1# - (x * x))) (trans cc≈ (sym (√-square 0≤1-xx)))
    where
    t : A
    t = arcsin x

    xx+cc : ((x * x) + (cos t * cos t)) ≈ 1#
    xx+cc = trans (+-cong (*-cong (sym (sin-arcsin x∈)) (sym (sin-arcsin x∈))) refl) (sin²+cos² t)

    cc≈ : (cos t * cos t) ≈ (1# - (x * x))
    cc≈ = trans (sym (solve 2 (λ xx c → (xx :+ c) :- xx := c) refl (x * x) (cos t * cos t)))
                (+-cong xx+cc refl)

    0≤1-xx : 0# ≤ (1# - (x * x))
    0≤1-xx = ≤-respʳ-≈ cc≈ (square-nonneg (cos t))

  ----------------------------------------------------------------------
  -- arcsin′

  private
    neg<1 : ∀ {x} → (- 1#) < x → (- x) < 1#
    neg<1 {x} p = <-respʳ-≈ (-‿involutive 1#) (-‿anti-< p)

  arcsin-derivative : ∀ a b (g′ : A → A) → (- 1#) < a → b < 1# →
                      (∀ x → x ∈[ a , b ] → (g′ x * (√ (1# - (x * x)))) ≈ 1#) →
                      IsDerivative a b arcsin g′
  arcsin-derivative a b g′ -1<a b<1 spec =
    inverse-derivative arch {l = - c} {u = c} {c = a} {d = b} {f = sin} {f′ = cos} {g = arcsin} {g′ = g′}
      Sc (sin-derivative arch (- c) c) (proj₁ mb) lb gmaps ginv spec′
    where
    m : A
    m = b ⊔ (- a)

    m<1 : m < 1#
    m<1 = ⊔-lub-< {b} {(- a)} {1#} b<1 (neg<1 -1<a)

    0<δ : 0# < (1# - m)
    0<δ = Equivalence.to (y<x⇔0<x-y {1#} {m}) m<1

    kk : Σ[ k ∈ ℕ ] (1/[1+ k ] ≤ (1# - m))
    kk = small-ℕ arch 0<δ

    e c : A
    e = 1/[1+ proj₁ kk ]
    c = π/2 - e

    0<e : 0# < e
    0<e = 0<1/[1+] (proj₁ kk)

    e<π/2 : e < π/2
    e<π/2 = ≤-<-trans {e} {1#} {π/2} (1/[1+]≤1 (proj₁ kk)) 1<π/2

    0<c : 0# < c
    0<c = Equivalence.to (y<x⇔0<x-y {π/2} {e}) e<π/2

    c<π/2 : c < π/2
    c<π/2 = Equivalence.from (y<x⇔0<x-y {π/2} {c})
              (<-respʳ-≈ (sym (solve 2 (λ z e → z :- (z :- e) := e) refl π/2 e)) 0<e)

    abs-c : ∣ c ∣ ≈ c
    abs-c = ≤-antisym (∣∣≤-nonneg (<⇒≤ 0<c)) (x≤∣x∣ c)

    c≤π/2 : c ≤ π/2
    c≤π/2 = <⇒≤ c<π/2

    -π/2≤c : (- π/2) ≤ c
    -π/2≤c = ≤-trans { - π/2} {0#} {c} (≤-trans { - π/2} { - 0#} {0#} (-‿anti-≤ (<⇒≤ 0<π/2)) (≤-reflexive -0≈0)) (<⇒≤ 0<c)

    c∈ : c ∈[ - π/2 , π/2 ]
    c∈ = mk∈ -π/2≤c c≤π/2

    -- sin c = cos e ≥ 1 - e ≥ m
    m≤sin-c : m ≤ sin c
    m≤sin-c = begin
      m
        ≈˘⟨ solve 2 (λ one m → one :- (one :- m) := m) refl 1# m ⟩
      1# - (1# - m)
        ≤⟨ +-mono-≤ˡ 1# (-‿anti-≤ (proj₂ kk)) ⟩
      1# - e
        ≤⟨ +-mono-≤ˡ 1# (-‿anti-≤ ee-q≤e) ⟩
      1# - ((e * e) * q)
        ≤⟨ cos-lower arch e ⟩
      cos e
        ≈˘⟨ sin-π/2- e ⟩
      sin c
        ∎
      where
      0≤e : 0# ≤ e
      0≤e = 0≤1/[1+] (proj₁ kk)

      e≤1 : e ≤ 1#
      e≤1 = 1/[1+]≤1 (proj₁ kk)

      ee≤e : (e * e) ≤ e
      ee≤e = ≤-respʳ-≈ (*-identityʳ e) (*-mono-≤ˡ 0≤e e≤1)

      ee-q≤e : ((e * e) * q) ≤ e
      ee-q≤e = ≤-trans {(e * e) * q} {e * q} {e} (*-mono-≤-nonneg 0≤q ee≤e)
                 (≤-respʳ-≈ (*-identityʳ e) (*-mono-≤ˡ 0≤e (1/[1+]≤1 1)))

    Sc : IsStrictlyIncreasing (- c) c sin
    Sc = strictly-increasing-mono (-‿anti-≤ c≤π/2) c≤π/2 sin-strictly-increasing

    mb : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ cos c)
    mb = small-ℕ arch (cos-pos (<-respˡ-≈ (sym abs-c) c<π/2))

    lb : ∀ x → x ∈[ - c , c ] → 1/[1+ proj₁ mb ] ≤ cos x
    lb x (mk∈ lo hi) = ≤-trans {1/[1+ proj₁ mb ]} {cos c} {cos x} (proj₂ mb)
                         (cos-ge {c} {x} c≤π/2 (∣∣≤-intro hi (≤-respʳ-≈ (-‿involutive c) (-‿anti-≤ lo))))

    in1 : ∀ {y} → y ∈[ a , b ] → y ∈[ - 1# , 1# ]
    in1 (mk∈ lo hi) = mk∈ (≤-trans {(- 1#)} {a} (<⇒≤ -1<a) lo) (≤-trans hi (<⇒≤ b<1))

    neg1 : ∀ {y} → y ∈[ - 1# , 1# ] → (- y) ∈[ - 1# , 1# ]
    neg1 (mk∈ lo hi) = mk∈ (-‿anti-≤ hi) (≤-respʳ-≈ (-‿involutive 1#) (-‿anti-≤ lo))

    up : ∀ {y} → y ∈[ - 1# , 1# ] → y ≤ sin c → arcsin y ≤ c
    up {y} y∈ ys cl = ys (<-respʳ-≈ (sin-arcsin y∈)
                           (strict-< arch sin-strictly-increasing {arcsin y} {c} (arcsin-∈ y) c∈ cl))

    gmaps : ∀ y → y ∈[ a , b ] → arcsin y ∈[ - c , c ]
    gmaps y (mk∈ lo hi) = mk∈ lower (up y∈1 (≤-trans {y} {b} {sin c} hi (≤-trans {b} {m} {sin c} (x≤x⊔y b (- a)) m≤sin-c)))
      where
      y∈1 : y ∈[ - 1# , 1# ]
      y∈1 = in1 (mk∈ lo hi)

      neg≤ : (- arcsin y) ≤ c
      neg≤ = ≤-respˡ-≈ (arcsin-neg y∈1)
               (up (neg1 y∈1) (≤-trans { - y} { - a} {sin c} (-‿anti-≤ lo)
                                 (≤-trans { - a} {m} {sin c} (y≤x⊔y b (- a)) m≤sin-c)))

      lower : (- c) ≤ arcsin y
      lower = ≤-respʳ-≈ (-‿involutive (arcsin y)) (-‿anti-≤ neg≤)

    ginv : ∀ y → y ∈[ a , b ] → sin (arcsin y) ≈ y
    ginv y y∈ = sin-arcsin (in1 y∈)

    spec′ : ∀ y → y ∈[ a , b ] → (g′ y * cos (arcsin y)) ≈ 1#
    spec′ y y∈ = trans (*-cong refl (cos-arcsin (in1 y∈))) (spec y y∈)

  ----------------------------------------------------------------------
  -- arccos′  (arccos = π/2 - arcsin)

  arccos-derivative : ∀ a b (h′ : A → A) → (- 1#) < a → b < 1# →
                      (∀ x → x ∈[ a , b ] → (h′ x * (√ (1# - (x * x)))) ≈ (- 1#)) →
                      IsDerivative a b arccos h′
  arccos-derivative a b h′ -1<a b<1 spec =
    derivative-resp-f′ (λ x _ → trans (+-identityˡ (- (- h′ x))) (-‿involutive (h′ x)))
      (derivative-+ (derivative-const π/2) (derivative-neg D))
    where
    D : IsDerivative a b arcsin (λ x → - h′ x)
    D = arcsin-derivative a b (λ x → - h′ x) -1<a b<1 spec₁
      where
      spec₁ : ∀ x → x ∈[ a , b ] → ((- h′ x) * (√ (1# - (x * x)))) ≈ 1#
      spec₁ x x∈ = trans (solve 2 (λ h s → (:- h) :* s := :- (h :* s)) refl (h′ x) (√ (1# - (x * x))))
                     (trans (-‿cong (spec x x∈)) (-‿involutive 1#))
