{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- arcsin and arccos, over an IsTrig with  cos 2 < 0  (as
-- Trig.Pi), an Archimedean Cauchy-complete ordered Heyting field with a
-- pseudo-ordered lattice.
--
-- sin is strictly increasing on [ - π/2 , π/2 ] (Trig.Arc.Base), with
-- sin (- π/2) = - 1 and sin (π/2) = 1, so the Inverse module (Data.Real.Abstract.Inverse) gives
--
--   arcsin = f⁻¹  (total by clamping to [ - 1 , 1 ]),
--   arccos x = π/2 - arcsin x.
--
-- Laws:  arcsin-∈,  sin-arcsin  (on [ - 1 , 1 ]),  arcsin-sin  (on
-- [ - π/2 , π/2 ]),  congruence, monotonicity, uniform continuity on
-- [ - 1 , 1 ],  arcsin 0 = 0,  arcsin (- x) = - arcsin x,  arcsin 1 = π/2;
-- for arccos:  range [ 0 , π ],  cos-arccos,  arccos-cos (on [ 0 , π ]),
-- antitone, uniformly continuous, arccos 1 = 0, arccos 0 = π/2.
-- The derivatives are in Trig.Arc.Derivative.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Arc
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
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Derivative.Inverse F L using (strictly-increasing-mono)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing; strict-<; reflect-<; mono; injective; module Inverse)
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Pi.Interval T using (two)
open import Data.Real.Abstract.Trig.Pi T using (module Pis)
open import Data.Real.Abstract.Trig.Arc.Base T using (module Sins)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Arcs (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#) where

  open Pis arch C cos2
  open Sins arch C cos2

  private
    0<π/2 : 0# < π/2
    0<π/2 = <-trans 0<1 1<π/2

    l≤u : (- π/2) ≤ π/2
    l≤u = ≤-trans { - π/2} {0#} {π/2} (≤-trans { - π/2} { - 0#} {0#} (-‿anti-≤ (<⇒≤ 0<π/2)) (≤-reflexive -0≈0)) (<⇒≤ 0<π/2)

    module I = Inverse arch C l≤u sin-strictly-increasing

    neg∈ : ∀ {c x} → x ∈[ - c , c ] → (- x) ∈[ - c , c ]
    neg∈ {c} {x} (mk∈ lo hi) = mk∈ (-‿anti-≤ hi) (≤-respʳ-≈ (-‿involutive c) (-‿anti-≤ lo))

    π/2∈′ : π/2 ∈[ - π/2 , π/2 ]
    π/2∈′ = mk∈ l≤u ≤-refl

  -- the endpoints
  sin-neg-π/2 : sin (- π/2) ≈ (- 1#)
  sin-neg-π/2 = trans (sin-neg π/2) (-‿cong sin-π/2)

  arcsin : A → A
  arcsin = I.f⁻¹

  arcsin-∈ : ∀ x → arcsin x ∈[ - π/2 , π/2 ]
  arcsin-∈ = I.f⁻¹-∈

  sin-arcsin : ∀ {x} → x ∈[ - 1# , 1# ] → sin (arcsin x) ≈ x
  sin-arcsin (mk∈ lo hi) = I.f∘f⁻¹ (≤-respˡ-≈ (sym sin-neg-π/2) lo) (≤-respʳ-≈ (sym sin-π/2) hi)

  arcsin-sin : ∀ {x} → x ∈[ - π/2 , π/2 ] → arcsin (sin x) ≈ x
  arcsin-sin = I.f⁻¹∘f

  arcsin-cong : ∀ {x y} → x ≈ y → arcsin x ≈ arcsin y
  arcsin-cong = I.f⁻¹-cong

  -- arcsin is strictly increasing on [ - 1 , 1 ]
  arcsin-S : IsStrictlyIncreasing (- 1#) 1# arcsin
  arcsin-S = strictly-increasing-mono (≤-reflexive sin-neg-π/2) (≤-reflexive (sym sin-π/2)) I.f⁻¹-strictly-increasing

  arcsin-mono-≤ : ∀ {x y} → x ∈[ - 1# , 1# ] → y ∈[ - 1# , 1# ] → x ≤ y → arcsin x ≤ arcsin y
  arcsin-mono-≤ = mono arch arcsin-S

  arcsin-mono-< : ∀ {x y} → x ∈[ - 1# , 1# ] → y ∈[ - 1# , 1# ] → x < y → arcsin x < arcsin y
  arcsin-mono-< x∈ y∈ x<y = strict-< arch arcsin-S y∈ x∈ x<y

  arcsin-reflects-< : ∀ {x y} → x ∈[ - 1# , 1# ] → y ∈[ - 1# , 1# ] → arcsin x < arcsin y → x < y
  arcsin-reflects-< x∈ y∈ p = reflect-< arch arcsin-S y∈ x∈ p

  arcsin-uc : IsUniformlyContinuous (- 1#) 1# arcsin
  arcsin-uc = IsStrictlyIncreasing.uc arcsin-S

  arcsin-0 : arcsin 0# ≈ 0#
  arcsin-0 = trans (arcsin-cong (sym sin-0)) (arcsin-sin (mk∈ (≤-trans { - π/2} { - 0#} {0#} (-‿anti-≤ (<⇒≤ 0<π/2)) (≤-reflexive -0≈0)) (<⇒≤ 0<π/2)))

  arcsin-neg : ∀ {x} → x ∈[ - 1# , 1# ] → arcsin (- x) ≈ (- arcsin x)
  arcsin-neg {x} x∈ =
    injective arch sin-strictly-increasing (arcsin-∈ (- x)) (neg∈ (arcsin-∈ x))
      (trans (sin-arcsin (neg∈ x∈)) (sym (trans (sin-neg (arcsin x)) (-‿cong (sin-arcsin x∈)))))

  arcsin-1 : arcsin 1# ≈ π/2
  arcsin-1 = trans (arcsin-cong (sym sin-π/2)) (arcsin-sin π/2∈′)

  arcsin--1 : arcsin (- 1#) ≈ (- π/2)
  arcsin--1 = trans (arcsin-cong (sym sin-neg-π/2)) (arcsin-sin (neg∈ π/2∈′))

  ----------------------------------------------------------------------
  -- arccos

  arccos : A → A
  arccos x = π/2 - arcsin x

  arccos-∈ : ∀ x → arccos x ∈[ 0# , π ]
  arccos-∈ x = mk∈ (≤⇒0≤- (_∈[_,_].hi (arcsin-∈ x)))
                   (+-mono-≤ˡ π/2 (≤-trans { - arcsin x} { - (- π/2)} {π/2}
                       (-‿anti-≤ (_∈[_,_].lo (arcsin-∈ x))) (≤-reflexive (-‿involutive π/2))))

  cos-arccos : ∀ {x} → x ∈[ - 1# , 1# ] → cos (arccos x) ≈ x
  cos-arccos {x} x∈ = trans (cos-π/2- (arcsin x)) (sin-arcsin x∈)

  arccos-cos : ∀ {x} → x ∈[ 0# , π ] → arccos (cos x) ≈ x
  arccos-cos {x} (mk∈ lo hi) =
    trans (+-cong refl (-‿cong (trans (arcsin-cong (sym (sin-π/2- x))) (arcsin-sin w∈))))
          (solve 2 (λ z x → z :- (z :- x) := x) refl π/2 x)
    where
    w∈ : (π/2 - x) ∈[ - π/2 , π/2 ]
    w∈ = mk∈ (≤-trans { - π/2} {π/2 - π} {π/2 - x}
                (≤-reflexive (sym (solve 1 (λ z → z :- (z :+ z) := :- z) refl π/2)))
                (+-mono-≤ˡ π/2 (-‿anti-≤ hi)))
             (≤-trans {π/2 - x} {π/2 + 0#} {π/2}
                (+-mono-≤ˡ π/2 (≤-trans { - x} { - 0#} {0#} (-‿anti-≤ lo) (≤-reflexive -0≈0)))
                (≤-reflexive (+-identityʳ π/2)))

  arccos-cong : ∀ {x y} → x ≈ y → arccos x ≈ arccos y
  arccos-cong p = +-cong refl (-‿cong (arcsin-cong p))

  arccos-anti-≤ : ∀ {x y} → x ∈[ - 1# , 1# ] → y ∈[ - 1# , 1# ] → x ≤ y → arccos y ≤ arccos x
  arccos-anti-≤ x∈ y∈ x≤y = +-mono-≤ˡ π/2 (-‿anti-≤ (arcsin-mono-≤ x∈ y∈ x≤y))

  arccos-uc : IsUniformlyContinuous (- 1#) 1# arccos
  arccos-uc = record
    { ω   = IsUniformlyContinuous.ω arcsin-uc
    ; est = λ n x y x∈ y∈ h →
        ≤-respˡ-≈ (sym (trans (∣∣-cong (solve 3 (λ z a b → (z :- a) :- (z :- b) := :- (a :- b)) refl π/2 (arcsin x) (arcsin y)))
                              (∣-x∣≈∣x∣ (arcsin x - arcsin y))))
          (IsUniformlyContinuous.est arcsin-uc n x y x∈ y∈ h)
    }

  arccos-1 : arccos 1# ≈ 0#
  arccos-1 = trans (+-cong refl (-‿cong arcsin-1)) (-‿inverseʳ π/2)

  arccos--1 : arccos (- 1#) ≈ π
  arccos--1 = trans (+-cong refl (-‿cong arcsin--1)) (+-cong refl (-‿involutive π/2))

  arccos-0 : arccos 0# ≈ π/2
  arccos-0 = trans (+-cong refl (-‿cong arcsin-0)) (trans (+-cong refl -0≈0) (+-identityʳ π/2))
