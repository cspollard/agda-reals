{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cosine and sine on [ 1 , 2 ] (PLAN.md M17d), over an Archimedean field,
-- abstractly from IsTrig and the single numerical hypothesis cos 2 < 0
-- (which the series model proves in Trig.Series.Bounds):
--
--   0 < cos 1                  from  1 - x² / 2 ≤ cos x  (so  cos 1 ≥ 1/2)
--   1/2 ≤ sin 1                from  cos 2 = 1 - 2 sin² 1 < 0
--   1/4 ≤ sin x  on [ 1 , 2 ]  from  sin (t + 1) = sin t cos 1 + cos t sin 1  (t = x - 1 ∈ [ 0 , 1 ]),
--                              sin t ≥ t - t² ≥ 0, cos t ≥ 1/2, cos 1 ≥ 0, sin 1 ≥ 1/2
--   0 ≤ sin x  on [ 0 , 2 ]    from  sin x = 2 sin (x / 2) cos (x / 2)
--   - cos is strictly increasing on [ 1 , 2 ]
--                              by Derivative.Increasing: (- cos)′ = sin ≥ 1/4 there
--
-- Nothing here needs completeness.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Pi.Interval
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Function.Bundles using (module Equivalence)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]≤1; 1/[1+]-half)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsDerivative)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-neg)
open import Data.Real.Abstract.Derivative.Increasing F L using (derivative⇒strictly-increasing)
open import Data.Real.Abstract.Derivative.Trig T using (cos-derivative)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing)
open import Data.Real.Abstract.Root.Power F L using (1/[1+]-mul)
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Lipschitz T
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

-- the half, the numeral 2, the interval [ 1 , 2 ]
q : A
q = 1/[1+ 1 ]

two : A
two = 1# + 1#

1<2 : 1# < two
1<2 = <-respˡ-≈ (+-identityʳ 1#) (+-mono-<ˡ 1# 0<1)

e0≈1 : 1/[1+ 0 ] ≈ 1#
e0≈1 = trans (sym (*-identityˡ 1/[1+ 0 ])) (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

q+q≈1 : (q + q) ≈ 1#
q+q≈1 = trans (1/[1+]-half 0) e0≈1

two*q≈1 : (two * q) ≈ 1#
two*q≈1 = trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1)

0≤q : 0# ≤ q
0≤q = 0≤1/[1+] 1

0<q : 0# < q
0<q = 0<1/[1+] 1

-- x = x / 2 + x / 2
half+half : ∀ x → ((x * q) + (x * q)) ≈ x
half+half x = trans (solve 2 (λ x q → x :* q :+ x :* q := x :* (q :+ q)) refl x q)
                    (trans (*-cong refl q+q≈1) (*-identityʳ x))

-- 0 ≤ t ≤ 1 gives 0 ≤ sin t
sin-nonneg-small : ∀ {t} → 0# ≤ t → t ≤ 1# → 0# ≤ sin t
sin-nonneg-small {t} 0≤t t≤1 = begin
  0#
    ≈˘⟨ -‿inverseʳ t ⟩
  t - t
    ≤⟨ +-mono-≤ˡ t (-‿anti-≤ tt≤t) ⟩
  t - (t * t)
    ≤⟨ +-mono-≤ˡ t lo ⟩
  t + (sin t - t)
    ≈⟨ solve 2 (λ t s → t :+ (s :- t) := s) refl t (sin t) ⟩
  sin t
    ∎
  where
  h : ∣ t ∣ ≤ 1#
  h = ∣∣≤-intro t≤1 (≤-trans { - t} {0#} {1#} (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤t)) (<⇒≤ 0<1))

  tt≤t : (t * t) ≤ t
  tt≤t = ≤-respʳ-≈ (*-identityʳ t) (*-mono-≤ˡ 0≤t t≤1)

  lo : (- (t * t)) ≤ (sin t - t)
  lo = ≤-respʳ-≈ (-‿involutive (sin t - t)) (-‿anti-≤ (∣∣≤-upper (sin-small t h)))

module Facts (arch : IsArchimedean) (cos2 : cos two < 0#) where

  -- 1/2 ≤ cos t for 0 ≤ t ≤ 1
  cos-half : ∀ {t} → 0# ≤ t → t ≤ 1# → q ≤ cos t
  cos-half {t} 0≤t t≤1 = begin
    q
      ≈˘⟨ trans (+-cong (sym q+q≈1) refl) (solve 1 (λ q → (q :+ q) :- q := q) refl q) ⟩
    1# - q
      ≈˘⟨ +-cong refl (-‿cong (*-identityˡ q)) ⟩
    1# - (1# * q)
      ≤⟨ +-mono-≤ˡ 1# (-‿anti-≤ (*-mono-≤-nonneg 0≤q tt≤1)) ⟩
    1# - ((t * t) * q)
      ≤⟨ cos-lower arch t ⟩
    cos t
      ∎
    where
    tt≤1 : (t * t) ≤ 1#
    tt≤1 = ≤-trans {t * t} {t} {1#} (≤-respʳ-≈ (*-identityʳ t) (*-mono-≤ˡ 0≤t t≤1)) t≤1

  q≤cos1 : q ≤ cos 1#
  q≤cos1 = cos-half (<⇒≤ 0<1) ≤-refl

  0<cos1 : 0# < cos 1#
  0<cos1 = <-≤-trans {0#} {q} {cos 1#} 0<q q≤cos1

  q≤sin1 : q ≤ sin 1#
  q≤sin1 s<q = asym 1<s+s (<-respʳ-≈ q+q≈1 (+-mono-<-≤ s<q (<⇒≤ s<q)))
    where
    s : A
    s = sin 1#

    0≤s : 0# ≤ s
    0≤s = sin-nonneg-small (<⇒≤ 0<1) ≤-refl

    s≤1 : s ≤ 1#
    s≤1 = ∣∣≤-lower (∣sin∣≤1 1#)

    ss≤s : (s * s) ≤ s
    ss≤s = ≤-respʳ-≈ (*-identityʳ s) (*-mono-≤ˡ 0≤s s≤1)

    1<ss : 1# < ((s * s) + (s * s))
    1<ss = Equivalence.from x<y⇔x-y<0 (<-respˡ-≈ (cos-double-sin 1#) cos2)

    1<s+s : 1# < (s + s)
    1<s+s = <-≤-trans {1#} {(s * s) + (s * s)} {s + s} 1<ss (+-mono-≤-≤ ss≤s ss≤s)

  -- sin ≥ 1/4 on [ 1 , 2 ]
  sin-low : ∀ {x} → x ∈[ 1# , two ] → 1/[1+ 3 ] ≤ sin x
  sin-low {x} (mk∈ lo hi) = begin
    1/[1+ 3 ]
      ≈⟨ 1/[1+]-mul 1 1 ⟩
    q * q
      ≈˘⟨ +-identityˡ (q * q) ⟩
    0# + (q * q)
      ≤⟨ +-mono-≤-≤ (0≤*0≤ (sin-nonneg-small 0≤t t≤1) (<⇒≤ 0<cos1)) qq≤ ⟩
    (sin t * cos 1#) + (cos t * sin 1#)
      ≈˘⟨ sin-+ t 1# ⟩
    sin (t + 1#)
      ≈⟨ sin-cong (x-y+y≈x x 1#) ⟩
    sin x
      ∎
    where
    t : A
    t = x - 1#

    0≤t : 0# ≤ t
    0≤t = ≤⇒0≤- lo

    t≤1 : t ≤ 1#
    t≤1 = 0≤-⇒≤ {t} {1#} (≤-respʳ-≈ (solve 1 (λ x → (con (+ 1) :+ con (+ 1)) :- x := con (+ 1) :- (x :- con (+ 1))) refl x) (≤⇒0≤- hi))

    0≤ct : 0# ≤ cos t
    0≤ct = ≤-trans {0#} {q} {cos t} 0≤q (cos-half 0≤t t≤1)

    qq≤ : (q * q) ≤ (cos t * sin 1#)
    qq≤ = ≤-trans {q * q} {cos t * q} {cos t * sin 1#}
            (*-mono-≤-nonneg 0≤q (cos-half 0≤t t≤1))
            (*-mono-≤ˡ 0≤ct q≤sin1)

  -- sin ≥ 0 on [ 0 , 2 ]
  sin-nonneg : ∀ {x} → 0# ≤ x → x ≤ two → 0# ≤ sin x
  sin-nonneg {x} 0≤x x≤2 = ≤-respʳ-≈ (trans (sym (sin-double h)) (sin-cong (half+half x)))
                             (0≤+0≤ (0≤*0≤ 0≤s 0≤c) (0≤*0≤ 0≤s 0≤c))
    where
    h : A
    h = x * q

    0≤h : 0# ≤ h
    0≤h = 0≤*0≤ 0≤x 0≤q

    h≤1 : h ≤ 1#
    h≤1 = ≤-respʳ-≈ two*q≈1 (*-mono-≤-nonneg 0≤q x≤2)

    0≤s : 0# ≤ sin h
    0≤s = sin-nonneg-small 0≤h h≤1

    0≤c : 0# ≤ cos h
    0≤c = ≤-trans {0#} {q} {cos h} 0≤q (cos-half 0≤h h≤1)

  -- - cos is strictly increasing on [ 1 , 2 ]
  -cos-increasing : IsStrictlyIncreasing 1# two (λ x → - cos x)
  -cos-increasing = derivative⇒strictly-increasing arch D 3 lb 1<2 (λ eq → -‿cong (cos-cong eq))
    where
    D : IsDerivative 1# two (λ x → - cos x) (λ x → - (- sin x))
    D = derivative-neg (cos-derivative arch 1# two)

    lb : ∀ x → x ∈[ 1# , two ] → 1/[1+ 3 ] ≤ (- (- sin x))
    lb x x∈ = ≤-respʳ-≈ (sym (-‿involutive (sin x))) (sin-low x∈)
