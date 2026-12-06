{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Compatibility of the order on Bishop reals with addition and
-- multiplication: monotonicity and cancellation laws.
--
-- The laws for _≤_ follow from those for _<_, since x ≤ y is ¬ (y < x)
-- (≤⇔≯). Products of nonnegatives are nonnegative because a factor of a
-- positive product is apart from zero (positive-*⇒awayFromZeroˡ).
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Monotone where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
open import Data.Real.Bishop.Properties.Ring
open import Data.Real.Bishop.Properties.Order
open import Algebra.Properties.Ring (CommutativeRing.ring +-*-commutativeRing)
  using (-‿distribˡ-*; -‿distribʳ-*)

------------------------------------------------------------------------
-- Addition

+-monoʳ-< : ∀ z {x y} → x < y → z + x < z + y
+-monoʳ-< z {x} {y} x<y = <-respˡ-≃ {x + z} {z + x} {z + y} (+-comm x z)
  (<-respʳ-≃ {x + z} {y + z} {z + y} (+-comm y z) (+-monoˡ-< z {x} {y} x<y))

+-mono-< : ∀ {x y u v} → x < y → u < v → x + u < y + v
+-mono-< {x} {y} {u} {v} x<y u<v =
  <-trans {x + u} {y + u} {y + v} (+-monoˡ-< u {x} {y} x<y) (+-monoʳ-< y {u} {v} u<v)

+-cancelʳ-< : ∀ z {x y} → x + z < y + z → x < y
+-cancelʳ-< z {x} {y} lt = <-respˡ-≃ {(x + z) - z} {x} {y} (add-sub x z)
  (<-respʳ-≃ {(x + z) - z} {(y + z) - z} {y} (add-sub y z) (+-monoˡ-< (- z) {x + z} {y + z} lt))

+-cancelˡ-< : ∀ z {x y} → z + x < z + y → x < y
+-cancelˡ-< z {x} {y} lt = +-cancelʳ-< z {x} {y}
  (<-respˡ-≃ {z + x} {x + z} {y + z} (+-comm z x) (<-respʳ-≃ {z + x} {z + y} {y + z} (+-comm z y) lt))

+-monoˡ-≤ : ∀ z {x y} → x ≤ y → x + z ≤ y + z
+-monoˡ-≤ z {x} {y} x≤y = ≯⇒≤ {x + z} {y + z} λ lt → ≤⇒≯ {x} {y} x≤y (+-cancelʳ-< z {y} {x} lt)

+-monoʳ-≤ : ∀ z {x y} → x ≤ y → z + x ≤ z + y
+-monoʳ-≤ z {x} {y} x≤y = ≯⇒≤ {z + x} {z + y} λ lt → ≤⇒≯ {x} {y} x≤y (+-cancelˡ-< z {y} {x} lt)

+-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v
+-mono-≤ {x} {y} {u} {v} x≤y u≤v =
  ≤-trans {x + u} {y + u} {y + v} (+-monoˡ-≤ u {x} {y} x≤y) (+-monoʳ-≤ y {u} {v} u≤v)

+-cancelʳ-≤ : ∀ z {x y} → x + z ≤ y + z → x ≤ y
+-cancelʳ-≤ z {x} {y} h = ≯⇒≤ {x} {y} λ y<x → ≤⇒≯ {x + z} {y + z} h (+-monoˡ-< z {y} {x} y<x)

+-cancelˡ-≤ : ∀ z {x y} → z + x ≤ z + y → x ≤ y
+-cancelˡ-≤ z {x} {y} h = ≯⇒≤ {x} {y} λ y<x → ≤⇒≯ {z + x} {z + y} h (+-monoʳ-< z {y} {x} y<x)

------------------------------------------------------------------------
-- Differences

<⇒0<- : ∀ {x y} → x < y → 0ℝ < y - x
<⇒0<- {x} {y} x<y = positive⇒0< {y - x} (<⇒positive {x} {y} x<y)

0<-⇒< : ∀ {x y} → 0ℝ < y - x → x < y
0<-⇒< {x} {y} h = positive⇒< {x} {y} (0<⇒positive {y - x} h)

≤⇒0≤- : ∀ {x y} → x ≤ y → 0ℝ ≤ y - x
≤⇒0≤- {x} {y} x≤y = ≯⇒≤ {0ℝ} {y - x} λ lt → ≤⇒≯ {x} {y} x≤y
  (<-respˡ-≃ {(y - x) + x} {y} {x} (sub-add y x)
    (<-respʳ-≃ {(y - x) + x} {0ℝ + x} {x} (+-identityˡ x) (+-monoˡ-< x {y - x} {0ℝ} lt)))

0≤-⇒≤ : ∀ {x y} → 0ℝ ≤ y - x → x ≤ y
0≤-⇒≤ {x} {y} h = ≯⇒≤ {x} {y} λ y<x → ≤⇒≯ {0ℝ} {y - x} h
  (<-respʳ-≃ {y - x} {x - x} {0ℝ} (-‿inverseʳ x) (+-monoˡ-< (- x) {y} {x} y<x))

------------------------------------------------------------------------
-- Multiplication

positive-*⇒awayFromZeroʳ : ∀ w z → Positive (w * z) → AwayFromZero z
positive-*⇒awayFromZeroʳ w z p = positive-*⇒awayFromZeroˡ z w (0<⇒positive {z * w}
  (<-respʳ-≃ {0ℝ} {w * z} {z * w} (*-comm w z) (positive⇒0< {w * z} p)))

-- z (y - x) ≃ z y - z x, stated with our _-_ (stdlib's x[y-z]≈xy-xz
-- uses the ring's own _-_, and converting between the two is slow).
*-sub-distribˡ : ∀ z y x → z * (y - x) ≃ z * y - z * x
*-sub-distribˡ z y x = ≃-trans {z * (y - x)} {z * y + z * (- x)} {z * y - z * x}
  (*-distribˡ-+ z y (- x))
  (+-cong {z * y} {z * y} {z * (- x)} { - (z * x)} (≃-refl {z * y}) (≃-sym { - (z * x)} {z * (- x)} (-‿distribʳ-* z x)))

*-monoˡ-<-pos : ∀ z {x y} → 0ℝ < z → x < y → z * x < z * y
*-monoˡ-<-pos z {x} {y} 0<z x<y = 0<-⇒< {z * x} {z * y}
  (<-respʳ-≃ {0ℝ} {z * (y - x)} {z * y - z * x} (*-sub-distribˡ z y x)
    (0<-* {z} {y - x} 0<z (<⇒0<- {x} {y} x<y)))

*-monoʳ-<-pos : ∀ z {x y} → 0ℝ < z → x < y → x * z < y * z
*-monoʳ-<-pos z {x} {y} 0<z x<y = <-respˡ-≃ {z * x} {x * z} {y * z} (*-comm z x)
  (<-respʳ-≃ {z * x} {z * y} {y * z} (*-comm z y) (*-monoˡ-<-pos z {x} {y} 0<z x<y))

-- If x y < 0 then 0 < (- x) y, so - x and y are apart from 0; every
-- combination of signs contradicts 0 ≤ x, 0 ≤ y or x y < 0.
0≤-* : ∀ {x y} → 0ℝ ≤ x → 0ℝ ≤ y → 0ℝ ≤ x * y
0≤-* {x} {y} 0≤x 0≤y = ≯⇒≤ {0ℝ} {x * y} λ xy<0 → signs xy<0
  (awayFromZero⇒#0 { - x} (positive-*⇒awayFromZeroˡ (- x) y (P xy<0)))
  (awayFromZero⇒#0 {y} (positive-*⇒awayFromZeroʳ (- x) y (P xy<0)))
  where
  P : x * y < 0ℝ → Positive (- x * y)
  P xy<0 = 0<⇒positive { - x * y}
    (<-respʳ-≃ {0ℝ} { - (x * y)} { - x * y} (-‿distribˡ-* x y) (neg-<0 {x * y} xy<0))
  signs : x * y < 0ℝ → - x # 0ℝ → y # 0ℝ → _
  signs xy<0 _            (inj₁ y<0) = ≤⇒≯ {0ℝ} {y} 0≤y y<0
  signs xy<0 (inj₂ 0<-x) (inj₂ 0<y) = ≤⇒≯ {0ℝ} {x} 0≤x (neg-0<⇒<0 {x} 0<-x)
  signs xy<0 (inj₁ -x<0) (inj₂ 0<y) =
    <-asym {x * y} {0ℝ} xy<0 (0<-* {x} {y} (neg-<0⇒0< {x} -x<0) 0<y)

*-monoˡ-≤-nonNeg : ∀ z {x y} → 0ℝ ≤ z → x ≤ y → z * x ≤ z * y
*-monoˡ-≤-nonNeg z {x} {y} 0≤z x≤y = 0≤-⇒≤ {z * x} {z * y}
  (≤-respʳ-≃ {0ℝ} {z * (y - x)} {z * y - z * x} (*-sub-distribˡ z y x)
    (0≤-* {z} {y - x} 0≤z (≤⇒0≤- {x} {y} x≤y)))

*-monoʳ-≤-nonNeg : ∀ z {x y} → 0ℝ ≤ z → x ≤ y → x * z ≤ y * z
*-monoʳ-≤-nonNeg z {x} {y} 0≤z x≤y = ≤-respˡ-≃ {z * x} {x * z} {y * z} (*-comm z x)
  (≤-respʳ-≃ {z * x} {z * y} {y * z} (*-comm z y) (*-monoˡ-≤-nonNeg z {x} {y} 0≤z x≤y))

*-mono-≤-nonNeg : ∀ {x y u v} → 0ℝ ≤ x → 0ℝ ≤ u → x ≤ y → u ≤ v → x * u ≤ y * v
*-mono-≤-nonNeg {x} {y} {u} {v} 0≤x 0≤u x≤y u≤v = ≤-trans {x * u} {y * u} {y * v}
  (*-monoʳ-≤-nonNeg u {x} {y} 0≤u x≤y)
  (*-monoˡ-≤-nonNeg y {u} {v} (≤-trans {0ℝ} {x} {y} 0≤x x≤y) u≤v)

*-mono-<-pos : ∀ {x y u v} → 0ℝ < x → 0ℝ < u → x < y → u < v → x * u < y * v
*-mono-<-pos {x} {y} {u} {v} 0<x 0<u x<y u<v = <-trans {x * u} {y * u} {y * v}
  (*-monoʳ-<-pos u {x} {y} 0<u x<y)
  (*-monoˡ-<-pos y {u} {v} (<-trans {0ℝ} {x} {y} 0<x x<y) u<v)
