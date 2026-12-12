{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The pointwise max and min of Bishop reals are the least upper and
-- greatest lower bounds for _≤_; the algebraic laws hold pointwise.
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Lattice where

open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (sym; subst)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
open import Data.Real.Bishop.Properties.Order using (≤-trans)
import Data.Real.Rational as Q

------------------------------------------------------------------------
-- Bounds

x≤x⊔y : ∀ x y → x ≤ x ⊔ y
x≤x⊔y x y = mk≤ λ n →
  Q.≤⇒neg-1/[1+]≤ {x [ 1 ·⁺ n ]} {x [ 1 ·⁺ n ] ℚ.⊔ y [ 1 ·⁺ n ]} (ℚ.p≤p⊔q (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])) n

y≤x⊔y : ∀ x y → y ≤ x ⊔ y
y≤x⊔y x y = mk≤ λ n →
  Q.≤⇒neg-1/[1+]≤ {y [ 1 ·⁺ n ]} {x [ 1 ·⁺ n ] ℚ.⊔ y [ 1 ·⁺ n ]} (ℚ.p≤q⊔p (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])) n

x⊓y≤x : ∀ x y → x ⊓ y ≤ x
x⊓y≤x x y = mk≤ λ n →
  Q.≤⇒neg-1/[1+]≤ {x [ 1 ·⁺ n ] ℚ.⊓ y [ 1 ·⁺ n ]} {x [ 1 ·⁺ n ]} (ℚ.p⊓q≤p (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])) n

x⊓y≤y : ∀ x y → x ⊓ y ≤ y
x⊓y≤y x y = mk≤ λ n →
  Q.≤⇒neg-1/[1+]≤ {x [ 1 ·⁺ n ] ℚ.⊓ y [ 1 ·⁺ n ]} {y [ 1 ·⁺ n ]} (ℚ.p⊓q≤q (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])) n

-- At each index the max (min) is one of its arguments.
⊔-lub : ∀ {x y z} → x ≤ z → y ≤ z → x ⊔ y ≤ z
⊔-lub {x} {y} {z} (mk≤ h) (mk≤ h′) = mk≤ λ n → go n (ℚ.⊔-sel (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ]))
  where
  P : ℕ → ℚ → Set
  P n a = ℚ.- 1/[1+ n ] ℚ.≤ z [ 1 ·⁺ n ] ℚ.- a
  go : ∀ n → _ → P n (x [ 1 ·⁺ n ] ℚ.⊔ y [ 1 ·⁺ n ])
  go n (inj₁ eq) = subst (P n) (sym eq) (h n)
  go n (inj₂ eq) = subst (P n) (sym eq) (h′ n)

⊓-glb : ∀ {x y z} → z ≤ x → z ≤ y → z ≤ x ⊓ y
⊓-glb {x} {y} {z} (mk≤ h) (mk≤ h′) = mk≤ λ n → go n (ℚ.⊓-sel (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ]))
  where
  P : ℕ → ℚ → Set
  P n a = ℚ.- 1/[1+ n ] ℚ.≤ a ℚ.- z [ 1 ·⁺ n ]
  go : ∀ n → _ → P n (x [ 1 ·⁺ n ] ℚ.⊓ y [ 1 ·⁺ n ])
  go n (inj₁ eq) = subst (P n) (sym eq) (h n)
  go n (inj₂ eq) = subst (P n) (sym eq) (h′ n)

⊔-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → x ⊔ u ≤ y ⊔ v
⊔-mono-≤ {x} {y} {u} {v} x≤y u≤v = ⊔-lub {x} {u} {y ⊔ v}
  (≤-trans {x} {y} {y ⊔ v} x≤y (x≤x⊔y y v)) (≤-trans {u} {v} {y ⊔ v} u≤v (y≤x⊔y y v))

⊓-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → x ⊓ u ≤ y ⊓ v
⊓-mono-≤ {x} {y} {u} {v} x≤y u≤v = ⊓-glb {y} {v} {x ⊓ u}
  (≤-trans {x ⊓ u} {x} {y} (x⊓y≤x x u) x≤y) (≤-trans {x ⊓ u} {u} {v} (x⊓y≤y x u) u≤v)

x⊓y≤x⊔y : ∀ x y → x ⊓ y ≤ x ⊔ y
x⊓y≤x⊔y x y = ≤-trans {x ⊓ y} {x} {x ⊔ y} (x⊓y≤x x y) (x≤x⊔y x y)

------------------------------------------------------------------------
-- Algebraic laws (pointwise)

⊔-comm : ∀ x y → x ⊔ y ≃ y ⊔ x
⊔-comm x y = pointwise-≃ {x ⊔ y} {y ⊔ x} λ n → ℚ.⊔-comm (x [ n ]) (y [ n ])

⊓-comm : ∀ x y → x ⊓ y ≃ y ⊓ x
⊓-comm x y = pointwise-≃ {x ⊓ y} {y ⊓ x} λ n → ℚ.⊓-comm (x [ n ]) (y [ n ])

⊔-assoc : ∀ x y z → (x ⊔ y) ⊔ z ≃ x ⊔ (y ⊔ z)
⊔-assoc x y z = pointwise-≃ {(x ⊔ y) ⊔ z} {x ⊔ (y ⊔ z)} λ n → ℚ.⊔-assoc (x [ n ]) (y [ n ]) (z [ n ])

⊓-assoc : ∀ x y z → (x ⊓ y) ⊓ z ≃ x ⊓ (y ⊓ z)
⊓-assoc x y z = pointwise-≃ {(x ⊓ y) ⊓ z} {x ⊓ (y ⊓ z)} λ n → ℚ.⊓-assoc (x [ n ]) (y [ n ]) (z [ n ])

⊔-idem : ∀ x → x ⊔ x ≃ x
⊔-idem x = pointwise-≃ {x ⊔ x} {x} λ n → ℚ.⊔-idem (x [ n ])

⊓-idem : ∀ x → x ⊓ x ≃ x
⊓-idem x = pointwise-≃ {x ⊓ x} {x} λ n → ℚ.⊓-idem (x [ n ])

⊔-absorbs-⊓ : ∀ x y → x ⊔ (x ⊓ y) ≃ x
⊔-absorbs-⊓ x y = pointwise-≃ {x ⊔ (x ⊓ y)} {x} λ n → ℚ.⊔-absorbs-⊓ (x [ n ]) (y [ n ])

⊓-absorbs-⊔ : ∀ x y → x ⊓ (x ⊔ y) ≃ x
⊓-absorbs-⊔ x y = pointwise-≃ {x ⊓ (x ⊔ y)} {x} λ n → ℚ.⊓-absorbs-⊔ (x [ n ]) (y [ n ])

------------------------------------------------------------------------
-- Constructive lub/glb: z < x ⊔ y splits, since at each index the max
-- is one of its arguments.

⊔-<-split : ∀ {x y z} → z < x ⊔ y → z < x ⊎ z < y
⊔-<-split {x} {y} {z} (mk< n b) = go (ℚ.⊔-sel (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ]))
  where
  P : ℚ → Set
  P a = 1/[1+ n ] ℚ.< a ℚ.- z [ 1 ·⁺ n ]
  go : _ → z < x ⊎ z < y
  go (inj₁ eq) = inj₁ (mk< n (subst P eq b))
  go (inj₂ eq) = inj₂ (mk< n (subst P eq b))

⊓-<-split : ∀ {x y z} → x ⊓ y < z → x < z ⊎ y < z
⊓-<-split {x} {y} {z} (mk< n b) = go (ℚ.⊓-sel (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ]))
  where
  P : ℚ → Set
  P a = 1/[1+ n ] ℚ.< z [ 1 ·⁺ n ] ℚ.- a
  go : _ → x < z ⊎ y < z
  go (inj₁ eq) = inj₁ (mk< n (subst P eq b))
  go (inj₂ eq) = inj₂ (mk< n (subst P eq b))
