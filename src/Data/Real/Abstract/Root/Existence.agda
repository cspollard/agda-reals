{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Existence of square roots and n-th roots (PLAN.md M15b), over an
-- Archimedean Cauchy-complete ordered Heyting field with a
-- pseudo-ordered lattice, from the exact intermediate value theorem of
-- Data.Real.Abstract.Inverse (Bishop–Bridges, ch. 2 §4):
--
--   pow-strictly-increasing  t ↦ t ^ suc m  is strictly increasing on
--                            [ 0 , b ] for every 0 ≤ b: it is uniformly
--                            continuous (Root.Power), with modulus of strict
--                            increase  n ↦ pw (suc m) n  (from
--                            y ^ suc m - x ^ suc m ≥ (y - x) y ^ m ≥ gap ^ suc m)
--   sq-strictly-increasing   the same for t ↦ t * t
--   root-pt                  for every x, the root of  x ⊔ 0  on
--                            [ 0 , 1 + (x ⊔ 0) ]
--
-- The interval depends on x, so there is no single inverse function: each
-- value is one application of exact-ivt on its own interval, and the
-- laws (congruence, clamping) follow from uniqueness of nonnegative roots
-- (Root.Power.unique-root), which makes the choice of interval irrelevant.
--
--   module Roots arch C    root n, isRoot n : IsRoot n (root n),
--                          √_ = root 1 and isSqrt : IsSqrt √_
--   root-exists, sqrt-exists  the Σ forms
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Root.Existence
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing; exact-ivt)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub)
open IsPseudoOrderedLattice L using (⊔-cong; x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Root.Structures F L
open import Data.Real.Abstract.Root.Power F L
open import Data.Real.Abstract.Root.Properties F L using (0≤⊔0; ⊔0-id; ^2≈*; IsRoot⇒IsSqrt)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring CR) using (^-congˡ)

------------------------------------------------------------------------
-- Strict increase of powers

pow-strictly-increasing : IsArchimedean → ∀ {b} → 0# ≤ b → ∀ m →
                          IsStrictlyIncreasing 0# b (λ t → t ^ suc m)
pow-strictly-increasing arch 0≤b m = record
  { cong   = λ {x} {y} e → ^-congˡ (suc m) e
  ; uc     = pow-uc arch 0≤b m
  ; ν      = pw (suc m)
  ; strict = λ n x y x∈ y∈ h →
      pow-gap m n {x} {y}
        (mk∈ (_∈[_,_].lo x∈) (0≤-⇒≤ (≤-trans {0#} {1/[1+ n ]} {y - x} (<⇒≤ (0<1/[1+] n)) h))) h
  }

-- transport along a pointwise equality
strictly-increasing-resp : ∀ {l u f g} → (∀ x → f x ≈ g x) →
                           IsStrictlyIncreasing l u f → IsStrictlyIncreasing l u g
strictly-increasing-resp {f = f} {g} e S = record
  { cong   = λ {x} {y} p → trans (sym (e x)) (trans (S′.cong p) (e y))
  ; uc     = record
      { ω   = U.ω
      ; est = λ n x y x∈ y∈ h → ∣∣≤-resp-≈ (+-cong (e x) (-‿cong (e y))) (U.est n x y x∈ y∈ h)
      }
  ; ν      = S′.ν
  ; strict = λ n x y x∈ y∈ h → ≤-respʳ-≈ (+-cong (e y) (-‿cong (e x))) (S′.strict n x y x∈ y∈ h)
  }
  where
  module S′ = IsStrictlyIncreasing S
  module U = IsUniformlyContinuous S′.uc

sq-strictly-increasing : IsArchimedean → ∀ {b} → 0# ≤ b →
                         IsStrictlyIncreasing 0# b (λ t → t * t)
sq-strictly-increasing arch 0≤b = strictly-increasing-resp ^2≈* (pow-strictly-increasing arch 0≤b 1)

------------------------------------------------------------------------
-- The root of the positive part, on [ 0 , 1 + (x ⊔ 0) ]

module _ (arch : IsArchimedean) (C : IsCauchyComplete) where

  root-pt : ∀ n x → Σ[ t ∈ A ] (t ∈[ 0# , 1# + (x ⊔ 0#) ] × ((t ^ suc n) ≈ (x ⊔ 0#)))
  root-pt n x = exact-ivt arch (pow-strictly-increasing arch 0≤b n) C 0≤b fl≤c c≤fu
    where
    b : A
    b = 1# + (x ⊔ 0#)

    0≤b : 0# ≤ b
    0≤b = 0≤+0≤ (<⇒≤ 0<1) (0≤⊔0 x)

    1≤b : 1# ≤ b
    1≤b = ≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (0≤⊔0 x))

    fl≤c : ((0# ^ suc n)) ≤ (x ⊔ 0#)
    fl≤c = ≤-respˡ-≈ (sym (zeroˡ (0# ^ n))) (0≤⊔0 x)

    p≤b : (x ⊔ 0#) ≤ b
    p≤b = ≤-respˡ-≈ (+-identityˡ (x ⊔ 0#)) (+-mono-≤ (x ⊔ 0#) (<⇒≤ 0<1))

    b≤bⁿ : b ≤ (b ^ suc n)
    b≤bⁿ = ≤-respˡ-≈ (*-identityʳ b) (*-mono-≤ˡ 0≤b (^-1≤ n 1≤b))

    c≤fu : (x ⊔ 0#) ≤ (b ^ suc n)
    c≤fu = ≤-trans {x ⊔ 0#} {b} {b ^ suc n} p≤b b≤bⁿ

  module Roots where

    root : ℕ → A → A
    root n x = proj₁ (root-pt n x)

    isRoot : ∀ n → IsRoot n (root n)
    isRoot n = record
      { root-cong   = λ {x} {y} e → unique-root n (nonneg x) (nonneg y)
                         (trans (spec x) (trans (⊔-cong e refl) (sym (spec y))))
      ; root-nonneg = nonneg
      ; root-pow    = λ {x} 0≤x → trans (spec x) (⊔0-id 0≤x)
      ; root-clamp  = λ x → unique-root n (nonneg x) (nonneg (x ⊔ 0#))
                         (trans (spec x) (sym (trans (spec (x ⊔ 0#)) (⊔0-id (0≤⊔0 x)))))
      }
      where
      nonneg : ∀ x → 0# ≤ root n x
      nonneg x = _∈[_,_].lo (proj₁ (proj₂ (root-pt n x)))

      spec : ∀ x → (root n x ^ suc n) ≈ (x ⊔ 0#)
      spec x = proj₂ (proj₂ (root-pt n x))

    √_ : A → A
    √_ = root 1

    isSqrt : IsSqrt √_
    isSqrt = IsRoot⇒IsSqrt (isRoot 1)

  root-exists : ∀ n → Σ (A → A) (IsRoot n)
  root-exists n = Roots.root n , Roots.isRoot n

  sqrt-exists : Σ (A → A) IsSqrt
  sqrt-exists = Roots.√_ , Roots.isSqrt
