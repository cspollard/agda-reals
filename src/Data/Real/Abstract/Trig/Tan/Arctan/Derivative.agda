{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- arctan is uniformly continuous and  arctan′ = 1 / (1 + x²)  on every
-- [ a , b ]  (PLAN.md M17e), over an IsTrig with  cos 2 < 0.
--
-- Both are the inverse rule of Derivative.Inverse applied to
-- g = arctan (Tan.Arctan) and  f = tanW  on  [ - cut N , cut N ],  where N
-- bounds ∣ a ∣ + ∣ b ∣ (so ∣ x ∣ ≤ N on [ a , b ]):  tanW is strictly increasing
-- there with derivative  1 + tanW²  ≥ 1 = 1/[1+ 0 ]  (Tan.Derivative);  arctan
-- maps [ a , b ] into the window (arctan-in-window) and  tanW (arctan x) ≈ x
-- (fT-arctan).  As for log′, arctan′ is stated by specification,
--
--   g′ x * (1# + x * x) ≈ 1#   on [ a , b ]   (so g′ = 1 / (1 + x²)),
--
-- because the quotient is not formed.  The uniform continuity is inverse-uc,
-- on every [ a , b ] (a global Lipschitz bound would need the derivative
-- estimate across all of ℝ, which this interval calculus does not state).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Tan.Arctan.Derivative
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (bound-ℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsDerivative)
open import Data.Real.Abstract.Derivative.Inverse F L using (inverse-uc; inverse-derivative)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing)
open import Data.Real.Abstract.Trig.Pi.Interval T using (two; e0≈1)
open import Data.Real.Abstract.Trig.Pi T using (module Pis)
open import Data.Real.Abstract.Trig.Tan.Derivative T using (module Tans)
open import Data.Real.Abstract.Trig.Tan.Arctan T using (module Arctans)
open IsTrig T

module ArctanDerivatives (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#) where

  open Pis arch C cos2
  open Tans arch C cos2
  open Arctans arch C cos2

  -- ∣ x ∣ ≤ N for every x in [ a , b ]
  cover : ∀ a b → Σ[ N ∈ ℕ ] (∀ x → x ∈[ a , b ] → ∣ x ∣ ≤ fromℕ N)
  cover a b = proj₁ nb , bd
    where
    nb : Σ[ N ∈ ℕ ] ((∣ a ∣ + ∣ b ∣) ≤ fromℕ N)
    nb = bound-ℕ arch (∣ a ∣ + ∣ b ∣)

    ∣a∣≤ : ∣ a ∣ ≤ (∣ a ∣ + ∣ b ∣)
    ∣a∣≤ = ≤-respˡ-≈ (+-identityʳ ∣ a ∣) (+-mono-≤ˡ ∣ a ∣ (0≤∣x∣ b))

    ∣b∣≤ : ∣ b ∣ ≤ (∣ a ∣ + ∣ b ∣)
    ∣b∣≤ = ≤-respˡ-≈ (+-identityˡ ∣ b ∣) (+-mono-≤ ∣ b ∣ (0≤∣x∣ a))

    bd : ∀ x → x ∈[ a , b ] → ∣ x ∣ ≤ fromℕ (proj₁ nb)
    bd x (mk∈ lo hi) = ∣∣≤-intro
      (≤-trans {x} {b} {fromℕ (proj₁ nb)} hi (≤-trans {b} {∣ b ∣} {fromℕ (proj₁ nb)} (x≤∣x∣ b)
         (≤-trans {∣ b ∣} {∣ a ∣ + ∣ b ∣} {fromℕ (proj₁ nb)} ∣b∣≤ (proj₂ nb))))
      (≤-trans { - x} { - a} {fromℕ (proj₁ nb)} (-‿anti-≤ lo)
         (≤-trans { - a} {∣ a ∣} {fromℕ (proj₁ nb)} (∣∣≤-upper {a} {∣ a ∣} ≤-refl)
            (≤-trans {∣ a ∣} {∣ a ∣ + ∣ b ∣} {fromℕ (proj₁ nb)} ∣a∣≤ (proj₂ nb))))

  private
    N : A → A → ℕ
    N a b = proj₁ (cover a b)

    S : ∀ n → IsStrictlyIncreasing (- cut n) (cut n) (fT n)
    S n = tanW-strictly-increasing (0<cut n) (cut<π/2 n)

    gmaps : ∀ {a b} y → y ∈[ a , b ] → arctan y ∈[ - cut (N a b) , cut (N a b) ]
    gmaps {a} {b} y y∈ = arctan-in-window {y} {N a b} (proj₂ (cover a b) y y∈)

    ginv : ∀ {a b} y → y ∈[ a , b ] → fT (N a b) (arctan y) ≈ y
    ginv {a} {b} y y∈ = fT-arctan {y} {N a b} (proj₂ (cover a b) y y∈)

  arctan-uc : ∀ a b → IsUniformlyContinuous a b arctan
  arctan-uc a b = inverse-uc arch {l = - cut (N a b)} {u = cut (N a b)} {c = a} {d = b} {f = fT (N a b)} {g = arctan}
                    (S (N a b)) (gmaps {a} {b}) (ginv {a} {b})

  arctan-derivative : ∀ a b (g′ : A → A) → (∀ x → x ∈[ a , b ] → (g′ x * (1# + (x * x))) ≈ 1#) →
                      IsDerivative a b arctan g′
  arctan-derivative a b g′ spec =
    inverse-derivative arch {l = - cut (N a b)} {u = cut (N a b)} {c = a} {d = b} {f = fT (N a b)}
      {f′ = λ x → 1# + (fT (N a b) x * fT (N a b) x)} {g = arctan} {g′ = g′}
      (S (N a b)) (tanW-derivative (0<cut (N a b)) (cut<π/2 (N a b))) 0 lb (gmaps {a} {b}) (ginv {a} {b}) spec′
    where
    lb : ∀ x → x ∈[ - cut (N a b) , cut (N a b) ] → 1/[1+ 0 ] ≤ (1# + (fT (N a b) x * fT (N a b) x))
    lb x _ = ≤-trans {1/[1+ 0 ]} {1# + 0#} {1# + (fT (N a b) x * fT (N a b) x)}
               (≤-reflexive (trans e0≈1 (sym (+-identityʳ 1#))))
               (+-mono-≤ˡ 1# (square-nonneg (fT (N a b) x)))

    spec′ : ∀ y → y ∈[ a , b ] → (g′ y * (1# + (fT (N a b) (arctan y) * fT (N a b) (arctan y)))) ≈ 1#
    spec′ y y∈ = trans (*-cong refl (+-cong refl (*-cong (ginv {a} {b} y y∈) (ginv {a} {b} y y∈)))) (spec y y∈)
