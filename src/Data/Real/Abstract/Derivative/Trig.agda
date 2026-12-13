{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- sin′ = cos and cos′ = - sin on every compact interval [ l , u ], for any
-- IsTrig (PLAN.md M17c), with no hypothesis beyond the structure.  With
-- h = y - x,
--
--   sin y - sin x - cos x * h = sin x * (cos h - 1) + cos x * (sin h - h),
--   cos y - cos x - (- sin x) * h = cos x * (cos h - 1) - sin x * (sin h - h).
--
-- The small-angle bounds give  ∣ cos h - 1 ∣ ≤ h * h ≤ 1/[1+ n ] * ∣ h ∣  and
-- the same for  sin h - h  whenever  ∣ h ∣ ≤ 1/[1+ n ]  (modulus ω n = n), so
-- both remainders are small (Derivative.Small) with the factors sin x and
-- cos x bounded by 1.  The Archimedean hypothesis is part of the planned
-- signature but is not used.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Derivative.Trig
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]≤1)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Small F L
open import Data.Real.Abstract.Trig.Properties T using (∣sin∣≤1; ∣cos∣≤1)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

private
  -- a function bounded by h * h on ∣ h ∣ ≤ 1 is small in h = y - x
  small-sq : ∀ {l u} (g : A → A) → (∀ h → ∣ h ∣ ≤ 1# → ∣ g h ∣ ≤ (h * h)) →
             IsSmall l u (λ x y → g (y - x))
  small-sq g bd = record { ω = λ n → n ; est = est }
    where
    est : ∀ n x y → _ → _ → ∣ x - y ∣ ≤ 1/[1+ n ] → ∣ g (y - x) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y _ _ h = begin
      ∣ g (y - x) ∣
        ≤⟨ bd (y - x) (≤-trans {∣ y - x ∣} {1/[1+ n ]} {1#} hd (1/[1+]≤1 n)) ⟩
      (y - x) * (y - x)
        ≤⟨ ≤-trans {(y - x) * (y - x)} {∣ (y - x) * (y - x) ∣} {∣ y - x ∣ * ∣ y - x ∣}
             (x≤∣x∣ _) (∣*∣≤ {y - x} {y - x} {∣ y - x ∣} {∣ y - x ∣} ≤-refl ≤-refl) ⟩
      ∣ y - x ∣ * ∣ y - x ∣
        ≤⟨ *-mono-≤-nonneg (0≤∣x∣ (y - x)) hd ⟩
      1/[1+ n ] * ∣ y - x ∣
        ∎
      where
      hd : ∣ y - x ∣ ≤ 1/[1+ n ]
      hd = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) h

  S-cos : ∀ {l u} → IsSmall l u (λ x y → cos (y - x) - 1#)
  S-cos = small-sq (λ h → cos h - 1#) cos-small

  S-sin : ∀ {l u} → IsSmall l u (λ x y → sin (y - x) - (y - x))
  S-sin = small-sq (λ h → sin h - h) sin-small

  ≤1 : ∀ {t} → ∣ t ∣ ≤ 1# → ∣ t ∣ ≤ fromℕ 1
  ≤1 = λ p → ≤-respʳ-≈ (sym (+-identityʳ 1#)) p

  sin-y : ∀ x y → sin y ≈ ((sin x * cos (y - x)) + (cos x * sin (y - x)))
  sin-y x y = trans (sin-cong (solve 2 (λ x y → y := x :+ (y :- x)) refl x y)) (sin-+ x (y - x))

  cos-y : ∀ x y → cos y ≈ ((cos x * cos (y - x)) - (sin x * sin (y - x)))
  cos-y x y = trans (cos-cong (solve 2 (λ x y → y := x :+ (y :- x)) refl x y)) (cos-+ x (y - x))

sin-derivative : IsArchimedean → ∀ l u → IsDerivative l u sin cos
sin-derivative arch l u = small⇒derivative (small-≈ eq
  (small-+ (small-* {k = λ x _ → sin x} 1 (λ x _ _ _ → ≤1 (∣sin∣≤1 x)) S-cos)
           (small-* {k = λ x _ → cos x} 1 (λ x _ _ _ → ≤1 (∣cos∣≤1 x)) S-sin)))
  where
  eq : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] →
       ((sin x * (cos (y - x) - 1#)) + (cos x * (sin (y - x) - (y - x)))) ≈ remainder sin cos x y
  eq x y _ _ = trans
      (solve 5 (λ sx cx c s d → sx :* (c :- con (+ 1)) :+ cx :* (s :- d)
                    := ((sx :* c :+ cx :* s) :- sx) :- cx :* d) refl
           (sin x) (cos x) (cos (y - x)) (sin (y - x)) (y - x))
      (sym (+-cong (+-cong (sin-y x y) refl) refl))

cos-derivative : IsArchimedean → ∀ l u → IsDerivative l u cos (λ x → - sin x)
cos-derivative arch l u = small⇒derivative (small-≈ eq
  (small-+ (small-* {k = λ x _ → cos x} 1 (λ x _ _ _ → ≤1 (∣cos∣≤1 x)) S-cos)
           (small-neg (small-* {k = λ x _ → sin x} 1 (λ x _ _ _ → ≤1 (∣sin∣≤1 x)) S-sin))))
  where
  eq : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] →
       ((cos x * (cos (y - x) - 1#)) + (- (sin x * (sin (y - x) - (y - x))))) ≈ remainder cos (λ x → - sin x) x y
  eq x y _ _ = trans
      (solve 5 (λ sx cx c s d → cx :* (c :- con (+ 1)) :+ :- (sx :* (s :- d))
                    := ((cx :* c :- sx :* s) :- cx) :- (:- sx) :* d) refl
           (sin x) (cos x) (cos (y - x)) (sin (y - x)) (y - x))
      (sym (+-cong (+-cong (cos-y x y) refl) refl))
