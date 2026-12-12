{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The absolute value  ∣ x ∣ = x ⊔ (- x)  of an ordered Heyting field with
-- a pseudo-ordered lattice (Bridges–Vîță, Techniques of Constructive
-- Analysis, §2.1–2.2), and the estimates about it that the analysis
-- needs, all phrased as bounds  ∣ x ∣ ≤ c  (that is, ¬ c < x ⊔ - x):
--
--   ∣ x ∣ ≤ c  ⇔  - c ≤ x ≤ c
--   0 ≤ ∣ x ∣,   ∣ - x ∣ ≈ ∣ x ∣,   ∣ x - y ∣ ≈ ∣ y - x ∣
--   ∣ x ∣ ≤ a → ∣ y ∣ ≤ b → ∣ x + y ∣ ≤ a + b    (triangle inequality)
--   ∣ x ∣ ≤ a → ∣ y ∣ ≤ b → ∣ x * y ∣ ≤ a * b
--   ∣ x * y ∣ ≈ ∣ x ∣ * ∣ y ∣
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Field.Abs
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; ⊔-<-split; ⊔-cong)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊔-comm)
open import Data.Real.Abstract.Field.Lattice F L using (⊔-*-distribʳ-nonneg)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

infix 9 ∣_∣

∣_∣ : A → A
∣ x ∣ = x ⊔ (- x)

∣∣-cong : ∀ {x y} → x ≈ y → ∣ x ∣ ≈ ∣ y ∣
∣∣-cong p = ⊔-cong p (-‿cong p)

x≤∣x∣ : ∀ x → x ≤ ∣ x ∣
x≤∣x∣ x = x≤x⊔y x (- x)

-x≤∣x∣ : ∀ x → (- x) ≤ ∣ x ∣
-x≤∣x∣ x = y≤x⊔y x (- x)

∣∣≤-intro : ∀ {x c} → x ≤ c → (- x) ≤ c → ∣ x ∣ ≤ c
∣∣≤-intro = ⊔-lub

∣∣≤-lower : ∀ {x c} → ∣ x ∣ ≤ c → x ≤ c
∣∣≤-lower {x} {c} h = ≤-trans {x} {∣ x ∣} {c} (x≤∣x∣ x) h

∣∣≤-upper : ∀ {x c} → ∣ x ∣ ≤ c → (- x) ≤ c
∣∣≤-upper {x} {c} h = ≤-trans { - x} {∣ x ∣} {c} (-x≤∣x∣ x) h

∣∣≤⇔ : ∀ {x c} → ∣ x ∣ ≤ c ⇔ ((- c) ≤ x × x ≤ c)
∣∣≤⇔ {x} {c} = mk⇔
  (λ h → ≤-respʳ-≈ (-‿involutive x) (-‿anti-≤ (∣∣≤-upper h)) , ∣∣≤-lower h)
  (λ { (p , q) → ∣∣≤-intro q (≤-respʳ-≈ (-‿involutive c) (-‿anti-≤ p)) })

0≤∣x∣ : ∀ x → 0# ≤ ∣ x ∣
0≤∣x∣ x h = asym (<0⇒0<- x<0) -x<0
  where
  x<0 : x < 0#
  x<0 = ≤-<-trans {x} {∣ x ∣} {0#} (x≤∣x∣ x) h

  -x<0 : (- x) < 0#
  -x<0 = ≤-<-trans { - x} {∣ x ∣} {0#} (-x≤∣x∣ x) h

0≤bound : ∀ {x c} → ∣ x ∣ ≤ c → 0# ≤ c
0≤bound {x} {c} h = ≤-trans {0#} {∣ x ∣} {c} (0≤∣x∣ x) h

∣-x∣≈∣x∣ : ∀ x → ∣ - x ∣ ≈ ∣ x ∣
∣-x∣≈∣x∣ x = trans (⊔-comm (- x) (- (- x))) (⊔-cong (-‿involutive x) refl)

∣x-y∣≈∣y-x∣ : ∀ x y → ∣ x - y ∣ ≈ ∣ y - x ∣
∣x-y∣≈∣y-x∣ x y = trans (∣∣-cong e) (∣-x∣≈∣x∣ (y - x))
  where
  e : (x - y) ≈ (- (y - x))
  e = solve 2 (λ x y → x :- y := :- (y :- x)) refl x y

-0≈0 : (- 0#) ≈ 0#
-0≈0 = trans (sym (+-identityʳ (- 0#))) (-‿inverseˡ 0#)

-- ∣ c ∣ ≤ c for c ≥ 0
∣∣≤-nonneg : ∀ {c} → 0# ≤ c → ∣ c ∣ ≤ c
∣∣≤-nonneg {c} 0≤c = ∣∣≤-intro ≤-refl (≤-trans { - c} {0#} {c} -c≤0 0≤c)
  where
  -c≤0 : (- c) ≤ 0#
  -c≤0 = ≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤c)

0<∣x∣⇒#0 : ∀ {x} → 0# < ∣ x ∣ → x # 0#
0<∣x∣⇒#0 {x} p = [ 0<⇒#0 , (λ q → <0⇒#0 (<-respˡ-≈ (-‿involutive x) (<-respʳ-≈ -0≈0 (-‿anti-< q)))) ]′ (⊔-<-split p)

∣∣≤-mono : ∀ {x c d} → ∣ x ∣ ≤ c → c ≤ d → ∣ x ∣ ≤ d
∣∣≤-mono {x} {c} {d} p q = ≤-trans {∣ x ∣} {c} {d} p q

∣∣≤-resp-≈ : ∀ {x y c} → x ≈ y → ∣ x ∣ ≤ c → ∣ y ∣ ≤ c
∣∣≤-resp-≈ x≈y h = ≤-respˡ-≈ (∣∣-cong x≈y) h

∣+∣≤ : ∀ {x y a b} → ∣ x ∣ ≤ a → ∣ y ∣ ≤ b → ∣ x + y ∣ ≤ (a + b)
∣+∣≤ {x} {y} {a} {b} px py = ∣∣≤-intro up lo
  where
  up : (x + y) ≤ (a + b)
  up = +-mono-≤-≤ (∣∣≤-lower px) (∣∣≤-lower py)

  e : ((- x) + (- y)) ≈ (- (x + y))
  e = solve 2 (λ x y → :- x :+ :- y := :- (x :+ y)) refl x y

  lo : (- (x + y)) ≤ (a + b)
  lo = ≤-respˡ-≈ e (+-mono-≤-≤ (∣∣≤-upper px) (∣∣≤-upper py))

∣-∣≤ : ∀ {x y a b} → ∣ x ∣ ≤ a → ∣ y ∣ ≤ b → ∣ x - y ∣ ≤ (a + b)
∣-∣≤ {x} {y} px py = ∣+∣≤ px (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ y)) py)

≤⇒0≤- : ∀ {x y} → x ≤ y → 0# ≤ (y - x)
≤⇒0≤- {x} {y} x≤y h = x≤y (Equivalence.from x<y⇔x-y<0 h)

0≤-⇒≤ : ∀ {x y} → 0# ≤ (y - x) → x ≤ y
0≤-⇒≤ {x} {y} h y<x = h (Equivalence.to (x<y⇔x-y<0 {y} {x}) y<x)

0≤*0≤ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
0≤*0≤ {x} {y} 0≤x 0≤y = ≤-respˡ-≈ (zeroˡ y) (*-mono-≤-nonneg 0≤y 0≤x)

*-mono-≤ˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
*-mono-≤ˡ {x} {y} {c} 0≤c x≤y =
  ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c x≤y))

private
  half-nonneg : ∀ {w} → 0# ≤ (w + w) → 0# ≤ w
  half-nonneg {w} h w<0 = h (<-respʳ-≈ (+-identityˡ 0#) (+-mono-<-≤ w<0 (<⇒≤ w<0)))

  prod-≤ : ∀ {x y a b} → x ≤ a → (- x) ≤ a → y ≤ b → (- y) ≤ b → (x * y) ≤ (a * b)
  prod-≤ {x} {y} {a} {b} xa -xa yb -yb =
    0≤-⇒≤ (half-nonneg (≤-respʳ-≈ e (0≤+0≤ (0≤*0≤ 0≤a-x 0≤b+y) (0≤*0≤ 0≤a+x 0≤b-y))))
    where
    0≤a-x : 0# ≤ (a - x)
    0≤a-x = ≤⇒0≤- xa

    0≤a+x : 0# ≤ (a + x)
    0≤a+x = ≤-respʳ-≈ (solve 2 (λ a x → a :- :- x := a :+ x) refl a x) (≤⇒0≤- -xa)

    0≤b-y : 0# ≤ (b - y)
    0≤b-y = ≤⇒0≤- yb

    0≤b+y : 0# ≤ (b + y)
    0≤b+y = ≤-respʳ-≈ (solve 2 (λ b y → b :- :- y := b :+ y) refl b y) (≤⇒0≤- -yb)

    e : (((a - x) * (b + y)) + ((a + x) * (b - y))) ≈ (((a * b) - (x * y)) + ((a * b) - (x * y)))
    e = solve 4 (λ a b x y → (a :- x) :* (b :+ y) :+ (a :+ x) :* (b :- y) := (a :* b :- x :* y) :+ (a :* b :- x :* y)) refl a b x y

∣*∣≤ : ∀ {x y a b} → ∣ x ∣ ≤ a → ∣ y ∣ ≤ b → ∣ x * y ∣ ≤ (a * b)
∣*∣≤ {x} {y} {a} {b} px py = ∣∣≤-intro up lo
  where
  up : (x * y) ≤ (a * b)
  up = prod-≤ (∣∣≤-lower px) (∣∣≤-upper px) (∣∣≤-lower py) (∣∣≤-upper py)

  e : ((- x) * y) ≈ (- (x * y))
  e = solve 2 (λ x y → :- x :* y := :- (x :* y)) refl x y

  lo : (- (x * y)) ≤ (a * b)
  lo = ≤-respˡ-≈ e (prod-≤ (∣∣≤-upper px) (≤-respˡ-≈ (sym (-‿involutive x)) (∣∣≤-lower px))
                           (∣∣≤-lower py) (∣∣≤-upper py))

∣x+y∣≤∣x∣+∣y∣ : ∀ x y → ∣ x + y ∣ ≤ (∣ x ∣ + ∣ y ∣)
∣x+y∣≤∣x∣+∣y∣ x y = ∣+∣≤ ≤-refl ≤-refl

-- c * ∣ y ∣ ≈ ∣ c * y ∣ for c ≥ 0
nonneg-*∣∣ : ∀ {c} → 0# ≤ c → ∀ y → (c * ∣ y ∣) ≈ ∣ c * y ∣
nonneg-*∣∣ {c} 0≤c y = trans (*-comm c ∣ y ∣)
  (trans (⊔-*-distribʳ-nonneg 0≤c y (- y)) (⊔-cong (*-comm y c) e))
  where
  e : ((- y) * c) ≈ (- (c * y))
  e = solve 2 (λ c y → :- y :* c := :- (c :* y)) refl c y

∣x*y∣≈∣x∣*∣y∣ : ∀ x y → ∣ x * y ∣ ≈ (∣ x ∣ * ∣ y ∣)
∣x*y∣≈∣x∣*∣y∣ x y = ≤-antisym ge le
  where
  -- ¬ ∣ x ∣ * ∣ y ∣ < ∣ x * y ∣
  ge : ¬ ((∣ x ∣ * ∣ y ∣) < ∣ x * y ∣)
  ge = ∣*∣≤ {x} {y} {∣ x ∣} {∣ y ∣} ≤-refl ≤-refl

  -- ¬ ∣ x * y ∣ < ∣ x ∣ * ∣ y ∣
  le : ¬ (∣ x * y ∣ < (∣ x ∣ * ∣ y ∣))
  le p = [ case₁ , case₂ ]′ (⊔-<-split p′)
    where
    p′ : ∣ x * y ∣ < ((x * ∣ y ∣) ⊔ ((- x) * ∣ y ∣))
    p′ = <-respʳ-≈ (⊔-*-distribʳ-nonneg (0≤∣x∣ y) x (- x)) p

    -- ∣ x * y ∣ < x * ∣ y ∣  forces 0 < x, and then x * ∣ y ∣ ≈ ∣ x * y ∣
    case₁ : ∣ x * y ∣ < (x * ∣ y ∣) → ⊥
    case₁ q = irrefl refl (<-respʳ-≈ (nonneg-*∣∣ (<⇒≤ 0<x) y) q)
      where
      0<x : 0# < x
      0<x = 0<*⇒0<ˡ (≤-<-trans {0#} {∣ x * y ∣} {x * ∣ y ∣} (0≤∣x∣ (x * y)) q) (0≤∣x∣ y)

    case₂ : ∣ x * y ∣ < ((- x) * ∣ y ∣) → ⊥
    case₂ q = irrefl refl (<-respʳ-≈ (trans (nonneg-*∣∣ (<⇒≤ 0<-x) y) f) q)
      where
      0<-x : 0# < (- x)
      0<-x = 0<*⇒0<ˡ (≤-<-trans {0#} {∣ x * y ∣} {(- x) * ∣ y ∣} (0≤∣x∣ (x * y)) q) (0≤∣x∣ y)

      f : ∣ (- x) * y ∣ ≈ ∣ x * y ∣
      f = trans (∣∣-cong (solve 2 (λ x y → :- x :* y := :- (x :* y)) refl x y)) (∣-x∣≈∣x∣ (x * y))
