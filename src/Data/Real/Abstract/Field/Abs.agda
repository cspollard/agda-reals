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
--
-- and, at the end, distances and clamping:
--
--   convex     a convex combination of two ε-bounded values is ε-bounded
--   ∣x-t⊓u∣≤   clamping t to u ≥ x keeps it as close to x
--   0≤⇒∣x∣≈x   a nonnegative value is its own absolute value
--   ≈0⇒∣∣≤     a value equal to 0 is within any c ≥ 0
--   [y-x]²≈∣x-y∣²   the square of a difference through ∣_∣
--   ∣x⊓u-y⊓u∣≤  clamping both values to u keeps them as close
--   ∣x⊔u-y⊔u∣≤  likewise from below
--   ∣x-clamp∣≤  clamping t into [l, u] ∋ x keeps it as close to x
--   ∣-∣-tri     the triangle inequality for distances
--   #0⇒0<∣x∣    x # 0 ⇒ 0 < ∣ x ∣
--   ≤-shift, ≤-shift⁻¹   ∣ x − y ∣ ≤ c ⇒ x ≤ y + c, and x ≤ y + c ⇒ x − y ≤ c
--   ∣x-y∣≤⇐    x ≤ y + c and y ≤ x + c ⇒ ∣ x − y ∣ ≤ c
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
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y; ⊔-<-split; ⊔-cong)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊔-comm; x≤y⇒x⊓y≈x; y≤x⇒x⊓y≈y; x≤y⇒x⊔y≈y; y≤x⇒x⊔y≈x)
open import Data.Real.Abstract.Order.Properties using (≤⊎>-¬¬; ¬¬-≤)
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

------------------------------------------------------------------------
-- Distances and clamping

convex : ∀ {ρ p q ε} → 0# ≤ ρ → ρ ≤ 1# → ∣ p ∣ ≤ ε → ∣ q ∣ ≤ ε →
         ∣ ((1# - ρ) * p) + (ρ * q) ∣ ≤ ε
convex {ρ} {p} {q} {ε} 0≤ρ ρ≤1 p≤ q≤ =
  ≤-respʳ-≈ (solve 2 (λ ρ ε → (con (+ 1) :- ρ) :* ε :+ ρ :* ε := ε) refl ρ ε)
    (∣+∣≤ (∣*∣≤ (∣∣≤-nonneg (≤⇒0≤- ρ≤1)) p≤) (∣*∣≤ (∣∣≤-nonneg 0≤ρ) q≤))

∣x-t⊓u∣≤ : ∀ {x t u c} → x ≤ u → ∣ x - t ∣ ≤ c → ∣ x - (t ⊓ u) ∣ ≤ c
∣x-t⊓u∣≤ {x} {t} {u} {c} x≤u xt≤ = ¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder t u) clamp
  where
  neg : ∀ y → (y - x) ≈ (- (x - y))
  neg y = solve 2 (λ x y → y :- x := :- (x :- y)) refl x y

  clamp : t ≤ u ⊎ u < t → ∣ x - (t ⊓ u) ∣ ≤ c
  clamp (inj₁ t≤u) = ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (x≤y⇒x⊓y≈x t≤u)))) xt≤
  clamp (inj₂ u<t) =
    ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (y≤x⇒x⊓y≈y (<⇒≤ u<t)))))
      (∣∣≤-intro (≤-trans (≤⇒-≤0 x≤u) (0≤bound xt≤))
                 (≤-trans (≤-respˡ-≈ (neg u) (≤-respʳ-≈ (neg t) (+-mono-≤ (- x) (<⇒≤ u<t))))
                          (∣∣≤-upper xt≤)))

0≤⇒∣x∣≈x : ∀ {x} → 0# ≤ x → ∣ x ∣ ≈ x
0≤⇒∣x∣≈x 0≤x = ≤-antisym′ (∣∣≤-nonneg 0≤x) (x≤∣x∣ _)

≈0⇒∣∣≤ : ∀ {x c} → x ≈ 0# → 0# ≤ c → ∣ x ∣ ≤ c
≈0⇒∣∣≤ x≈0 0≤c = ≤-trans (≤-respˡ-≈ (∣∣-cong (sym x≈0)) (∣∣≤-nonneg ≤-refl)) 0≤c

[y-x]²≈∣x-y∣² : ∀ x y → ((y - x) * (y - x)) ≈ (∣ x - y ∣ * ∣ x - y ∣)
[y-x]²≈∣x-y∣² x y =
  trans (sym (0≤⇒∣x∣≈x (square-nonneg (y - x))))
  (trans (∣x*y∣≈∣x∣*∣y∣ (y - x) (y - x))
         (*-cong (∣x-y∣≈∣y-x∣ y x) (∣x-y∣≈∣y-x∣ y x)))

∣x⊓u-y⊓u∣≤ : ∀ {x y u c} → ∣ x - y ∣ ≤ c → ∣ (x ⊓ u) - (y ⊓ u) ∣ ≤ c
∣x⊓u-y⊓u∣≤ {x} {y} {u} {c} xy≤ = ¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder x u) caseₓ
  where
  caseₓ : x ≤ u ⊎ u < x → ∣ (x ⊓ u) - (y ⊓ u) ∣ ≤ c
  caseₓ (inj₁ x≤u) = ∣∣≤-resp-≈ (+-cong (sym (x≤y⇒x⊓y≈x x≤u)) refl) (∣x-t⊓u∣≤ x≤u xy≤)
  caseₓ (inj₂ u<x) = ∣∣≤-resp-≈ (+-cong (sym (y≤x⇒x⊓y≈y (<⇒≤ u<x))) refl) (¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder y u) caseᵧ)
    where
    caseᵧ : y ≤ u ⊎ u < y → ∣ u - (y ⊓ u) ∣ ≤ c
    caseᵧ (inj₁ y≤u) = ∣x-t⊓u∣≤ ≤-refl
      (∣∣≤-intro (≤-trans (+-mono-≤ (- y) (<⇒≤ u<x)) (∣∣≤-lower xy≤))
                 (≤-trans (≤-respˡ-≈ (solve 2 (λ u y → y :- u := :- (u :- y)) refl u y) (≤⇒-≤0 y≤u))
                          (0≤bound xy≤)))
    caseᵧ (inj₂ u<y) =
      ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (y≤x⇒x⊓y≈y (<⇒≤ u<y)))) (-‿inverseʳ u)) (0≤bound xy≤)

∣x⊔u-y⊔u∣≤ : ∀ {x y u c} → ∣ x - y ∣ ≤ c → ∣ (x ⊔ u) - (y ⊔ u) ∣ ≤ c
∣x⊔u-y⊔u∣≤ {x} {y} {u} {c} xy≤ = ¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder x u) caseₓ
  where
  neg : ∀ a b → (b - a) ≈ (- (a - b))
  neg a b = solve 2 (λ a b → b :- a := :- (a :- b)) refl a b

  0≤c = 0≤bound xy≤

  caseₓ : x ≤ u ⊎ u < x → ∣ (x ⊔ u) - (y ⊔ u) ∣ ≤ c
  caseₓ (inj₁ x≤u) = ∣∣≤-resp-≈ (+-cong (sym (x≤y⇒x⊔y≈y x≤u)) refl) (¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder y u) caseᵧ)
    where
    caseᵧ : y ≤ u ⊎ u < y → ∣ u - (y ⊔ u) ∣ ≤ c
    caseᵧ (inj₁ y≤u) =
      ≈0⇒∣∣≤ (trans (+-cong refl (-‿cong (x≤y⇒x⊔y≈y y≤u))) (-‿inverseʳ u)) 0≤c
    caseᵧ (inj₂ u<y) =
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (y≤x⇒x⊔y≈x (<⇒≤ u<y)))))
        (∣∣≤-intro (≤-trans (≤⇒-≤0 (<⇒≤ u<y)) 0≤c)
                   (≤-respˡ-≈ (neg u y)
                     (≤-trans (+-mono-≤ˡ y (-‿anti-≤ x≤u)) (≤-respˡ-≈ (sym (neg x y)) (∣∣≤-upper xy≤)))))
  caseₓ (inj₂ u<x) = ∣∣≤-resp-≈ (+-cong (sym (y≤x⇒x⊔y≈x (<⇒≤ u<x))) refl) (¬¬-≤ isPseudoOrder (≤⊎>-¬¬ isPseudoOrder y u) caseᵧ)
    where
    caseᵧ : y ≤ u ⊎ u < y → ∣ x - (y ⊔ u) ∣ ≤ c
    caseᵧ (inj₁ y≤u) =
      ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (x≤y⇒x⊔y≈y y≤u))))
        (∣∣≤-intro (≤-trans (+-mono-≤ˡ x (-‿anti-≤ y≤u)) (∣∣≤-lower xy≤))
                   (≤-respˡ-≈ (neg x u) (≤-trans (≤⇒-≤0 (<⇒≤ u<x)) 0≤c)))
    caseᵧ (inj₂ u<y) = ∣∣≤-resp-≈ (+-cong refl (-‿cong (sym (y≤x⇒x⊔y≈x (<⇒≤ u<y))))) xy≤

∣x-clamp∣≤ : ∀ {x t l u c} → l ≤ x → x ≤ u → ∣ x - t ∣ ≤ c → ∣ x - ((t ⊔ l) ⊓ u) ∣ ≤ c
∣x-clamp∣≤ l≤x x≤u xt≤ = ∣x-t⊓u∣≤ x≤u (∣∣≤-resp-≈ (+-cong (y≤x⇒x⊔y≈x l≤x) refl) (∣x⊔u-y⊔u∣≤ xt≤))

∣-∣-tri : ∀ {x y z a b} → ∣ x - y ∣ ≤ a → ∣ y - z ∣ ≤ b → ∣ x - z ∣ ≤ (a + b)
∣-∣-tri {x} {y} {z} xy≤ yz≤ =
  ∣∣≤-resp-≈ (solve 3 (λ x y z → (x :- y) :+ (y :- z) := x :- z) refl x y z) (∣+∣≤ xy≤ yz≤)

#0⇒0<∣x∣ : ∀ {x} → x # 0# → 0# < ∣ x ∣
#0⇒0<∣x∣ {x} x#0 = [ neg , pos ]′ (Equivalence.to (#⇔<⊎> {x} {0#}) x#0)
  where
  pos : 0# < x → 0# < ∣ x ∣
  pos 0<x = <-≤-trans {0#} {x} {∣ x ∣} 0<x (x≤∣x∣ x)

  neg : x < 0# → 0# < ∣ x ∣
  neg x<0 = <-≤-trans {0#} {(- x)} {∣ x ∣} (<-respˡ-≈ -0≈0 (-‿anti-< x<0)) (-x≤∣x∣ x)

≤-shift : ∀ {x y c} → ∣ x - y ∣ ≤ c → x ≤ (y + c)
≤-shift {x} {y} {c} h =
  ≤-respˡ-≈ (x-y+y≈x x y) (≤-respʳ-≈ (+-comm c y) (+-mono-≤ y (∣∣≤-lower h)))

≤-shift⁻¹ : ∀ {x y c} → x ≤ (y + c) → (x - y) ≤ c
≤-shift⁻¹ {x} {y} {c} h =
  +-reflects-≤ y (≤-respˡ-≈ (sym (x-y+y≈x x y)) (≤-respʳ-≈ (+-comm y c) h))

∣x-y∣≤⇐ : ∀ {x y c} → x ≤ (y + c) → y ≤ (x + c) → ∣ x - y ∣ ≤ c
∣x-y∣≤⇐ {x} {y} {c} p q =
  ∣∣≤-intro (≤-shift⁻¹ p)
            (≤-respˡ-≈ (solve 2 (λ X Y → (Y :- X) := :- (X :- Y)) refl x y) (≤-shift⁻¹ q))
