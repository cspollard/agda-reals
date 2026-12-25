{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Properties of ordered Heyting fields: division by elements apart
-- from 0 (with the apartness proof as an explicit argument, and
-- congruence independent of it), and the derived order laws for
-- _+_, _*_ and -_ (Troelstra–van Dalen, Constructivism in Mathematics
-- I, §5.2; Bridges–Vîță, Techniques of Constructive Analysis, §2.1).
--
-- Further derived laws, at the end:
--
--   0<+0≤      0 < x → 0 ≤ y → 0 < x + y
--   *-cancelʳ  cancellation by an element apart from zero
--   ≤⇒-≤0      x ≤ y → x − y ≤ 0
--   x[1-x]≤1   0 ≤ x ≤ 1 → x·(1 − x) ≤ 1
--   0<+⇒0<⊎0<  0 < x + y → 0 < x ∨ 0 < y   (cotransitivity)
--   0<*0<      0 < x → 0 < y → 0 < x · y
--   ⁻¹-anti-≤  0 < x → x ≤ y → y⁻¹ ≤ x⁻¹
--   x≤x+y      0 ≤ y → x ≤ x + y
--   x-y≤x      0 ≤ y → x − y ≤ x
--   x-y≤x-z+c  z ≤ y + c → x − y ≤ (x − z) + c
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Abstract.Field.Properties
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Algebra.Bundles using (Ring; CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Algebra.Properties.Ring as RingProperties
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F

private
  R : Ring _ _
  R = record { isRing = isRing }

open RingProperties R public using (-‿involutive)
open RingProperties R using
  ( -0#≈0#; -‿distribˡ-*; -‿distribʳ-*
  ; x[y-z]≈xy-xz; [y-z]x≈yx-zx )
open Reasoning (Ring.setoid R)

infix 9 _⁻¹[_]

------------------------------------------------------------------------
-- Order and addition

x+y-y≈x : ∀ x y → ((x + y) - y) ≈ x
x+y-y≈x x y = begin
  (x + y) - y       ≈⟨ +-assoc x y (- y) ⟩
  x + (y - y)       ≈⟨ +-cong refl (-‿inverseʳ y) ⟩
  x + 0#            ≈⟨ +-identityʳ x ⟩
  x                 ∎

x-y+y≈x : ∀ x y → ((x - y) + y) ≈ x
x-y+y≈x x y = begin
  (x - y) + y       ≈⟨ +-assoc x (- y) y ⟩
  x + ((- y) + y)   ≈⟨ +-cong refl (-‿inverseˡ y) ⟩
  x + 0#            ≈⟨ +-identityʳ x ⟩
  x                 ∎

x<y⇔0<y-x : ∀ {x y} → x < y ⇔ 0# < (y - x)
x<y⇔0<y-x {x} {y} = y<x⇔0<x-y {y} {x}

x#y⇔y-x#0 : ∀ {x y} → x # y ⇔ (y - x) # 0#
x#y⇔y-x#0 {x} {y} = mk⇔
  (λ p → Equivalence.to (#⇔-#0 {y} {x}) (#-sym p))
  (λ q → #-sym (Equivalence.from (#⇔-#0 {y} {x}) q))

+-mono-<ˡ : ∀ {x y} z → x < y → (z + x) < (z + y)
+-mono-<ˡ {x} {y} z x<y =
  <-respˡ-≈ (+-comm x z) (<-respʳ-≈ (+-comm y z) (+-mono-< z x<y))

+-reflects-< : ∀ {x y} z → (x + z) < (y + z) → x < y
+-reflects-< {x} {y} z h =
  <-respˡ-≈ (x+y-y≈x x z) (<-respʳ-≈ (x+y-y≈x y z) (+-mono-< (- z) h))

-‿anti-< : ∀ {x y} → x < y → (- y) < (- x)
-‿anti-< {x} {y} x<y =
  Equivalence.from (x<y⇔0<y-x { - y} { - x}) (<-respʳ-≈ e (Equivalence.to x<y⇔0<y-x x<y))
  where
  e : (y - x) ≈ ((- x) - (- y))
  e = begin
    y + (- x)       ≈⟨ +-comm y (- x) ⟩
    (- x) + y       ≈⟨ +-cong refl (sym (-‿involutive y)) ⟩
    (- x) + (- (- y)) ∎

-‿anti-≤ : ∀ {x y} → x ≤ y → (- y) ≤ (- x)
-‿anti-≤ {x} {y} x≤y h =
  x≤y (<-respˡ-≈ (-‿involutive y) (<-respʳ-≈ (-‿involutive x) (-‿anti-< h)))

+-mono-≤ : ∀ {x y} z → x ≤ y → (x + z) ≤ (y + z)
+-mono-≤ z x≤y h = x≤y (+-reflects-< z h)

+-reflects-≤ : ∀ {x y} z → (x + z) ≤ (y + z) → x ≤ y
+-reflects-≤ z h y<x = h (+-mono-< z y<x)

+-mono-≤ˡ : ∀ {x y} z → x ≤ y → (z + x) ≤ (z + y)
+-mono-≤ˡ {x} {y} z x≤y =
  ≤-respˡ-≈ (+-comm x z) (≤-respʳ-≈ (+-comm y z) (+-mono-≤ z x≤y))

+-mono-<-≤ : ∀ {x y z w} → x < y → z ≤ w → (x + z) < (y + w)
+-mono-<-≤ {x} {y} {z} {w} x<y z≤w =
  <-≤-trans {x + z} {y + z} {y + w} (+-mono-< z x<y) (+-mono-≤ˡ y z≤w)

+-mono-≤-< : ∀ {x y z w} → x ≤ y → z < w → (x + z) < (y + w)
+-mono-≤-< {x} {y} {z} {w} x≤y z<w =
  ≤-<-trans {x + z} {y + z} {y + w} (+-mono-≤ z x≤y) (+-mono-<ˡ y z<w)

+-mono-≤-≤ : ∀ {x y z w} → x ≤ y → z ≤ w → (x + z) ≤ (y + w)
+-mono-≤-≤ {x} {y} {z} {w} x≤y z≤w =
  ≤-trans {x + z} {y + z} {y + w} (+-mono-≤ z x≤y) (+-mono-≤ˡ y z≤w)

0<⇒#0 : ∀ {x} → 0# < x → x # 0#
0<⇒#0 {x} p = Equivalence.from (#⇔<⊎> {x} {0#}) (inj₂ p)

<0⇒#0 : ∀ {x} → x < 0# → x # 0#
<0⇒#0 {x} p = Equivalence.from (#⇔<⊎> {x} {0#}) (inj₁ p)

0<⇒-<0 : ∀ {x} → 0# < x → (- x) < 0#
0<⇒-<0 p = <-respʳ-≈ -0#≈0# (-‿anti-< p)

<0⇒0<- : ∀ {x} → x < 0# → 0# < (- x)
<0⇒0<- p = <-respˡ-≈ -0#≈0# (-‿anti-< p)

0<+0< : ∀ {x y} → 0# < x → 0# < y → 0# < (x + y)
0<+0< p q = <-respˡ-≈ (+-identityˡ 0#) (+-mono-<-≤ p (<⇒≤ q))

0≤+0< : ∀ {x y} → 0# ≤ x → 0# < y → 0# < (x + y)
0≤+0< p q = <-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-< p q)

0≤+0≤ : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x + y)
0≤+0≤ p q = ≤-respˡ-≈ (+-identityˡ 0#) (+-mono-≤-≤ p q)

0≤∧#0⇒0< : ∀ {c} → 0# ≤ c → c # 0# → 0# < c
0≤∧#0⇒0< {c} 0≤c c#0 with Equivalence.to (#⇔<⊎> {c} {0#}) c#0
... | inj₁ c<0 = ⊥-elim (0≤c c<0)
... | inj₂ 0<c = 0<c

------------------------------------------------------------------------
-- Division

_⁻¹[_] : (x : A) → x # 0# → A
x ⁻¹[ p ] = proj₁ (#⇒invertible p)

⁻¹-inverse : ∀ {x} (p : x # 0#) → (x * (x ⁻¹[ p ])) ≈ 1#
⁻¹-inverse p = proj₂ (#⇒invertible p)

⁻¹-inverseˡ : ∀ {x} (p : x # 0#) → ((x ⁻¹[ p ]) * x) ≈ 1#
⁻¹-inverseˡ {x} p = trans (*-comm (x ⁻¹[ p ]) x) (⁻¹-inverse p)

⁻¹-#0 : ∀ {x} (p : x # 0#) → (x ⁻¹[ p ]) # 0#
⁻¹-#0 p = invertible⇒# (⁻¹-inverseˡ p)

inverse-unique : ∀ {x y z} → (x * y) ≈ 1# → (x * z) ≈ 1# → y ≈ z
inverse-unique {x} {y} {z} xy xz = begin
  y              ≈⟨ sym (*-identityʳ y) ⟩
  y * 1#         ≈⟨ *-cong refl (sym xz) ⟩
  y * (x * z)    ≈⟨ sym (*-assoc y x z) ⟩
  (y * x) * z    ≈⟨ *-cong (*-comm y x) refl ⟩
  (x * y) * z    ≈⟨ *-cong xy refl ⟩
  1# * z         ≈⟨ *-identityˡ z ⟩
  z              ∎

⁻¹-cong : ∀ {x y} → x ≈ y → (p : x # 0#) (q : y # 0#) → (x ⁻¹[ p ]) ≈ (y ⁻¹[ q ])
⁻¹-cong {x} {y} x≈y p q =
  inverse-unique {y} {x ⁻¹[ p ]} {y ⁻¹[ q ]}
    (trans (*-cong (sym x≈y) refl) (⁻¹-inverse p)) (⁻¹-inverse q)

div : (x y : A) → y # 0# → A
div x y p = x * (y ⁻¹[ p ])

div-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → (p : y # 0#) (q : y′ # 0#) →
           div x y p ≈ div x′ y′ q
div-cong x≈x′ y≈y′ p q = *-cong x≈x′ (⁻¹-cong y≈y′ p q)

div-*-cancel : ∀ {x y} (p : y # 0#) → (div x y p * y) ≈ x
div-*-cancel {x} {y} p = begin
  (x * (y ⁻¹[ p ])) * y    ≈⟨ *-assoc x (y ⁻¹[ p ]) y ⟩
  x * ((y ⁻¹[ p ]) * y)    ≈⟨ *-cong refl (⁻¹-inverseˡ p) ⟩
  x * 1#                   ≈⟨ *-identityʳ x ⟩
  x                        ∎

div-self : ∀ {x} (p : x # 0#) → div x x p ≈ 1#
div-self p = ⁻¹-inverse p

*-⁻¹-cancelʳ : ∀ {c} (q : c # 0#) t → ((t * c) * (c ⁻¹[ q ])) ≈ t
*-⁻¹-cancelʳ {c} q t = begin
  (t * c) * (c ⁻¹[ q ])    ≈⟨ *-assoc t c (c ⁻¹[ q ]) ⟩
  t * (c * (c ⁻¹[ q ]))    ≈⟨ *-cong refl (⁻¹-inverse q) ⟩
  t * 1#                   ≈⟨ *-identityʳ t ⟩
  t                        ∎

------------------------------------------------------------------------
-- Multiplication

*-mono-<-pos : ∀ {x y c} → 0# < c → x < y → (x * c) < (y * c)
*-mono-<-pos {x} {y} {c} 0<c x<y =
  Equivalence.from (x<y⇔0<y-x {x * c} {y * c}) (<-respʳ-≈ e (*-pos h 0<c))
  where
  h : 0# < (y - x)
  h = Equivalence.to x<y⇔0<y-x x<y

  e : ((y - x) * c) ≈ ((y * c) - (x * c))
  e = [y-z]x≈yx-zx c y x

0<⇒0<⁻¹ : ∀ {x} (p : 0# < x) (q : x # 0#) → 0# < (x ⁻¹[ q ])
0<⇒0<⁻¹ {x} p q with Equivalence.to (#⇔<⊎> {x ⁻¹[ q ]} {0#}) (⁻¹-#0 q)
... | inj₂ 0<w = 0<w
... | inj₁ w<0 = ⊥-elim (asym 0<1 1<0)
  where
  1<0 : 1# < 0#
  1<0 = <-respˡ-≈ (⁻¹-inverseˡ q) (<-respʳ-≈ (zeroˡ x) (*-mono-<-pos p w<0))

*-reflects-<-pos : ∀ {x y c} → 0# < c → (x * c) < (y * c) → x < y
*-reflects-<-pos {x} {y} {c} 0<c h =
  <-respˡ-≈ (*-⁻¹-cancelʳ q x) (<-respʳ-≈ (*-⁻¹-cancelʳ q y) (*-mono-<-pos 0<w h))
  where
  q : c # 0#
  q = 0<⇒#0 0<c

  0<w : 0# < (c ⁻¹[ q ])
  0<w = 0<⇒0<⁻¹ 0<c q

0<*⇒#0ˡ : ∀ {c d} → 0# < (c * d) → c # 0#
0<*⇒#0ˡ {c} {d} p = invertible⇒# e
  where
  cd#0 : (c * d) # 0#
  cd#0 = 0<⇒#0 p

  e : (c * (d * ((c * d) ⁻¹[ cd#0 ]))) ≈ 1#
  e = trans (sym (*-assoc c d ((c * d) ⁻¹[ cd#0 ]))) (⁻¹-inverse cd#0)

0<*⇒#0ʳ : ∀ {c d} → 0# < (c * d) → d # 0#
0<*⇒#0ʳ {c} {d} p = 0<*⇒#0ˡ {d} {c} (<-respʳ-≈ (*-comm c d) p)

*-<⇒#0ʳ : ∀ {x y c} → (x * c) < (y * c) → c # 0#
*-<⇒#0ʳ {x} {y} {c} h = 0<*⇒#0ʳ {y - x} {c} (<-respʳ-≈ (sym ([y-z]x≈yx-zx c y x)) h′)
  where
  h′ : 0# < ((y * c) - (x * c))
  h′ = Equivalence.to (x<y⇔0<y-x {x * c} {y * c}) h

0<*⇒0<ʳ : ∀ {c d} → 0# < (c * d) → 0# ≤ c → 0# < d
0<*⇒0<ʳ {c} {d} p 0≤c = *-reflects-<-pos {0#} {d} {c} 0<c h
  where
  0<c : 0# < c
  0<c = 0≤∧#0⇒0< 0≤c (0<*⇒#0ˡ p)

  h : (0# * c) < (d * c)
  h = <-respˡ-≈ (sym (zeroˡ c)) (<-respʳ-≈ (*-comm c d) p)

0<*⇒0<ˡ : ∀ {c d} → 0# < (c * d) → 0# ≤ d → 0# < c
0<*⇒0<ˡ {c} {d} p 0≤d = 0<*⇒0<ʳ {d} {c} (<-respʳ-≈ (*-comm c d) p) 0≤d

*-mono-≤-nonneg : ∀ {x y c} → 0# ≤ c → x ≤ y → (x * c) ≤ (y * c)
*-mono-≤-nonneg {x} {y} {c} 0≤c x≤y h = x≤y (Equivalence.from (y<x⇔0<x-y {x} {y}) h2)
  where
  h1 : 0# < ((x - y) * c)
  h1 = <-respʳ-≈ (sym ([y-z]x≈yx-zx c x y)) (Equivalence.to (x<y⇔0<y-x {y * c} {x * c}) h)

  h2 : 0# < (x - y)
  h2 = 0<*⇒0<ˡ h1 0≤c

square-nonneg : ∀ x → 0# ≤ (x * x)
square-nonneg x h with #⇒invertible (<0⇒#0 h)
... | z , e with Equivalence.to (#⇔<⊎> {x} {0#}) (invertible⇒# (trans (sym (*-assoc x x z)) e))
...   | inj₂ 0<x = asym (*-pos 0<x 0<x) h
...   | inj₁ x<0 = asym (<-respʳ-≈ sq (*-pos 0<-x 0<-x)) h
  where
  0<-x : 0# < (- x)
  0<-x = <0⇒0<- x<0

  sq : ((- x) * (- x)) ≈ (x * x)
  sq = begin
    (- x) * (- x)    ≈⟨ sym (-‿distribˡ-* x (- x)) ⟩
    - (x * (- x))    ≈⟨ -‿cong (sym (-‿distribʳ-* x x)) ⟩
    - (- (x * x))    ≈⟨ -‿involutive (x * x) ⟩
    x * x            ∎

------------------------------------------------------------------------
-- Further derived laws

private
  CR : CommutativeRing _ _
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

0<+0≤ : ∀ {x y} → 0# < x → 0# ≤ y → 0# < (x + y)
0<+0≤ p q = <-respˡ-≈ (+-identityˡ 0#) (+-mono-<-≤ p q)

*-cancelʳ : ∀ {k x y} → k # 0# → (x * k) ≈ (y * k) → x ≈ y
*-cancelʳ {k} {x} {y} k#0 e =
  trans (sym (*-⁻¹-cancelʳ k#0 x)) (trans (*-congʳ e) (*-⁻¹-cancelʳ k#0 y))

≤⇒-≤0 : ∀ {x y} → x ≤ y → (x - y) ≤ 0#
≤⇒-≤0 {x} {y} x≤y = ≤-respʳ-≈ (-‿inverseʳ y) (+-mono-≤ (- y) x≤y)

x[1-x]≤1 : ∀ {x} → 0# ≤ x → x ≤ 1# → (x * (1# - x)) ≤ 1#
x[1-x]≤1 {x} 0≤x x≤1 =
  ≤-trans (*-mono-≤-nonneg 0≤1-x x≤1)
  (≤-respˡ-≈ (sym (*-identityˡ (1# - x)))
    (≤-respʳ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (≤-respˡ-≈ (+-identityˡ (- x)) (≤⇒-≤0 0≤x)))))
  where
  0≤1-x : 0# ≤ (1# - x)
  0≤1-x = ≤-respˡ-≈ (-‿inverseʳ x) (+-mono-≤ (- x) x≤1)

0<+⇒0<⊎0< : ∀ {x y} → 0# < (x + y) → (0# < x) ⊎ (0# < y)
0<+⇒0<⊎0< {x} {y} p = [ inj₁ , (λ x<x+y → inj₂ (+-reflects-< x (<-respˡ-≈ (sym (+-identityˡ x)) (<-respʳ-≈ (+-comm x y) x<x+y)))) ]′ (cotrans p x)

0<*0< : ∀ {x y} → 0# < x → 0# < y → 0# < (x * y)
0<*0< {x} {y} 0<x 0<y = <-respˡ-≈ (zeroˡ y) (*-mono-<-pos 0<y 0<x)

-- the inverse is antitone on the positives
⁻¹-anti-≤ : ∀ {x y} (p : x # 0#) (q : y # 0#) → 0# < x → x ≤ y → (y ⁻¹[ q ]) ≤ (x ⁻¹[ p ])
⁻¹-anti-≤ {x} {y} p q 0<x x≤y =
  ≤-trans (≤-respˡ-≈ (sym iy≈) (*-mono-≤-nonneg (<⇒≤ (0<⇒0<⁻¹ 0<x p)) bx≤1))
          (≤-respʳ-≈ (*-identityˡ ix) ≤-refl)
  where
  ix iy : A
  ix = x ⁻¹[ p ]
  iy = y ⁻¹[ q ]

  0<y : 0# < y
  0<y = <-≤-trans 0<x x≤y

  0≤iy : 0# ≤ iy
  0≤iy = <⇒≤ (0<⇒0<⁻¹ 0<y q)

  iy≈ : iy ≈ ((iy * x) * ix)
  iy≈ = trans (sym (*-identityʳ iy))
       (trans (*-cong refl (sym (⁻¹-inverse p)))
              (sym (*-assoc iy x ix)))

  bx≤1 : (iy * x) ≤ 1#
  bx≤1 = ≤-respˡ-≈ (*-comm x iy) (≤-respʳ-≈ (⁻¹-inverse q) (*-mono-≤-nonneg 0≤iy x≤y))

x≤x+y : ∀ {x y} → 0# ≤ y → x ≤ (x + y)
x≤x+y {x} {y} 0≤y = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤y)

x-y≤x : ∀ {x y} → 0# ≤ y → (x - y) ≤ x
x-y≤x {x} {y} 0≤y =
  ≤-respʳ-≈ (+-identityʳ x)
    (+-mono-≤ˡ x (≤-respˡ-≈ (solve 1 (λ Y → (con (+ 0) :- Y) := (:- Y)) refl y) (≤⇒-≤0 0≤y)))

x-y≤x-z+c : ∀ {x y z c} → z ≤ (y + c) → (x - y) ≤ ((x - z) + c)
x-y≤x-z+c {x} {y} {z} {c} h =
  +-reflects-≤ y
    (≤-respˡ-≈ (sym (x-y+y≈x x y))
      (≤-respʳ-≈ (solve 4 (λ x y z c → ((x :- z) :+ (y :+ c)) := (((x :- z) :+ c) :+ y)) refl x y z c)
        (≤-respˡ-≈ (x-y+y≈x x z) (+-mono-≤ˡ (x - z) h))))
