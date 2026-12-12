{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Consequences of IsSqrt and IsRoot (PLAN.md M15b), over an ordered
-- Heyting field with a pseudo-ordered lattice.  No Archimedean or
-- completeness hypothesis is used.
--
--   unique-sqrt      0 ≤ y, 0 ≤ z, y * y ≈ z * z  give  y ≈ z
--                    (not by apartness as in the sketch: y < z would give
--                    y * y < z * z, and ≤-antisym finishes; the power
--                    version unique-root is in Root.Power)
--   √-spec           √ x * √ x ≈ x ⊔ 0, for every x
--   √-0, √-1         √ 0 ≈ 0, √ 1 ≈ 1
--   √-*              0 ≤ x, 0 ≤ y → √ (x * y) ≈ √ x * √ y   (nonnegative only:
--                    for x = y = -1 the left side is 1 and the right side 0)
--   √-sq             √ (x * x) ≈ ∣ x ∣, for every x
--   √-mono-≤         x ≤ y → √ x ≤ √ y, for every x y
--   √-reflects-<     √ x < √ y → x < y, for every x y
--   √-mono-<         0 ≤ x → x < y → √ x < √ y
--   0<√              0 < x → 0 < √ x
--   √-dist           ∣ √ x - √ y ∣ ≤ √ ∣ x - y ∣, for every x y
--   √-uc             √ is uniformly continuous on every [ l , u ], with the
--                    global modulus  ω n = n ⊗ n  (1/2-Hölder)
--
-- and the n-th roots: root-spec, root-mono-≤, root-reflects-<, 0<root, and
-- the conversions between IsSqrt and IsRoot 1.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Root.Properties
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (_⊗_)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊔-idem; <-⊔)
open IsPseudoOrderedLattice L using (⊔-cong; x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Root.Structures F L
open import Data.Real.Abstract.Root.Power F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring CR) using (^-congˡ)

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Squares and the positive part

0≤⊔0 : ∀ x → 0# ≤ (x ⊔ 0#)
0≤⊔0 x = y≤x⊔y x 0#

⊔0-id : ∀ {x} → 0# ≤ x → (x ⊔ 0#) ≈ x
⊔0-id {x} 0≤x = ≤-antisym (⊔-lub {x} {0#} {x} ≤-refl 0≤x) (x≤x⊔y x 0#)

⊔0-mono : ∀ {x y} → x ≤ y → (x ⊔ 0#) ≤ (y ⊔ 0#)
⊔0-mono {x} {y} x≤y = ⊔-lub {x} {0#} {y ⊔ 0#} (≤-trans {x} {y} {y ⊔ 0#} x≤y (x≤x⊔y y 0#)) (y≤x⊔y y 0#)

-- x ⊔ 0 < y ⊔ 0 forces x < y (cotransitivity of the join)
⊔0-reflects-< : ∀ {x y} → (x ⊔ 0#) < (y ⊔ 0#) → x < y
⊔0-reflects-< {x} {y} h = [ (λ p → ≤-<-trans {x} {x ⊔ 0#} {y} (x≤x⊔y x 0#) p)
                          , (λ p → ⊥-elim (0≤⊔0 x p)) ]′
                          (Equivalence.to (<-⊔ {y} {0#} {x ⊔ 0#}) h)

∣∣≈ : ∀ {c} → 0# ≤ c → ∣ c ∣ ≈ c
∣∣≈ {c} 0≤c = ≤-antisym (∣∣≤-nonneg 0≤c) (x≤∣x∣ c)

sq-mono-≤ : ∀ {x y} → 0# ≤ x → x ≤ y → (x * x) ≤ (y * y)
sq-mono-≤ {x} {y} 0≤x x≤y =
  ≤-trans {x * x} {x * y} {y * y} (*-mono-≤ˡ 0≤x x≤y) (*-mono-≤-nonneg (≤-trans {0#} {x} {y} 0≤x x≤y) x≤y)

sq-mono-< : ∀ {x y} → 0# ≤ x → x < y → (x * x) < (y * y)
sq-mono-< {x} {y} 0≤x x<y =
  ≤-<-trans {x * x} {x * y} {y * y} (*-mono-≤ˡ 0≤x (<⇒≤ x<y))
    (*-mono-<-pos {x} {y} {y} (≤-<-trans {0#} {x} {y} 0≤x x<y) x<y)

sq-reflects-≤ : ∀ {x y} → 0# ≤ x → 0# ≤ y → (x * x) ≤ (y * y) → x ≤ y
sq-reflects-≤ 0≤x 0≤y h y<x = h (sq-mono-< 0≤y y<x)

sq-reflects-< : ∀ {x y} → 0# ≤ x → 0# ≤ y → (x * x) < (y * y) → x < y
sq-reflects-< {x} {y} 0≤x 0≤y h =
  Equivalence.from (x<y⇔0<y-x {x} {y})
    (0<*⇒0<ˡ {y - x} {y + x}
       (<-respʳ-≈ (solve 2 (λ x y → y :* y :- x :* x := (y :- x) :* (y :+ x)) refl x y)
                  (Equivalence.to (x<y⇔0<y-x {x * x} {y * y}) h))
       (0≤+0≤ 0≤y 0≤x))

unique-sqrt : ∀ {y z} → 0# ≤ y → 0# ≤ z → (y * y) ≈ (z * z) → y ≈ z
unique-sqrt 0≤y 0≤z e =
  ≤-antisym (λ z<y → irrefl (sym e) (sq-mono-< 0≤z z<y))
            (λ y<z → irrefl e (sq-mono-< 0≤y y<z))

------------------------------------------------------------------------
-- Square roots

module _ {√_ : A → A} (S : IsSqrt √_) where

  open IsSqrt S

  √-spec : ∀ x → ((√ x) * (√ x)) ≈ (x ⊔ 0#)
  √-spec x = trans (*-cong (√-clamp x) (√-clamp x)) (√-square (0≤⊔0 x))

  √-0 : (√ 0#) ≈ 0#
  √-0 = unique-sqrt (√-nonneg 0#) ≤-refl (trans (√-spec 0#) (trans (⊔-idem 0#) (sym (zeroˡ 0#))))

  √-1 : (√ 1#) ≈ 1#
  √-1 = unique-sqrt (√-nonneg 1#) (<⇒≤ 0<1)
          (trans (√-spec 1#) (trans (⊔0-id (<⇒≤ 0<1)) (sym (*-identityˡ 1#))))

  √-* : ∀ {x y} → 0# ≤ x → 0# ≤ y → (√ (x * y)) ≈ ((√ x) * (√ y))
  √-* {x} {y} 0≤x 0≤y =
    unique-sqrt (√-nonneg (x * y)) (0≤*0≤ (√-nonneg x) (√-nonneg y))
      (trans (√-square (0≤*0≤ 0≤x 0≤y))
         (sym (trans (solve 2 (λ p q → (p :* q) :* (p :* q) := (p :* p) :* (q :* q)) refl (√ x) (√ y))
                     (*-cong (√-square 0≤x) (√-square 0≤y)))))

  √-sq : ∀ x → (√ (x * x)) ≈ ∣ x ∣
  √-sq x = unique-sqrt (√-nonneg (x * x)) (0≤∣x∣ x)
             (trans (√-square (square-nonneg x))
                    (sym (trans (sym (∣x*y∣≈∣x∣*∣y∣ x x)) (∣∣≈ (square-nonneg x)))))

  √-mono-≤ : ∀ {x y} → x ≤ y → (√ x) ≤ (√ y)
  √-mono-≤ {x} {y} x≤y √y<√x =
    ⊔0-mono x≤y (<-respˡ-≈ (√-spec y) (<-respʳ-≈ (√-spec x) (sq-mono-< (√-nonneg y) √y<√x)))

  √-reflects-< : ∀ {x y} → (√ x) < (√ y) → x < y
  √-reflects-< {x} {y} h =
    ⊔0-reflects-< (<-respˡ-≈ (√-spec x) (<-respʳ-≈ (√-spec y) (sq-mono-< (√-nonneg x) h)))

  √-mono-< : ∀ {x y} → 0# ≤ x → x < y → (√ x) < (√ y)
  √-mono-< {x} {y} 0≤x x<y =
    sq-reflects-< (√-nonneg x) (√-nonneg y)
      (<-respˡ-≈ (sym (trans (√-spec x) (⊔0-id 0≤x)))
         (<-≤-trans {x} {y} {(√ y) * (√ y)} x<y (≤-respʳ-≈ (sym (√-spec y)) (x≤x⊔y y 0#))))

  0<√ : ∀ {x} → 0# < x → 0# < (√ x)
  0<√ {x} 0<x = 0<*⇒0<ˡ {√ x} {√ x}
                  (<-respʳ-≈ (sym (√-spec x)) (<-≤-trans {0#} {x} {x ⊔ 0#} 0<x (x≤x⊔y x 0#)))
                  (√-nonneg x)

  private
    -- √ x ≤ √ y + √ ∣ x - y ∣, comparing squares:
    -- x ⊔ 0 ≤ (y ⊔ 0) + ∣ x - y ∣ ≤ (√ y + √ ∣ x - y ∣)²
    key : ∀ x y → (√ x) ≤ ((√ y) + (√ ∣ x - y ∣))
    key x y = sq-reflects-≤ {√ x} {b + s} (√-nonneg x) (0≤+0≤ (√-nonneg y) (√-nonneg ∣ x - y ∣))
                (≤-respˡ-≈ (sym (√-spec x)) (≤-trans {x ⊔ 0#} {R} {(b + s) * (b + s)} R≤ R≤sq))
      where
      b s R : A
      b = √ y
      s = √ ∣ x - y ∣
      R = (y ⊔ 0#) + ∣ x - y ∣

      ss : (s * s) ≈ ∣ x - y ∣
      ss = trans (√-spec ∣ x - y ∣) (⊔0-id (0≤∣x∣ (x - y)))

      xR : x ≤ R
      xR = ≤-trans {x} {y + ∣ x - y ∣} {R}
             (≤-respˡ-≈ (solve 2 (λ x y → y :+ (x :- y) := x) refl x y) (+-mono-≤ˡ y (x≤∣x∣ (x - y))))
             (+-mono-≤ ∣ x - y ∣ (x≤x⊔y y 0#))

      R≤ : (x ⊔ 0#) ≤ R
      R≤ = ⊔-lub {x} {0#} {R} xR (0≤+0≤ (0≤⊔0 y) (0≤∣x∣ (x - y)))

      0≤t : 0# ≤ ((b * s) + (b * s))
      0≤t = 0≤+0≤ (0≤*0≤ (√-nonneg y) (√-nonneg ∣ x - y ∣)) (0≤*0≤ (√-nonneg y) (√-nonneg ∣ x - y ∣))

      u : A
      u = (b * b) + (s * s)

      R≤sq : R ≤ ((b + s) * (b + s))
      R≤sq = ≤-respʳ-≈ (solve 2 (λ b s → (b :* b :+ s :* s) :+ (b :* s :+ b :* s) := (b :+ s) :* (b :+ s)) refl b s)
               (≤-respˡ-≈ (+-cong (√-spec y) ss)
                  (≤-respˡ-≈ (+-identityʳ u) (+-mono-≤ˡ u 0≤t)))

  √-dist : ∀ x y → ∣ (√ x) - (√ y) ∣ ≤ (√ ∣ x - y ∣)
  √-dist x y = ∣∣≤-intro up dn
    where
    s : A
    s = √ ∣ x - y ∣

    up : ((√ x) - (√ y)) ≤ s
    up = ≤-respʳ-≈ (solve 2 (λ b s → (b :+ s) :- b := s) refl (√ y) s) (+-mono-≤ (- (√ y)) (key x y))

    dn : (- ((√ x) - (√ y))) ≤ s
    dn = ≤-respˡ-≈ (solve 2 (λ a b → b :- a := :- (a :- b)) refl (√ x) (√ y))
           (≤-respʳ-≈ (sym (√-cong (∣x-y∣≈∣y-x∣ x y)))
             (≤-respʳ-≈ (solve 2 (λ a t → (a :+ t) :- a := t) refl (√ x) (√ ∣ y - x ∣))
               (+-mono-≤ (- (√ x)) (key y x))))

  -- the global modulus  ω n = n ⊗ n :  ∣ x - y ∣ ≤ 1/[1+ n ]² gives ∣ √ x - √ y ∣ ≤ 1/[1+ n ]
  √-uc : ∀ l u → IsUniformlyContinuous l u √_
  √-uc l u = record { ω = λ n → n ⊗ n ; est = est }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ n ⊗ n ] →
          ∣ (√ x) - (√ y) ∣ ≤ 1/[1+ n ]
    est n x y _ _ h =
      ≤-trans {∣ (√ x) - (√ y) ∣} {√ ∣ x - y ∣} {1/[1+ n ]} (√-dist x y)
        (≤-trans {√ ∣ x - y ∣} {√ 1/[1+ n ⊗ n ]} {1/[1+ n ]} (√-mono-≤ h)
          (≤-reflexive (trans (√-cong (1/[1+]-mul n n))
                              (trans (√-sq (1/[1+ n ])) (∣∣≈ (<⇒≤ (0<1/[1+] n)))))))

------------------------------------------------------------------------
-- n-th roots

module _ {n : ℕ} {r : A → A} (R : IsRoot n r) where

  open IsRoot R

  root-spec : ∀ x → (r x ^ suc n) ≈ (x ⊔ 0#)
  root-spec x = trans (^-congˡ (suc n) (root-clamp x)) (root-pow (0≤⊔0 x))

  root-mono-≤ : ∀ {x y} → x ≤ y → (r x) ≤ (r y)
  root-mono-≤ {x} {y} x≤y ry<rx =
    ⊔0-mono x≤y (<-respˡ-≈ (root-spec y) (<-respʳ-≈ (root-spec x) (^-mono-< n (root-nonneg y) ry<rx)))

  root-reflects-< : ∀ {x y} → (r x) < (r y) → x < y
  root-reflects-< {x} {y} h =
    ⊔0-reflects-< (<-respˡ-≈ (root-spec x) (<-respʳ-≈ (root-spec y) (^-mono-< n (root-nonneg x) h)))

  0<root : ∀ {x} → 0# < x → 0# < (r x)
  0<root {x} 0<x = 0<*⇒0<ˡ {r x} {r x ^ n}
                     (<-respʳ-≈ (sym (root-spec x)) (<-≤-trans {0#} {x} {x ⊔ 0#} 0<x (x≤x⊔y x 0#)))
                     (^-nonneg n (root-nonneg x))

-- x ^ 2 ≈ x * x
^2≈* : ∀ x → (x ^ 2) ≈ (x * x)
^2≈* x = *-cong refl (*-identityʳ x)

IsSqrt⇒IsRoot : ∀ {√_} → IsSqrt √_ → IsRoot 1 √_
IsSqrt⇒IsRoot {√_} S = record
  { root-cong   = √-cong
  ; root-nonneg = √-nonneg
  ; root-pow    = λ {x} 0≤x → trans (^2≈* (√ x)) (√-square 0≤x)
  ; root-clamp  = √-clamp
  }
  where open IsSqrt S

IsRoot⇒IsSqrt : ∀ {r} → IsRoot 1 r → IsSqrt r
IsRoot⇒IsSqrt {r} R = record
  { √-cong   = root-cong
  ; √-nonneg = root-nonneg
  ; √-square = λ {x} 0≤x → trans (sym (^2≈* (r x))) (root-pow 0≤x)
  ; √-clamp  = root-clamp
  }
  where open IsRoot R
