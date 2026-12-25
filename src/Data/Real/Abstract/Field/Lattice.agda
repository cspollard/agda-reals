{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An ordered Heyting field with a pseudo-ordered lattice on the same
-- equality and strict order.  The two structures are two module
-- parameters whose types share _≈_ and _<_; no combined record is
-- needed, as the lattice adds only operations and axioms about them.
-- Derived: join and meet commute with translation, with multiplication
-- by nonnegatives, and are exchanged by negation (Bridges–Vîță,
-- Techniques of Constructive Analysis, §2.1–2.2).
--
-- And, at the end, max and min through x ⊔ 0:
--
--   x⊔0-[-x]⊔0   x ⊔ 0 − (− x) ⊔ 0 ≈ x
--   [-x]⊔0       (− x) ⊔ 0 ≈ x ⊔ 0 − x
--   [c*x]⊔0      (c · x) ⊔ 0 ≈ c · (x ⊔ 0), for 0 ≤ c
--   x+[y-x]⊔0    x + (y − x) ⊔ 0 ≈ x ⊔ y
--   x-[x-y]⊔0    x − (x − y) ⊔ 0 ≈ x ⊓ y
--   x-x⊓y        x − x ⊓ y ≈ (x − y) ⊔ 0
--   [x⊔0-c]⊔0    ((x ⊔ 0) − c) ⊔ 0 ≈ (x − c) ⊔ 0, for 0 ≤ c
--   cut-⊔0       for t ≤ t′, the length of [a, b) ∩ [t, t′) is the
--                difference of the lengths of [a, b) ∩ (−∞, t′) and
--                [a, b) ∩ (−∞, t), lengths written (q − p) ⊔ 0
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Field.Lattice
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Relation.Binary.Bundles using (Setoid)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Lattice.Properties L
  using (⊔-lub; ⊓-glb; ⊔-comm; ⊓-comm; ⊔-assoc; ⊓-assoc; ⊔-distribʳ-⊓; x≤y⇒x⊔y≈y; y≤x⇒x⊓y≈y)
open IsPseudoOrderedLattice L
  using (x≤x⊔y; y≤x⊔y; ⊔-<-split; x⊓y≤x; x⊓y≤y; ⊓-<-split; ⊔-cong; ⊓-cong)

⊔-+-distribʳ : ∀ x y c → ((x + c) ⊔ (y + c)) ≈ ((x ⊔ y) + c)
⊔-+-distribʳ x y c = ≤-antisym ≤₁ ≤₂
  where
  C : A
  C = (x + c) ⊔ (y + c)

  ≤₁ : C ≤ ((x ⊔ y) + c)
  ≤₁ = ⊔-lub (+-mono-≤ c (x≤x⊔y x y)) (+-mono-≤ c (y≤x⊔y x y))

  ≤₂ : ((x ⊔ y) + c) ≤ C
  ≤₂ h with ⊔-<-split (<-respʳ-≈ (x+y-y≈x (x ⊔ y) c) (+-mono-< (- c) h))
  ... | inj₁ p = x≤x⊔y (x + c) (y + c) (<-respˡ-≈ (x-y+y≈x C c) (+-mono-< c p))
  ... | inj₂ p = y≤x⊔y (x + c) (y + c) (<-respˡ-≈ (x-y+y≈x C c) (+-mono-< c p))

⊓-+-distribʳ : ∀ x y c → ((x + c) ⊓ (y + c)) ≈ ((x ⊓ y) + c)
⊓-+-distribʳ x y c = ≤-antisym ≤₁ ≤₂
  where
  N : A
  N = (x + c) ⊓ (y + c)

  ≤₁ : N ≤ ((x ⊓ y) + c)
  ≤₁ h with ⊓-<-split (<-respˡ-≈ (x+y-y≈x (x ⊓ y) c) (+-mono-< (- c) h))
  ... | inj₁ p = x⊓y≤x (x + c) (y + c) (<-respʳ-≈ (x-y+y≈x N c) (+-mono-< c p))
  ... | inj₂ p = x⊓y≤y (x + c) (y + c) (<-respʳ-≈ (x-y+y≈x N c) (+-mono-< c p))

  ≤₂ : ((x ⊓ y) + c) ≤ N
  ≤₂ = ⊓-glb (+-mono-≤ c (x⊓y≤x x y)) (+-mono-≤ c (x⊓y≤y x y))

⊔-*-distribʳ-nonneg : ∀ {c} → 0# ≤ c → ∀ x y → ((x ⊔ y) * c) ≈ ((x * c) ⊔ (y * c))
⊔-*-distribʳ-nonneg {c} 0≤c x y = ≤-antisym ≤₁ ≤₂
  where
  N : A
  N = (x * c) ⊔ (y * c)

  ≤₁ : ((x ⊔ y) * c) ≤ N
  ≤₁ h = case-split
    where
    x*c<M : (x * c) < ((x ⊔ y) * c)
    x*c<M = ≤-<-trans {x * c} {N} {(x ⊔ y) * c} (x≤x⊔y (x * c) (y * c)) h

    q : c # 0#
    q = *-<⇒#0ʳ x*c<M

    0<c : 0# < c
    0<c = 0≤∧#0⇒0< 0≤c q

    0<w : 0# < (c ⁻¹[ q ])
    0<w = 0<⇒0<⁻¹ 0<c q

    N*w<⊔ : (N * (c ⁻¹[ q ])) < (x ⊔ y)
    N*w<⊔ = <-respʳ-≈ (*-⁻¹-cancelʳ q (x ⊔ y)) (*-mono-<-pos 0<w h)

    back : ∀ {t} → (N * (c ⁻¹[ q ])) < t → N < (t * c)
    back p = <-respˡ-≈ (div-*-cancel q) (*-mono-<-pos 0<c p)

    case-split : ⊥
    case-split = [ (λ p → x≤x⊔y (x * c) (y * c) (back p))
                 , (λ p → y≤x⊔y (x * c) (y * c) (back p)) ]′ (⊔-<-split N*w<⊔)

  ≤₂ : N ≤ ((x ⊔ y) * c)
  ≤₂ = ⊔-lub (*-mono-≤-nonneg 0≤c (x≤x⊔y x y)) (*-mono-≤-nonneg 0≤c (y≤x⊔y x y))

⊓-*-distribʳ-nonneg : ∀ {c} → 0# ≤ c → ∀ x y → ((x ⊓ y) * c) ≈ ((x * c) ⊓ (y * c))
⊓-*-distribʳ-nonneg {c} 0≤c x y = ≤-antisym ≤₁ ≤₂
  where
  N : A
  N = (x * c) ⊓ (y * c)

  ≤₁ : ((x ⊓ y) * c) ≤ N
  ≤₁ = ⊓-glb (*-mono-≤-nonneg 0≤c (x⊓y≤x x y)) (*-mono-≤-nonneg 0≤c (x⊓y≤y x y))

  ≤₂ : N ≤ ((x ⊓ y) * c)
  ≤₂ h = case-split
    where
    M<x*c : ((x ⊓ y) * c) < (x * c)
    M<x*c = <-≤-trans {(x ⊓ y) * c} {N} {x * c} h (x⊓y≤x (x * c) (y * c))

    q : c # 0#
    q = *-<⇒#0ʳ M<x*c

    0<c : 0# < c
    0<c = 0≤∧#0⇒0< 0≤c q

    0<w : 0# < (c ⁻¹[ q ])
    0<w = 0<⇒0<⁻¹ 0<c q

    ⊓<N*w : (x ⊓ y) < (N * (c ⁻¹[ q ]))
    ⊓<N*w = <-respˡ-≈ (*-⁻¹-cancelʳ q (x ⊓ y)) (*-mono-<-pos 0<w h)

    back : ∀ {t} → t < (N * (c ⁻¹[ q ])) → (t * c) < N
    back p = <-respʳ-≈ (div-*-cancel q) (*-mono-<-pos 0<c p)

    case-split : ⊥
    case-split = [ (λ p → x⊓y≤x (x * c) (y * c) (back p))
                 , (λ p → x⊓y≤y (x * c) (y * c) (back p)) ]′ (⊓-<-split ⊓<N*w)

-‿⊔ : ∀ x y → (- (x ⊔ y)) ≈ ((- x) ⊓ (- y))
-‿⊔ x y = ≤-antisym ≤₁ ≤₂
  where
  B : A
  B = (- x) ⊓ (- y)

  ≤₁ : (- (x ⊔ y)) ≤ B
  ≤₁ = ⊓-glb (-‿anti-≤ (x≤x⊔y x y)) (-‿anti-≤ (y≤x⊔y x y))

  x≤-B : x ≤ (- B)
  x≤-B = ≤-respˡ-≈ (-‿involutive x) (-‿anti-≤ (x⊓y≤x (- x) (- y)))

  y≤-B : y ≤ (- B)
  y≤-B = ≤-respˡ-≈ (-‿involutive y) (-‿anti-≤ (x⊓y≤y (- x) (- y)))

  ≤₂ : B ≤ (- (x ⊔ y))
  ≤₂ = ≤-respˡ-≈ (-‿involutive B) (-‿anti-≤ (⊔-lub x≤-B y≤-B))

-‿⊓ : ∀ x y → (- (x ⊓ y)) ≈ ((- x) ⊔ (- y))
-‿⊓ x y = ≤-antisym ≤₁ ≤₂
  where
  B : A
  B = (- x) ⊔ (- y)

  ≤₁ : (- (x ⊓ y)) ≤ B
  ≤₁ = ≤-respʳ-≈ (-‿involutive B) (-‿anti-≤ (⊓-glb -B≤x -B≤y))
    where
    -B≤x : (- B) ≤ x
    -B≤x = ≤-respʳ-≈ (-‿involutive x) (-‿anti-≤ (x≤x⊔y (- x) (- y)))

    -B≤y : (- B) ≤ y
    -B≤y = ≤-respʳ-≈ (-‿involutive y) (-‿anti-≤ (y≤x⊔y (- x) (- y)))

  ≤₂ : B ≤ (- (x ⊓ y))
  ≤₂ = ⊔-lub (-‿anti-≤ (x⊓y≤x x y)) (-‿anti-≤ (x⊓y≤y x y))

------------------------------------------------------------------------
-- Max and min through x ⊔ 0

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  S : Setoid a ℓ
  S = record { isEquivalence = isEquivalence }

open import Data.Real.Abstract.Solver.Ring CR

-- (y − x) + x ≈ y and 0 + x ≈ x
private
  cancel : ∀ x y → ((y - x) + x) ≈ y
  cancel x y = solve 2 (λ x y → (y :- x) :+ x := y) refl x y

x+[y-x]⊔0 : ∀ x y → (x + ((y - x) ⊔ 0#)) ≈ (x ⊔ y)
x+[y-x]⊔0 x y =
  trans (+-comm x _)
  (trans (sym (⊔-+-distribʳ (y - x) 0# x))
  (trans (⊔-cong (cancel x y) (+-identityˡ x)) (⊔-comm y x)))

x⊔0-[-x]⊔0 : ∀ x → ((x ⊔ 0#) - ((- x) ⊔ 0#)) ≈ x
x⊔0-[-x]⊔0 x =
  trans (+-cong (trans (sym s) (⊔-+-distribʳ (- x) 0# x)) refl)
        (solve 2 (λ x n → (n :+ x) :- n := x) refl x ((- x) ⊔ 0#))
  where
  s : (((- x) + x) ⊔ (0# + x)) ≈ (x ⊔ 0#)
  s = trans (⊔-cong (-‿inverseˡ x) (+-identityˡ x)) (⊔-comm 0# x)

[-x]⊔0 : ∀ x → ((- x) ⊔ 0#) ≈ ((x ⊔ 0#) - x)
[-x]⊔0 x =
  trans (sym (solve 2 (λ r n → r :- (r :- n) := n) refl (x ⊔ 0#) ((- x) ⊔ 0#)))
        (+-cong refl (-‿cong (x⊔0-[-x]⊔0 x)))

[c*x]⊔0 : ∀ {c} → 0# ≤ c → ∀ x → ((c * x) ⊔ 0#) ≈ (c * (x ⊔ 0#))
[c*x]⊔0 {c} 0≤c x =
  trans (⊔-cong (*-comm c x) (sym (zeroˡ c)))
  (trans (sym (⊔-*-distribʳ-nonneg 0≤c x 0#)) (*-comm (x ⊔ 0#) c))

x-[x-y]⊔0 : ∀ x y → (x - ((x - y) ⊔ 0#)) ≈ (x ⊓ y)
x-[x-y]⊔0 x y =
  trans (+-cong refl (-‿⊔ (x - y) 0#))
  (trans (+-comm x _)
  (trans (sym (⊓-+-distribʳ (- (x - y)) (- 0#) x))
  (trans (⊓-cong (solve 2 (λ x y → (:- (x :- y)) :+ x := y) refl x y)
                 (solve 1 (λ x → (:- con (+ 0)) :+ x := x) refl x))
         (⊓-comm y x))))

x-x⊓y : ∀ x y → (x - (x ⊓ y)) ≈ ((x - y) ⊔ 0#)
x-x⊓y x y =
  trans (+-cong refl (-‿cong (sym (x-[x-y]⊔0 x y))))
        (solve 2 (λ x r → x :- (x :- r) := r) refl x ((x - y) ⊔ 0#))

[x⊔0-c]⊔0 : ∀ {c} → 0# ≤ c → ∀ x → (((x ⊔ 0#) - c) ⊔ 0#) ≈ ((x - c) ⊔ 0#)
[x⊔0-c]⊔0 {c} 0≤c x =
  trans (⊔-cong (trans (sym (⊔-+-distribʳ x 0# (- c))) (⊔-cong refl (+-identityˡ (- c)))) refl)
  (trans (⊔-assoc (x - c) (- c) 0#)
         (⊔-cong refl (x≤y⇒x⊔y≈y -c≤0)))
  where
  -c≤0 : (- c) ≤ 0#
  -c≤0 = ≤-respˡ-≈ (+-identityˡ (- c)) (≤⇒-≤0 0≤c)

cut-⊔0 : ∀ {t t′} → t ≤ t′ → ∀ a b →
         (((b ⊓ t′) - (a ⊔ t)) ⊔ 0#) ≈ ((((t′ ⊓ b) - a) ⊔ 0#) - (((t ⊓ b) - a) ⊔ 0#))
cut-⊔0 {t} {t′} t≤t′ a b = begin
  ((p - (a ⊔ t)) ⊔ 0#)              ≈⟨ ⊔-cong lhs refl ⟩
  ((u - c) ⊔ 0#)                    ≈⟨ [x⊔0-c]⊔0 (y≤x⊔y w 0#) u ⟨
  (((u ⊔ 0#) - c) ⊔ 0#)             ≈⟨ x-x⊓y (u ⊔ 0#) c ⟨
  ((u ⊔ 0#) - ((u ⊔ 0#) ⊓ c))       ≈⟨ +-cong (⊔-cong (+-cong (⊓-comm b t′) refl) refl)
                                               (-‿cong (sym rhs)) ⟩
  ((((t′ ⊓ b) - a) ⊔ 0#) - (((t ⊓ b) - a) ⊔ 0#)) ∎
  where
  open import Relation.Binary.Reasoning.Setoid S

  p u w c : A
  p = b ⊓ t′
  u = p - a
  w = t - a
  c = w ⊔ 0#

  -- a ⊔ t = (t − a) ⊔ 0 + a
  a⊔t : (a ⊔ t) ≈ (c + a)
  a⊔t = trans (⊔-comm a t)
        (sym (trans (sym (⊔-+-distribʳ w 0# a))
                    (⊔-cong (solve 2 (λ t a → (t :- a) :+ a := t) refl t a) (+-identityˡ a))))

  lhs : (p - (a ⊔ t)) ≈ (u - c)
  lhs = trans (+-cong refl (-‿cong a⊔t))
              (solve 3 (λ p a c → p :- (c :+ a) := (p :- a) :- c) refl p a c)

  -- t ⊓ b = p ⊓ t, as t ≤ t′
  t⊓b : (t ⊓ b) ≈ (p ⊓ t)
  t⊓b = sym (trans (⊓-assoc b t′ t) (trans (⊓-cong refl (y≤x⇒x⊓y≈y t≤t′)) (⊓-comm b t)))

  rhs : (((t ⊓ b) - a) ⊔ 0#) ≈ ((u ⊔ 0#) ⊓ c)
  rhs = trans (⊔-cong (trans (+-cong t⊓b refl) (sym (⊓-+-distribʳ p t (- a)))) refl)
              (⊔-distribʳ-⊓ 0# u w)
