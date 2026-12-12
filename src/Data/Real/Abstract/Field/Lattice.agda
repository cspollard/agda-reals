{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- An ordered Heyting field with a pseudo-ordered lattice on the same
-- equality and strict order.  The two structures are two module
-- parameters whose types share _≈_ and _<_; no combined record is
-- needed, as the lattice adds only operations and axioms about them.
-- Derived: join and meet commute with translation, with multiplication
-- by nonnegatives, and are exchanged by negation (Bridges–Vîță,
-- Techniques of Constructive Analysis, §2.1–2.2).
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

open import Data.Empty using (⊥)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub; ⊓-glb)
open IsPseudoOrderedLattice L
  using (x≤x⊔y; y≤x⊔y; ⊔-<-split; x⊓y≤x; x⊓y≤y; ⊓-<-split)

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
