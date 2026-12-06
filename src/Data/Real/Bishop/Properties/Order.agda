{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Order and apartness on Bishop reals (Bishop–Bridges, Ch. 2).
--
-- _<_ is a cotransitive strict partial order (a "pseudo-order", cf.
-- Troelstra–van Dalen, Ch. 5); _≤_ is equivalent to the negation of _>_;
-- _#_ is a tight apartness. Bundled: ≤-preorder, ≤-poset,
-- <-strictPartialOrder, #-apartnessRelation, and ≤-Reasoning (which
-- also supports strict steps). Negation reverses the order.
--
-- The basic tool is Bishop–Bridges Lemma 2.11: a positivity witness
-- 1/n < z_n for a regular sequence z gives a uniform lower bound 1/N on
-- z_m for all m ≥ N, and conversely.
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Order where

open import Algebra.Definitions using (Congruent₁; Congruent₂)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⇔_; mk⇔)
open import Level using (0ℓ)
open import Relation.Binary.Bundles
  using (Preorder; Poset; StrictPartialOrder; ApartnessRelation)
open import Relation.Binary.Definitions
  using (Irreflexive; Transitive; Cotransitive; Tight; Antisymmetric; Asymmetric; _Respects₂_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
import Data.Real.Rational as Q
open import Relation.Binary.Structures _≃_
  using (IsStrictPartialOrder; IsPreorder; IsPartialOrder; IsApartnessRelation)

open +-*-Solver using (solve; _:=_; _:+_; _:-_; :-_)

------------------------------------------------------------------------
-- Eventual bounds (Bishop–Bridges Lemma 2.11)

-- z is at least 1/(N+1) from index M on.
Above : (ℕ → ℚ) → ℕ → ℕ → Set
Above z N M = ∀ m → M ℕ.≤ m → 1/[1+ N ] ℚ.≤ z m

-- A regular sequence with z_n > 1/n is eventually at least 1/N.
eventually-above : ∀ (z : ℕ → ℚ) → IsRegular z → ∀ n → 1/[1+ n ] ℚ.< z n →
                   Σ ℕ λ N → Above z N N
eventually-above z reg n b = N , λ m N≤m →
  Q.pos-bound {z n} {z m} n m N N≤m (proj₂ e) (reg n m)
  where
  e : Σ ℕ λ N → 2/[1+ N ] ℚ.≤ z n ℚ.- 1/[1+ n ]
  e = Q.∃2/[1+]≤ (z n ℚ.- 1/[1+ n ]) (Q.p<q⇒0<q-p {1/[1+ n ]} {z n} b)
  N : ℕ
  N = proj₁ e

-- Conversely, a sequence eventually at least 1/N has a positivity witness.
witness : ℕ → ℕ → ℕ
witness N M = (1 ·⁺ N) ℕ.⊔ M

above-witness : ∀ (z : ℕ → ℚ) N M → Above z N M →
                1/[1+ witness N M ] ℚ.< z (witness N M)
above-witness z N M h =
  ℚ.≤-<-trans {1/[1+ witness N M ]} {1/[1+ 1 ·⁺ N ]} {z (witness N M)}
    (Q.1/[1+]-antimono (ℕ.m≤m⊔n (1 ·⁺ N) M))
    (ℚ.<-≤-trans {1/[1+ 1 ·⁺ N ]} {1/[1+ N ]} {z (witness N M)}
      (Q.1/[1+1·⁺]<1/[1+] N) (h (witness N M) (ℕ.m≤n⊔m (1 ·⁺ N) M)))

pos-eventually : ∀ x → Positive x → Σ ℕ λ N → Above (seq x) N N
pos-eventually x (positive n b) = eventually-above (seq x) (regular x) n b

eventually-pos : ∀ x N M → Above (seq x) N M → Positive x
eventually-pos x N M h = positive (witness N M) (above-witness (seq x) N M h)

-- The same for x < y, i.e. for the sequence y_{2m} - x_{2m}.
<-eventually : ∀ {x y} → x < y →
               Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
<-eventually {x} {y} (mk< n b) =
  eventually-above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) (regular (y - x)) n b

eventually-< : ∀ {x y} N M → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N M → x < y
eventually-< {x} {y} N M h =
  mk< (witness N M) (above-witness (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N M h)

------------------------------------------------------------------------
-- Positivity

0<⇒positive : ∀ {x} → 0ℝ < x → Positive x
0<⇒positive {x} (mk< n b) = positive (1 ·⁺ n)
  (ℚ.≤-<-trans (Q.1/[1+]-antimono (i≤j·⁺i 1 n))
    (ℚ.<-≤-trans b (ℚ.≤-reflexive (ℚ.+-identityʳ (x [ 1 ·⁺ n ])))))

positive⇒0< : ∀ {x} → Positive x → 0ℝ < x
positive⇒0< {x} p = eventually-< {0ℝ} {x} N N bound
  where
  e : Σ ℕ λ N → Above (seq x) N N
  e = pos-eventually x p
  N : ℕ
  N = proj₁ e
  bound : ∀ m → N ℕ.≤ m → 1/[1+ N ] ℚ.≤ x [ 1 ·⁺ m ] ℚ.- ℚ.0ℚ
  bound m N≤m = ℚ.≤-trans (proj₂ e (1 ·⁺ m) (ℕ.≤-trans N≤m (i≤j·⁺i 1 m)))
    (ℚ.≤-reflexive (sym (ℚ.+-identityʳ (x [ 1 ·⁺ m ]))))

-- 0ℝ < x unfolds to Positive (x - 0ℝ), which is a different sequence.
0<⇔positive : ∀ {x} → 0ℝ < x ⇔ Positive x
0<⇔positive = mk⇔ 0<⇒positive positive⇒0<

0<1 : 0ℝ < 1ℝ
0<1 = mk< 1 Q.½<1

------------------------------------------------------------------------
-- Strict order

<-irrefl : Irreflexive _≃_ _<_
<-irrefl {x} {y} (mk≃ eq) (mk< n b) =
  ℚ.<-irrefl {1/[1+ n ]} refl (ℚ.<-≤-trans b d≤)
  where
  k : ℕ
  k = 1 ·⁺ n
  d≤ : y [ k ] ℚ.- x [ k ] ℚ.≤ 1/[1+ n ]
  d≤ = ℚ.≤-trans (Q.p≤∣p∣ (y [ k ] ℚ.- x [ k ]))
         (ℚ.≤-trans (Q.∣p-q∣≤e-sym {x [ k ]} {y [ k ]} (eq k))
                    (ℚ.≤-reflexive (Q.1/[1+1·⁺]-half n)))

<-trans : Transitive _<_
<-trans {x} {y} {z} x<y y<z = mk< n
  (Q.sum-pos {x [ k ]} {y [ k ]} {z [ k ]} n
    (ℚ.≤-trans (Q.1/[1+]-antimono (ℕ.m≤n⊔m N₁ N₂)) (proj₂ e₂ n (ℕ.m≤n⊔m N₁ N₂)))
    (ℚ.≤-trans (Q.1/[1+]-antimono (ℕ.m≤m⊔n N₁ N₂)) (proj₂ e₁ n (ℕ.m≤m⊔n N₁ N₂))))
  where
  e₁ : Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
  e₁ = <-eventually {x} {y} x<y
  e₂ : Σ ℕ λ N → Above (λ m → z [ 1 ·⁺ m ] ℚ.- y [ 1 ·⁺ m ]) N N
  e₂ = <-eventually {y} {z} y<z
  N₁ N₂ n k : ℕ
  N₁ = proj₁ e₁
  N₂ = proj₁ e₂
  n = N₁ ℕ.⊔ N₂
  k = 1 ·⁺ n

-- Moving y by at most 1/(4N) keeps a gap of 1/(4N), so n′ = 4N works.
<-respʳ-≃ : ∀ {x y y′} → y ≃ y′ → x < y → x < y′
<-respʳ-≃ {x} {y} {y′} (mk≃ eq) x<y = mk< n′
  (Q.close-pos {y [ k ] ℚ.- x [ k ]} {y′ [ k ] ℚ.- x [ k ]} N
    (proj₂ e n′ N≤n′)
    (subst (λ ε → y [ k ] ℚ.- x [ k ] ℚ.≤ (y′ [ k ] ℚ.- x [ k ]) ℚ.+ ε)
      (Q.1/[1+1·⁺]-half n′)
      (Q.sub-closeˡ {x [ k ]} {y [ k ]} {y′ [ k ]} {2/[1+ k ]} (eq k))))
  where
  e : Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
  e = <-eventually {x} {y} x<y
  N n′ k : ℕ
  N = proj₁ e
  n′ = 1 ·⁺ (1 ·⁺ N)
  k = 1 ·⁺ n′
  N≤n′ : N ℕ.≤ n′
  N≤n′ = ℕ.≤-trans (i≤j·⁺i 1 N) (i≤j·⁺i 1 (1 ·⁺ N))

<-respˡ-≃ : ∀ {x x′ y} → x ≃ x′ → x < y → x′ < y
<-respˡ-≃ {x} {x′} {y} (mk≃ eq) x<y = mk< n′
  (Q.close-pos {y [ k ] ℚ.- x [ k ]} {y [ k ] ℚ.- x′ [ k ]} N
    (proj₂ e n′ N≤n′)
    (subst (λ ε → y [ k ] ℚ.- x [ k ] ℚ.≤ (y [ k ] ℚ.- x′ [ k ]) ℚ.+ ε)
      (Q.1/[1+1·⁺]-half n′)
      (Q.sub-closeʳ {x [ k ]} {x′ [ k ]} {y [ k ]} {2/[1+ k ]} (eq k))))
  where
  e : Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
  e = <-eventually {x} {y} x<y
  N n′ k : ℕ
  N = proj₁ e
  n′ = 1 ·⁺ (1 ·⁺ N)
  k = 1 ·⁺ n′
  N≤n′ : N ℕ.≤ n′
  N≤n′ = ℕ.≤-trans (i≤j·⁺i 1 N) (i≤j·⁺i 1 (1 ·⁺ N))

<-resp-≃ : _<_ Respects₂ _≃_
<-resp-≃ = (λ {x} {y} {y′} → <-respʳ-≃ {x} {y} {y′})
         , (λ {y} {x} {x′} → <-respˡ-≃ {x} {x′} {y})

<-isStrictPartialOrder : IsStrictPartialOrder _<_
<-isStrictPartialOrder = record
  { isEquivalence = ≃-isEquivalence
  ; irrefl        = <-irrefl
  ; trans         = <-trans
  ; <-resp-≈      = <-resp-≃
  }

-- Bishop–Bridges 2.12(iii): compare z with x at a point where y - x ≥ 1/N.
<-cotrans : Cotransitive _<_
<-cotrans {x} {y} x<y z = decide (h ℚ.≤? z [ k ] ℚ.- x [ k ])
  where
  e : Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
  e = <-eventually {x} {y} x<y
  N m k : ℕ
  N = proj₁ e
  m = 1 ·⁺ (1 ·⁺ N)
  k = 1 ·⁺ m
  h : ℚ
  h = 1/[1+ 1 ·⁺ N ]
  gap : 1/[1+ N ] ℚ.≤ y [ k ] ℚ.- x [ k ]
  gap = proj₂ e m (ℕ.≤-trans (i≤j·⁺i 1 N) (i≤j·⁺i 1 (1 ·⁺ N)))
  1/m<h : 1/[1+ m ] ℚ.< h
  1/m<h = Q.1/[1+1·⁺]<1/[1+] (1 ·⁺ N)
  decide : Dec (h ℚ.≤ z [ k ] ℚ.- x [ k ]) → x < z ⊎ z < y
  decide (yes h≤) = inj₁ (mk< m (ℚ.<-≤-trans 1/m<h h≤))
  decide (no h≰)  = inj₂ (mk< m (ℚ.<-trans 1/m<h
    (Q.cotrans-arith {x [ k ]} {z [ k ]} {y [ k ]} N gap (ℚ.≰⇒> h≰))))

------------------------------------------------------------------------
-- Non-strict order

≤⇒≯ : ∀ {x y} → x ≤ y → ¬ (y < x)
≤⇒≯ {x} {y} (mk≤ le) (mk< n b) = ℚ.<-irrefl {1/[1+ n ]} refl
  (ℚ.<-≤-trans b (Q.neg-sub-≤ {1/[1+ n ]} {y [ 1 ·⁺ n ]} {x [ 1 ·⁺ n ]} (le n)))

≯⇒≤ : ∀ {x y} → ¬ (y < x) → x ≤ y
≯⇒≤ {x} {y} y≮x = mk≤ λ n → ℚ.≮⇒≥ λ lt →
  y≮x (mk< n (Q.neg-sub-< {y [ 1 ·⁺ n ]} {x [ 1 ·⁺ n ]} {1/[1+ n ]} lt))

≤⇔≯ : ∀ {x y} → x ≤ y ⇔ (¬ (y < x))
≤⇔≯ = mk⇔ ≤⇒≯ ≯⇒≤

≤-reflexive : ∀ {x y} → x ≃ y → x ≤ y
≤-reflexive {x} {y} x≃y = ≯⇒≤ (<-irrefl {y} {x} (≃-sym x≃y))

≤-refl : ∀ {x} → x ≤ x
≤-refl {x} = ≤-reflexive (≃-refl {x})

≤-trans : Transitive _≤_
≤-trans {x} {y} {z} x≤y y≤z = ≯⇒≤ λ z<x →
  [ ≤⇒≯ y≤z , ≤⇒≯ x≤y ]′ (<-cotrans {z} {x} z<x y)

-- Both x_k - y_k and y_k - x_k are ≥ -1/m at k = 2m, so x and y are close
-- at the odd indices; regularity spreads this to all indices.
≤-antisym : Antisymmetric _≃_ _≤_
≤-antisym {x} {y} (mk≤ xy) (mk≤ yx) = spread-close {x} {y} λ j →
  let j′ = 1 ·⁺ (1 ·⁺ j) in
  1 ·⁺ j′ , i≤j·⁺i 1 j′ , Q.∣p-q∣≤-from {1/[1+ j′ ]} {y [ 1 ·⁺ j′ ]} {x [ 1 ·⁺ j′ ]} (xy j′) (yx j′)

≤-isPreorder : IsPreorder _≤_
≤-isPreorder = record
  { isEquivalence = ≃-isEquivalence
  ; reflexive     = ≤-reflexive
  ; trans         = ≤-trans
  }

≤-isPartialOrder : IsPartialOrder _≤_
≤-isPartialOrder = record { isPreorder = ≤-isPreorder ; antisym = ≤-antisym }

<⇒≤ : ∀ {x y} → x < y → x ≤ y
<⇒≤ {x} {y} x<y = ≯⇒≤ λ y<x → <-irrefl {x} {x} (≃-refl {x}) (<-trans {x} {y} {x} x<y y<x)

<-≤-trans : ∀ {x y z} → x < y → y ≤ z → x < z
<-≤-trans {x} {y} {z} x<y y≤z =
  [ (λ x<z → x<z) , (λ z<y → ⊥-elim (≤⇒≯ y≤z z<y)) ]′ (<-cotrans {x} {y} x<y z)

≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
≤-<-trans {x} {y} {z} x≤y y<z =
  [ (λ y<x → ⊥-elim (≤⇒≯ x≤y y<x)) , (λ x<z → x<z) ]′ (<-cotrans {y} {z} y<z x)

≤-respˡ-≃ : ∀ {x x′ y} → x ≃ x′ → x ≤ y → x′ ≤ y
≤-respˡ-≃ {x} {x′} {y} eq h = ≤-trans {x′} {x} {y} (≤-reflexive {x′} {x} (≃-sym {x} {x′} eq)) h

≤-respʳ-≃ : ∀ {x y y′} → y ≃ y′ → x ≤ y → x ≤ y′
≤-respʳ-≃ {x} {y} {y′} eq h = ≤-trans {x} {y} {y′} h (≤-reflexive {y} {y′} eq)

≤-resp-≃ : _≤_ Respects₂ _≃_
≤-resp-≃ = (λ {x} {y} {y′} → ≤-respʳ-≃ {x} {y} {y′})
         , (λ {y} {x} {x′} → ≤-respˡ-≃ {x} {x′} {y})

<-asym : Asymmetric _<_
<-asym {x} {y} x<y y<x = <-irrefl {x} {x} (≃-refl {x}) (<-trans {x} {y} {x} x<y y<x)

------------------------------------------------------------------------
-- Bundles and reasoning

≤-preorder : Preorder 0ℓ 0ℓ 0ℓ
≤-preorder = record { isPreorder = ≤-isPreorder }

≤-poset : Poset 0ℓ 0ℓ 0ℓ
≤-poset = record { isPartialOrder = ≤-isPartialOrder }

<-strictPartialOrder : StrictPartialOrder 0ℓ 0ℓ 0ℓ
<-strictPartialOrder = record { isStrictPartialOrder = <-isStrictPartialOrder }

-- Chains mixing _≃_, _≤_ and _<_: begin … ∎ proves x ≤ y, begin-strict
-- … ∎ proves x < y, begin-equality … ∎ proves x ≃ y.
module ≤-Reasoning where
  open import Relation.Binary.Reasoning.Base.Triple
    ≤-isPreorder <-asym <-trans <-resp-≃ <⇒≤ <-≤-trans ≤-<-trans public

------------------------------------------------------------------------
-- Comparing terms

-- x < y and x ≤ y are statements about the terms y_{2n} - x_{2n} only,
-- so they transfer along pointwise equalities of those differences.
<-by-terms : ∀ {x y u v} → (∀ k → y [ k ] ℚ.- x [ k ] ≡ v [ k ] ℚ.- u [ k ]) → x < y → u < v
<-by-terms {x} {y} {u} {v} eq (mk< n b) = mk< n (subst (1/[1+ n ] ℚ.<_) (eq (1 ·⁺ n)) b)

≤-by-terms : ∀ {x y u v} → (∀ k → y [ k ] ℚ.- x [ k ] ≡ v [ k ] ℚ.- u [ k ]) → x ≤ y → u ≤ v
≤-by-terms {x} {y} {u} {v} eq (mk≤ b) = mk≤ λ n → subst (ℚ.- 1/[1+ n ] ℚ.≤_) (eq (1 ·⁺ n)) (b n)

neg-antimono-< : ∀ {x y} → x < y → - y < - x
neg-antimono-< {x} {y} = <-by-terms {x} {y} { - y} { - x} λ k →
  solve 2 (λ a b → b :- a := (:- a) :- (:- b)) refl (x [ k ]) (y [ k ])

neg-antimono-≤ : ∀ {x y} → x ≤ y → - y ≤ - x
neg-antimono-≤ {x} {y} = ≤-by-terms {x} {y} { - y} { - x} λ k →
  solve 2 (λ a b → b :- a := (:- a) :- (:- b)) refl (x [ k ]) (y [ k ])

neg-<0 : ∀ {x} → x < 0ℝ → 0ℝ < - x
neg-<0 {x} = <-by-terms {x} {0ℝ} {0ℝ} { - x} λ k →
  solve 1 (λ a → con ℚ.0ℚ :- a := (:- a) :- con ℚ.0ℚ) refl (x [ k ])
  where open +-*-Solver using (con)

neg-0< : ∀ {x} → 0ℝ < x → - x < 0ℝ
neg-0< {x} = <-by-terms {0ℝ} {x} { - x} {0ℝ} λ k →
  solve 1 (λ a → a :- con ℚ.0ℚ := con ℚ.0ℚ :- (:- a)) refl (x [ k ])
  where open +-*-Solver using (con)

neg-<0⇒0< : ∀ {x} → - x < 0ℝ → 0ℝ < x
neg-<0⇒0< {x} = <-by-terms { - x} {0ℝ} {0ℝ} {x} λ k →
  solve 1 (λ a → con ℚ.0ℚ :- (:- a) := a :- con ℚ.0ℚ) refl (x [ k ])
  where open +-*-Solver using (con)

neg-0<⇒<0 : ∀ {x} → 0ℝ < - x → x < 0ℝ
neg-0<⇒<0 {x} = <-by-terms {0ℝ} { - x} {x} {0ℝ} λ k →
  solve 1 (λ a → (:- a) :- con ℚ.0ℚ := con ℚ.0ℚ :- a) refl (x [ k ])
  where open +-*-Solver using (con)

------------------------------------------------------------------------
-- Nonnegativity

nonNegative⇒0≤ : ∀ {x} → NonNegative x → 0ℝ ≤ x
nonNegative⇒0≤ {x} h = mk≤ λ n → ℚ.≤-trans
  (ℚ.neg-antimono-≤ (Q.1/[1+]-antimono (i≤j·⁺i 1 n)))
  (ℚ.≤-trans (h (1 ·⁺ n)) (ℚ.≤-reflexive (sym (ℚ.+-identityʳ (x [ 1 ·⁺ n ])))))

-- -1/m ≤ x_{2m} for all m spreads, by regularity, to -1/n ≤ xₙ.
0≤⇒nonNegative : ∀ {x} → 0ℝ ≤ x → NonNegative x
0≤⇒nonNegative {x} (mk≤ h) n = Q.≤-from-1/[1+] λ j →
  let m = 1 ·⁺ j
      k = 1 ·⁺ m
  in Q.nonNeg-arith {x [ k ]} {x [ n ]} {1/[1+ n ]} {1/[1+ m ]} {1/[1+ k ]} {1/[1+ j ]}
       (h m) (regular x n k) (Q.1/[1+]-antimono (i≤j·⁺i 1 m)) (Q.1/[1+1·⁺]-half j)

------------------------------------------------------------------------
-- Compatibility with arithmetic

+-monoˡ-< : ∀ z {x y} → x < y → x + z < y + z
+-monoˡ-< z {x} {y} x<y = eventually-< {x + z} {y + z} N N bound
  where
  e : Σ ℕ λ N → Above (λ m → y [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ m ]) N N
  e = <-eventually {x} {y} x<y
  N : ℕ
  N = proj₁ e
  bound : ∀ m → N ℕ.≤ m →
          1/[1+ N ] ℚ.≤ (y [ 1 ·⁺ (1 ·⁺ m) ] ℚ.+ z [ 1 ·⁺ (1 ·⁺ m) ])
                        ℚ.- (x [ 1 ·⁺ (1 ·⁺ m) ] ℚ.+ z [ 1 ·⁺ (1 ·⁺ m) ])
  bound m N≤m = ℚ.≤-trans (proj₂ e (1 ·⁺ m) (ℕ.≤-trans N≤m (i≤j·⁺i 1 m)))
    (ℚ.≤-reflexive (solve 3 (λ x y z → y :- x := (y :+ z) :- (x :+ z)) refl
      (x [ 1 ·⁺ (1 ·⁺ m) ]) (y [ 1 ·⁺ (1 ·⁺ m) ]) (z [ 1 ·⁺ (1 ·⁺ m) ])))

------------------------------------------------------------------------
-- Absolute value, max and min

∣-∣-cong : Congruent₁ _≃_ ∣_∣
∣-∣-cong {x} {y} (mk≃ eq) = mk≃ λ n →
  ℚ.≤-trans (Q.∣∣p∣-∣q∣∣≤∣p-q∣ (x [ n ]) (y [ n ])) (eq n)

⊔-cong : Congruent₂ _≃_ _⊔_
⊔-cong {x} {y} {u} {v} (mk≃ xy) (mk≃ uv) = mk≃ λ n →
  Q.∣p⊔q-r⊔s∣≤e {x [ n ]} {y [ n ]} {2/[1+ n ]} {u [ n ]} {v [ n ]} (xy n) (uv n)

⊓-cong : Congruent₂ _≃_ _⊓_
⊓-cong {x} {y} {u} {v} (mk≃ xy) (mk≃ uv) = mk≃ λ n →
  Q.∣p⊓q-r⊓s∣≤e {x [ n ]} {y [ n ]} {2/[1+ n ]} {u [ n ]} {v [ n ]} (xy n) (uv n)

------------------------------------------------------------------------
-- Apartness

#-irrefl : Irreflexive _≃_ _#_
#-irrefl {x} {y} x≃y = [ <-irrefl {x} {y} x≃y , <-irrefl {y} {x} (≃-sym x≃y) ]′

#-sym : ∀ {x y} → x # y → y # x
#-sym (inj₁ x<y) = inj₂ x<y
#-sym (inj₂ y<x) = inj₁ y<x

#-cotrans : Cotransitive _#_
#-cotrans {x} {y} (inj₁ x<y) z =
  [ (λ x<z → inj₁ (inj₁ x<z)) , (λ z<y → inj₂ (inj₁ z<y)) ]′ (<-cotrans {x} {y} x<y z)
#-cotrans {x} {y} (inj₂ y<x) z =
  [ (λ y<z → inj₂ (inj₂ y<z)) , (λ z<x → inj₁ (inj₂ z<x)) ]′ (<-cotrans {y} {x} y<x z)

-- Bounded away from zero, hence apart from zero (converse of
-- #0⇒awayFromZero in Base): look at the sign of x_k for k = 4N.
awayFromZero⇒#0 : ∀ {x} → AwayFromZero x → x # 0ℝ
awayFromZero⇒#0 {x} (awayFromZero N bnd) = sign (ℚ.∣p∣≡p∨∣p∣≡-p (x [ k ]))
  where
  M k : ℕ
  M = 1 ·⁺ N
  k = 1 ·⁺ M
  lt : 1/[1+ M ] ℚ.< ℚ.∣ x [ k ] ∣
  lt = ℚ.<-≤-trans (Q.1/[1+1·⁺]<1/[1+] N) (bnd k (ℕ.≤-trans (i≤j·⁺i 1 N) (i≤j·⁺i 1 M)))
  sign : ℚ.∣ x [ k ] ∣ ≡ x [ k ] ⊎ ℚ.∣ x [ k ] ∣ ≡ ℚ.- x [ k ] → x # 0ℝ
  sign (inj₁ eq) = inj₂ (mk< M
    (subst (1/[1+ M ] ℚ.<_) (trans eq (sym (ℚ.+-identityʳ (x [ k ])))) lt))
  sign (inj₂ eq) = inj₁ (mk< M
    (subst (1/[1+ M ] ℚ.<_) (trans eq (sym (ℚ.+-identityˡ (ℚ.- x [ k ])))) lt))

#-respʳ-≃ : ∀ {x y y′} → y ≃ y′ → x # y → x # y′
#-respʳ-≃ {x} {y} {y′} eq (inj₁ x<y) = inj₁ (<-respʳ-≃ {x} {y} {y′} eq x<y)
#-respʳ-≃ {x} {y} {y′} eq (inj₂ y<x) = inj₂ (<-respˡ-≃ {y} {y′} {x} eq y<x)

#-respˡ-≃ : ∀ {x x′ y} → x ≃ x′ → x # y → x′ # y
#-respˡ-≃ {x} {x′} {y} eq x#y = #-sym {y} {x′} (#-respʳ-≃ {y} {x} {x′} eq (#-sym {x} {y} x#y))

#-resp-≃ : _#_ Respects₂ _≃_
#-resp-≃ = (λ {x} {y} {y′} → #-respʳ-≃ {x} {y} {y′})
         , (λ {y} {x} {x′} → #-respˡ-≃ {x} {x′} {y})

#-isApartnessRelation : IsApartnessRelation _#_
#-isApartnessRelation = record
  { irrefl = #-irrefl ; sym = #-sym ; cotrans = #-cotrans }

#-apartnessRelation : ApartnessRelation 0ℓ 0ℓ 0ℓ
#-apartnessRelation = record { isApartnessRelation = #-isApartnessRelation }

-- ¬ (x # y) gives x ≤ y and y ≤ x by ≤⇔≯; antisymmetry gives x ≃ y.
#-tight : Tight _≃_ _#_
#-tight x y =
  (λ x≮≯y → ≤-antisym {x} {y} (≯⇒≤ (λ y<x → x≮≯y (inj₂ y<x)))
                               (≯⇒≤ (λ x<y → x≮≯y (inj₁ x<y))))
  , #-irrefl {x} {y}

------------------------------------------------------------------------
-- Products of positives are positive: if xₙ ≥ 1/N and yₙ ≥ 1/M from
-- some index on, then (x y)ₙ ≥ 1/(N M) from the same index on.

opaque
  unfolding *-seq
  *-positive : ∀ x y → Positive x → Positive y → Positive (x * y)
  *-positive x y px py = eventually-pos (x * y) (N ·⁺ M) L bound
    where
    ex : Σ ℕ λ N → Above (seq x) N N
    ex = pos-eventually x px
    ey : Σ ℕ λ N → Above (seq y) N N
    ey = pos-eventually y py
    N M L : ℕ
    N = proj₁ ex
    M = proj₁ ey
    L = N ℕ.⊔ M
    bound : Above (seq (x * y)) (N ·⁺ M) L
    bound m L≤m = subst (ℚ._≤ x [ a ] ℚ.* y [ a ]) (sym (Q.1/[1+]-·⁺ N M))
      (Q.*-mono-≤-nonNeg (Q.1/[1+]-nonNeg N) (Q.1/[1+]-nonNeg M)
        (proj₂ ex a (ℕ.≤-trans (ℕ.m≤m⊔n N M) L≤a))
        (proj₂ ey a (ℕ.≤-trans (ℕ.m≤n⊔m N M) L≤a)))
      where
      a : ℕ
      a = *-index x y m
      L≤a : L ℕ.≤ a
      L≤a = ℕ.≤-trans L≤m (n≤*-index x y m)

0<-* : ∀ {x y} → 0ℝ < x → 0ℝ < y → 0ℝ < x * y
0<-* {x} {y} p q = positive⇒0< {x * y} (*-positive x y (0<⇒positive {x} p) (0<⇒positive {y} q))

------------------------------------------------------------------------
-- Factors of positive products are apart from zero

opaque
  unfolding *-seq

  -- If w z > 0 then w is bounded away from 0, since ∣z∣ is bounded.
  positive-*⇒awayFromZeroˡ : ∀ w z → Positive (w * z) → AwayFromZero w
  positive-*⇒awayFromZeroˡ w z p = awayFromZero-intro w i lt
    where
    e : Σ ℕ λ N → Above (seq (w * z)) N N
    e = pos-eventually (w * z) p
    N C m i : ℕ
    N = proj₁ e
    C = canonicalBound⁻ z
    m = N ℕ.⊔ (C ·⁺ (1 ·⁺ N))
    i = *-index w z m
    K : ℚ
    K = ℕ→ℚ (ℕ.suc C)
    lt : 1/[1+ i ] ℚ.< ℚ.∣ w [ i ] ∣
    lt = ℚ.*-cancelˡ-<-nonNeg K {{ℚ.nonNegative (Q.0≤ℕ→ℚ (ℕ.suc C))}} (begin-strict
      K ℚ.* 1/[1+ i ]                   ≤⟨ Q.scale-bound K C (1 ·⁺ N) i (ℚ.≤-refl {K})
                                               (ℕ.≤-trans (ℕ.m≤n⊔m N (C ·⁺ (1 ·⁺ N))) (n≤*-index w z m)) ⟩
      1/[1+ 1 ·⁺ N ]                    <⟨ Q.1/[1+1·⁺]<1/[1+] N ⟩
      1/[1+ N ]                         ≤⟨ proj₂ e m (ℕ.m≤m⊔n N (C ·⁺ (1 ·⁺ N))) ⟩
      w [ i ] ℚ.* z [ i ]               ≤⟨ Q.p≤∣p∣ (w [ i ] ℚ.* z [ i ]) ⟩
      ℚ.∣ w [ i ] ℚ.* z [ i ] ∣         ≡⟨ ℚ.∣p*q∣≡∣p∣*∣q∣ (w [ i ]) (z [ i ]) ⟩
      ℚ.∣ w [ i ] ∣ ℚ.* ℚ.∣ z [ i ] ∣   ≤⟨ ℚ.*-monoˡ-≤-nonNeg ℚ.∣ w [ i ] ∣
                                              {{ℚ.nonNegative (ℚ.0≤∣p∣ (w [ i ]))}}
                                              (canonicalBound-bound z i) ⟩
      ℚ.∣ w [ i ] ∣ ℚ.* K               ≡⟨ ℚ.*-comm ℚ.∣ w [ i ] ∣ K ⟩
      K ℚ.* ℚ.∣ w [ i ] ∣               ∎)
      where open ℚ.≤-Reasoning

-- Negation preserves being bounded away from zero.
awayFromZero-neg : ∀ {x} → AwayFromZero (- x) → AwayFromZero x
awayFromZero-neg {x} (awayFromZero N bnd) = awayFromZero N λ m N≤m →
  subst (1/[1+ N ] ℚ.≤_) (ℚ.∣-p∣≡∣p∣ (x [ m ])) (bnd m N≤m)
