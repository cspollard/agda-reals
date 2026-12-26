{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The hyperbolic cosine is at most a Gaussian: cosh² x ≤ exp (x²), for a
-- natural exponential on an Archimedean ordered field.  Written without
-- division, as
--
--   cosh-square   (exp x + exp (- x))² ≤ 4 exp (x * x)
--
-- (the same as cosh x ≤ exp (x²/2)).  The constant is the best possible.
-- Nothing else about cosh is proved here.
--
-- Route: with S z = exp z + exp (- z) and  P k z  for  S z² ≤ 4 exp (k z²).
--   * small y ≥ 0 (`small`): S y² = D² + 4 with D = exp y - exp (- y),
--     and 0 ≤ D ≤ 2 y w for w = 1/(1 - y), by exp y ≤ w and
--     1 - y ≤ exp (- y).  So P w² y;
--   * doubling keeps k (`double`): S (2z) = S z² - 2 ≤ S z⁴ / 8, as
--     (S z² - 4)² ≥ 0;
--   * so P w² x with y = x / 2ⁿ (`descend`), and w → 1 as n grows: if
--     4 exp (x²) < S x² then Archimedean gives an n that contradicts
--     P w² x (`Refute`);
--   * this needs 0 ≤ x.  The goal is a negation and S is even, so a
--     general x follows.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Archimedean using (IsArchimedean; fromℕ)

module Data.Real.Abstract.Exp.Cosh
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {exp : Op₁ A} (N : IsNaturalExp F exp) (arch : IsArchimedean F) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation using (¬_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using (CommutativeRing)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open IsNaturalExp N using (exp-cong; exp-+; 1+≤exp; isExp)
open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-neg-inverse; exp-mono-≤)
open Data.Real.Abstract.Exp.Natural.Properties N using (exp*[1-x]≤1)
open IsArchimedean arch using (archimedean)

private
  CR : CommutativeRing _ _
  CR = record { isCommutativeRing = isCommutativeRing }

  open import Data.Real.Abstract.Solver.Ring CR

  two four six : A
  two = 1# + 1#
  four = two * two
  six = (two + two) + two

  S : A → A
  S z = exp z + exp (- z)

  P : A → A → Set ℓ₃
  P k z = (S z * S z) ≤ (four * exp (k * (z * z)))

  ----------------------------------------------------------------------
  -- order

  ≤-diff : ∀ {x y d} → 0# ≤ d → (x + d) ≈ y → x ≤ y
  ≤-diff {x} 0≤d e = ≤-respˡ-≈ (+-identityʳ x) (≤-respʳ-≈ e (+-mono-≤ˡ x 0≤d))

  0≤* : ∀ {x y} → 0# ≤ x → 0# ≤ y → 0# ≤ (x * y)
  0≤* {x} {y} p q = ≤-respˡ-≈ (zeroˡ y) (*-mono-≤-nonneg q p)

  ≤-*ˡ : ∀ {x y c} → 0# ≤ c → x ≤ y → (c * x) ≤ (c * y)
  ≤-*ˡ {x} {y} {c} 0≤c p =
    ≤-respˡ-≈ (*-comm x c) (≤-respʳ-≈ (*-comm y c) (*-mono-≤-nonneg 0≤c p))

  ≤-* : ∀ {x y u v} → 0# ≤ y → 0# ≤ u → x ≤ y → u ≤ v → (x * u) ≤ (y * v)
  ≤-* 0≤y 0≤u p q = ≤-trans (*-mono-≤-nonneg 0≤u p) (≤-*ˡ 0≤y q)

  0≤1 : 0# ≤ 1#
  0≤1 = <⇒≤ 0<1

  0≤two : 0# ≤ two
  0≤two = 0≤+0≤ 0≤1 0≤1

  0≤four : 0# ≤ four
  0≤four = 0≤* 0≤two 0≤two

  0≤six : 0# ≤ six
  0≤six = 0≤+0≤ (0≤+0≤ 0≤two 0≤two) 0≤two

  0<two : 0# < two
  0<two = 0<+0< 0<1 0<1

  0≤S : ∀ z → 0# ≤ S z
  0≤S z = 0≤+0≤ (<⇒≤ (exp-pos z)) (<⇒≤ (exp-pos (- z)))

  P-resp : ∀ {k z z′} → z ≈ z′ → P k z → P k z′
  P-resp {k} {z} {z′} e p = ≤-respˡ-≈ (*-cong s s)
    (≤-respʳ-≈ (*-cong refl (exp-cong (*-cong refl (*-cong e e)))) p)
    where
      s : S z ≈ S z′
      s = +-cong (exp-cong e) (exp-cong (-‿cong e))

  ----------------------------------------------------------------------
  -- ring identities (in the solver calls, o stands for 1#)

  two* : ∀ t → (two * t) ≈ (t + t)
  two* t = trans (distribʳ t 1# 1#) (+-cong (*-identityˡ t) (*-identityˡ t))

  four* : ∀ t → (four * t) ≈ ((t + t) + (t + t))
  four* t = trans (*-assoc two two t) (trans (two* (two * t)) (+-cong (two* t) (two* t)))

  S² : ∀ z → (S z * S z) ≈ (((exp z - exp (- z)) * (exp z - exp (- z))) + four)
  S² z = trans (solve 2 (λ a b → (a :+ b) :* (a :+ b)
        := (a :- b) :* (a :- b) :+ ((a :* b :+ a :* b) :+ (a :* b :+ a :* b))) refl (exp z) (exp (- z)))
    (+-cong refl (trans (sym (four* _)) (trans (*-cong refl (exp-neg-inverse z)) (*-identityʳ four))))

  ----------------------------------------------------------------------
  -- small arguments: w = 1 / (1 - y)

  module Small (y w : A) (0≤y : 0# ≤ y) (0≤w : 0# ≤ w) (inv : ((1# - y) * w) ≈ 1#) where

    exp≤w : exp y ≤ w
    exp≤w = ≤-respˡ-≈ unit (≤-respʳ-≈ (*-identityˡ w) (*-mono-≤-nonneg 0≤w (exp*[1-x]≤1 y)))
      where
        unit : ((exp y * (1# - y)) * w) ≈ exp y
        unit = trans (*-assoc (exp y) (1# - y) w) (trans (*-cong refl inv) (*-identityʳ (exp y)))

    w≈1+wy : w ≈ (1# + (w * y))
    w≈1+wy = trans (solve 3 (λ o y w → w := (o :- y) :* w :+ w :* y :+ (w :- o :* w)) refl 1# y w)
      (trans (+-cong (+-cong inv refl) (trans (+-cong refl (-‿cong (*-identityˡ w))) (-‿inverseʳ w)))
        (+-identityʳ _))

    1≤w : 1# ≤ w
    1≤w = ≤-diff (0≤* 0≤w 0≤y) (sym w≈1+wy)

    D : A
    D = exp y - exp (- y)

    0≤D : 0# ≤ D
    0≤D = ≤-respˡ-≈ (-‿inverseʳ (exp (- y))) (+-mono-≤ (- exp (- y)) (exp-mono-≤ -y≤y))
      where
        -y≤y : (- y) ≤ y
        -y≤y = ≤-diff (0≤+0≤ 0≤y 0≤y) (solve 1 (λ y → :- y :+ (y :+ y) := y) refl y)

    D≤ : D ≤ (two * (y * w))
    D≤ = ≤-trans upper (≤-diff (0≤* 0≤y (≤-respˡ-≈ (-‿inverseʳ 1#) (+-mono-≤ (- 1#) 1≤w))) eq)
      where
        upper : D ≤ (w - (1# - y))
        upper = ≤-trans (+-mono-≤ (- exp (- y)) exp≤w)
          (≤-diff (≤-respˡ-≈ (-‿inverseʳ (1# - y)) (+-mono-≤ (- (1# - y)) (1+≤exp (- y))))
            (solve 4 (λ o y w e → w :- e :+ (e :- (o :- y)) := w :- (o :- y)) refl 1# y w (exp (- y))))
        eq : ((w - (1# - y)) + (y * (w - 1#))) ≈ (two * (y * w))
        eq = trans (solve 3 (λ o y w → (w :- (o :- y)) :+ y :* (w :- o) := (w :+ y :* w) :- o :+ (y :- y :* o))
            refl 1# y w)
          (trans (+-cong (+-cong (+-cong refl (*-comm y w)) refl)
              (trans (+-cong refl (-‿cong (*-identityʳ y))) (-‿inverseʳ y)))
          (trans (+-identityʳ _) (trans (+-cong (+-cong w≈1+wy refl) refl)
            (trans (solve 3 (λ o y w → (o :+ w :* y) :+ w :* y :- o := y :* w :+ y :* w) refl 1# y w)
              (sym (two* _))))))

    small : P (w * w) y
    small = ≤-respˡ-≈ (sym (S² y)) (≤-trans (+-mono-≤ four sq) (≤-respˡ-≈ (sym eq) (≤-*ˡ 0≤four (1+≤exp q))))
      where
        q : A
        q = (w * w) * (y * y)
        sq : (D * D) ≤ ((two * (y * w)) * (two * (y * w)))
        sq = ≤-* (0≤* 0≤two (0≤* 0≤y 0≤w)) 0≤D D≤ D≤
        eq : (((two * (y * w)) * (two * (y * w))) + four) ≈ (four * (1# + q))
        eq = trans (+-cong (solve 3 (λ c y w → (c :* (y :* w)) :* (c :* (y :* w)) := (c :* c) :* ((w :* w) :* (y :* y)))
            refl two y w) (sym (*-identityʳ four)))
          (trans (+-comm _ _) (sym (distribˡ four 1# q)))

  ----------------------------------------------------------------------
  -- doubling

  S-double : ∀ z → S (z + z) ≈ ((S z * S z) - two)
  S-double z = sym (trans (+-cong sq refl) (x+y-y≈x (S (z + z)) two))
    where
      u v : A
      u = exp z
      v = exp (- z)
      uu : (u * u) ≈ exp (z + z)
      uu = sym (exp-+ z z)
      vv : (v * v) ≈ exp (- (z + z))
      vv = trans (sym (exp-+ (- z) (- z))) (exp-cong (solve 1 (λ z → :- z :+ :- z := :- (z :+ z)) refl z))
      uv : ((u * v) + (u * v)) ≈ two
      uv = +-cong (exp-neg-inverse z) (exp-neg-inverse z)
      sq : (S z * S z) ≈ (S (z + z) + two)
      sq = trans (solve 2 (λ a b → (a :+ b) :* (a :+ b) := a :* a :+ b :* b :+ (a :* b :+ a :* b)) refl u v)
        (+-cong (+-cong uu vv) uv)

  -- s - 2 ≤ 2 e² when 0 ≤ s ≤ 4 e
  shrink : ∀ {s e} → 0# ≤ s → s ≤ (four * e) → (s - two) ≤ (two * (e * e))
  shrink {s} {e} 0≤s le lt = bound (*-mono-<-pos 0<eight lt)
    where
      eight : A
      eight = two * four
      0<eight : 0# < eight
      0<eight = *-pos 0<two (*-pos 0<two 0<two)
      s² : (s * s) ≤ ((four * e) * (four * e))
      s² = ≤-* (≤-trans 0≤s le) 0≤s le le
      low : ((s - two) * eight) ≤ (s * s)
      low = ≤-diff (square-nonneg (s - four)) eq
        where
          se : (s * eight) ≈ ((s * four) + (s * four))
          se = trans (*-comm s eight) (trans (*-assoc two four s)
            (trans (two* (four * s)) (+-cong (*-comm four s) (*-comm four s))))
          te : (two * eight) ≈ (four * four)
          te = sym (*-assoc two two four)
          left : ((s - two) * eight) ≈ (((s * four) + (s * four)) - (four * four))
          left = trans (solve 3 (λ s c e → (s :- c) :* e := s :* e :- c :* e) refl s two eight) (+-cong se (-‿cong te))
          eq : (((s - two) * eight) + ((s - four) * (s - four))) ≈ (s * s)
          eq = trans (+-cong left (solve 2 (λ s f → (s :- f) :* (s :- f) := s :* s :- (s :* f :+ s :* f) :+ f :* f)
              refl s four))
            (solve 3 (λ s u v → (u :- v) :+ (s :* s :- u :+ v) := s :* s) refl s ((s * four) + (s * four)) (four * four))
      high : ((four * e) * (four * e)) ≈ ((two * (e * e)) * eight)
      high = solve 2 (λ c e → (c :* c :* e) :* (c :* c :* e) := (c :* (e :* e)) :* (c :* (c :* c))) refl two e
      bound : ¬ (((two * (e * e)) * eight) < ((s - two) * eight))
      bound = ≤-respʳ-≈ high (≤-trans low s²)

  double : ∀ k z → P k z → P k (z + z)
  double k z p = ≤-respˡ-≈ (sym (*-cong (S-double z) (S-double z)))
    (≤-respʳ-≈ eq (≤-* 0≤2e² 0≤t t≤ t≤))
    where
      s e : A
      s = S z * S z
      e = exp (k * (z * z))
      0≤t : 0# ≤ (s - two)
      0≤t = ≤-respʳ-≈ (S-double z) (0≤S (z + z))
      t≤ : (s - two) ≤ (two * (e * e))
      t≤ = shrink (square-nonneg (S z)) p
      0≤2e² : 0# ≤ (two * (e * e))
      0≤2e² = 0≤* 0≤two (square-nonneg e)
      e⁴ : ((e * e) * (e * e)) ≈ exp (k * ((z + z) * (z + z)))
      e⁴ = trans (*-cong (sym (exp-+ _ _)) (sym (exp-+ _ _))) (trans (sym (exp-+ _ _))
        (exp-cong (solve 2 (λ k z → (k :* (z :* z) :+ k :* (z :* z)) :+ (k :* (z :* z) :+ k :* (z :* z))
          := k :* ((z :+ z) :* (z :+ z))) refl k z)))
      eq : ((two * (e * e)) * (two * (e * e))) ≈ (four * exp (k * ((z + z) * (z + z))))
      eq = trans (solve 2 (λ c e → (c :* (e :* e)) :* (c :* (e :* e)) := (c :* c) :* ((e :* e) :* (e :* e))) refl two e)
        (*-cong refl e⁴)

  ----------------------------------------------------------------------
  -- powers of two and of a half

  h : A
  h = two ⁻¹[ 0<⇒#0 0<two ]

  0<h : 0# < h
  0<h = 0<⇒0<⁻¹ 0<two (0<⇒#0 0<two)

  two-h : (two * h) ≈ 1#
  two-h = ⁻¹-inverse (0<⇒#0 0<two)

  h+h : (h + h) ≈ 1#
  h+h = trans (sym (two* h)) two-h

  tp hp : ℕ → A
  tp zero = 1#
  tp (suc n) = two * tp n
  hp zero = 1#
  hp (suc n) = h * hp n

  0<hp : ∀ n → 0# < hp n
  0<hp zero = 0<1
  0<hp (suc n) = *-pos 0<h (0<hp n)

  tp-hp : ∀ n → (tp n * hp n) ≈ 1#
  tp-hp zero = *-identityˡ 1#
  tp-hp (suc n) = trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl two (tp n) h (hp n))
    (trans (*-cong two-h (tp-hp n)) (*-identityˡ 1#))

  1≤tp : ∀ n → 1# ≤ tp n
  1≤tp zero = ≤-refl
  1≤tp (suc n) = ≤-respˡ-≈ (*-identityˡ 1#) (≤-* 0≤two 0≤1 (≤-diff 0≤1 refl) (1≤tp n))

  fromℕ≤tp : ∀ n → fromℕ F n ≤ tp n
  fromℕ≤tp zero = ≤-trans (≤-refl {0#}) 0≤1
  fromℕ≤tp (suc n) = ≤-respʳ-≈ (sym (trans (distribʳ (tp n) 1# 1#) (+-cong (*-identityˡ _) (*-identityˡ _))))
    (+-mono-≤-≤ (1≤tp n) (fromℕ≤tp n))

  descend : ∀ k n z → P k (z * hp n) → P k z
  descend k zero z p = P-resp (*-identityʳ z) p
  descend k (suc n) z p = P-resp zz (double k (z * h) (descend k n (z * h) (P-resp (sym (*-assoc z h (hp n))) p)))
    where
      zz : ((z * h) + (z * h)) ≈ z
      zz = trans (sym (distribˡ z h h)) (trans (*-cong refl h+h) (*-identityʳ z))

  -- some x / 2ⁿ is as small as wanted
  tiny : ∀ M x → 0# < M → Σ ℕ (λ n → (M * (x * hp n)) < 1#)
  tiny M x 0<M = n , <-respʳ-≈ (tp-hp n) (<-respˡ-≈ (*-assoc M x (hp n)) (*-mono-<-pos (0<hp n) big))
    where
      n = proj₁ (archimedean (M * x))
      big : (M * x) < tp n
      big = <-≤-trans (proj₂ (archimedean (M * x))) (fromℕ≤tp n)

  ----------------------------------------------------------------------
  -- the limit

  -- 4 e^{x²} < S x² is contradicted by P w² x for y = x / 2ⁿ small enough
  module Refute (x : A) (0≤x : 0# ≤ x) (lt : (four * exp (1# * (x * x))) < (S x * S x)) where

    L R g c M : A
    L = S x * S x
    R = four * exp (1# * (x * x))
    g = L - R
    0<g : 0# < g
    0<g = Equivalence.to y<x⇔0<x-y lt
    g#0 : g # 0#
    g#0 = 0<⇒#0 0<g
    c = L * (six * (x * x))
    M = (two + (six * (x * x))) + (c * (g ⁻¹[ g#0 ]))

    0≤6x² : 0# ≤ (six * (x * x))
    0≤6x² = 0≤* 0≤six (square-nonneg x)

    0≤L : 0# ≤ L
    0≤L = square-nonneg (S x)

    0≤c : 0# ≤ c
    0≤c = 0≤* 0≤L 0≤6x²

    0≤cg : 0# ≤ (c * (g ⁻¹[ g#0 ]))
    0≤cg = 0≤* 0≤c (<⇒≤ (0<⇒0<⁻¹ 0<g g#0))

    0<M : 0# < M
    0<M = 0<+0≤ (0<+0≤ 0<two 0≤6x²) 0≤cg

    n : ℕ
    n = proj₁ (tiny M x 0<M)

    y : A
    y = x * hp n

    0≤y : 0# ≤ y
    0≤y = 0≤* 0≤x (<⇒≤ (0<hp n))

    part : ∀ {m r} → 0# ≤ r → (m + r) ≈ M → (m * y) < 1#
    part 0≤r e = ≤-<-trans (*-mono-≤-nonneg 0≤y (≤-diff 0≤r e)) (proj₂ (tiny M x 0<M))

    2y<1 : (two * y) < 1#
    2y<1 = part (0≤+0≤ 0≤6x² 0≤cg) (sym (+-assoc two _ _))

    6x²y<1 : ((six * (x * x)) * y) < 1#
    6x²y<1 = part (0≤+0≤ 0≤two 0≤cg)
      (solve 3 (λ a b d → a :+ (b :+ d) := b :+ a :+ d) refl (six * (x * x)) two (c * (g ⁻¹[ g#0 ])))

    cy<g : (c * y) < g
    cy<g = <-respʳ-≈ (*-identityˡ g) (<-respˡ-≈ eq (*-mono-<-pos 0<g cgy<1))
      where
        cgy<1 : ((c * (g ⁻¹[ g#0 ])) * y) < 1#
        cgy<1 = part (0≤+0≤ 0≤two 0≤6x²)
          (solve 3 (λ a b d → a :+ (b :+ d) := b :+ d :+ a) refl (c * (g ⁻¹[ g#0 ])) two (six * (x * x)))
        eq : (((c * (g ⁻¹[ g#0 ])) * y) * g) ≈ (c * y)
        eq = trans (solve 4 (λ c i y g → ((c :* i) :* y) :* g := (c :* y) :* (g :* i)) refl c (g ⁻¹[ g#0 ]) y g)
          (trans (*-cong refl (⁻¹-inverse g#0)) (*-identityʳ _))

    y<1 : y < 1#
    y<1 = ≤-<-trans (≤-diff 0≤y (trans (+-cong refl (sym (*-identityˡ y)))
      (trans (+-cong (sym (*-identityˡ y)) refl) (sym (distribʳ y 1# 1#))))) 2y<1

    w : A
    w = (1# - y) ⁻¹[ 0<⇒#0 (Equivalence.to y<x⇔0<x-y y<1) ]

    inv : ((1# - y) * w) ≈ 1#
    inv = ⁻¹-inverse (0<⇒#0 (Equivalence.to y<x⇔0<x-y y<1))

    0≤w : 0# ≤ w
    0≤w = <⇒≤ (0<⇒0<⁻¹ (Equivalence.to y<x⇔0<x-y y<1) (0<⇒#0 (Equivalence.to y<x⇔0<x-y y<1)))

    open Small y w 0≤y 0≤w inv using (w≈1+wy; 1≤w; small)

    w≤2 : w ≤ two
    w≤2 = ≤-diff (0≤* 0≤w 0≤1-2y) eq
      where
        0≤1-2y : 0# ≤ (1# - (two * y))
        0≤1-2y = <⇒≤ (Equivalence.to y<x⇔0<x-y 2y<1)
        eq : (w + (w * (1# - (two * y)))) ≈ two
        eq = trans (+-cong refl (*-cong refl (+-cong refl (-‿cong (two* y)))))
          (trans (solve 3 (λ o y w → w :+ w :* (o :- (y :+ y))
              := ((o :- y) :* w :+ (o :- y) :* w) :+ (w :- o :* w)) refl 1# y w)
          (trans (+-cong (+-cong inv inv) (trans (+-cong refl (-‿cong (*-identityˡ w))) (-‿inverseʳ w)))
            (+-identityʳ two)))

    d : A
    d = ((w * w) - 1#) * (x * x)

    ww : ((w * w) - 1#) ≈ (y * (w * (w + 1#)))
    ww = sym (trans (solve 3 (λ y w v → y :* (w :* v) := (w :* y) :* v) refl y w (w + 1#))
      (trans (*-cong wy refl) (trans (solve 2 (λ o w → (w :- o) :* (w :+ o) := w :* w :- o :* o
        :+ (w :* o :- o :* w)) refl 1# w)
      (trans (+-cong refl (trans (+-cong (*-comm w 1#) refl) (-‿inverseʳ _)))
      (trans (+-identityʳ _) (+-cong refl (-‿cong (*-identityˡ 1#))))))))
      where
        wy : (w * y) ≈ (w - 1#)
        wy = sym (trans (+-cong w≈1+wy refl) (solve 2 (λ o t → (o :+ t) :- o := t) refl 1# (w * y)))

    d≤ : d ≤ ((six * (x * x)) * y)
    d≤ = ≤-respʳ-≈ (solve 3 (λ s y z → (y :* s) :* z := (s :* z) :* y) refl six y (x * x))
      (*-mono-≤-nonneg (square-nonneg x) (≤-respˡ-≈ (sym ww) (≤-*ˡ 0≤y ww≤6)))
      where
        six≈ : (two * (two + 1#)) ≈ six
        six≈ = trans (distribˡ two two 1#) (+-cong (trans (distribˡ two 1# 1#)
          (+-cong (*-identityʳ two) (*-identityʳ two))) (*-identityʳ two))
        ww≤6 : (w * (w + 1#)) ≤ six
        ww≤6 = ≤-respʳ-≈ six≈ (≤-* 0≤two (0≤+0≤ 0≤w 0≤1) w≤2 (+-mono-≤-≤ w≤2 (≤-refl {1#})))

    d<1 : d < 1#
    d<1 = ≤-<-trans d≤ 6x²y<1

    E : A
    E = exp (1# * (x * x))

    L≤ : L ≤ (four * (E * exp d))
    L≤ = ≤-respʳ-≈ (*-cong refl (trans (exp-cong split) (exp-+ _ _))) small-x
      where
        small-x : P (w * w) x
        small-x = descend (w * w) n x small
        split : ((w * w) * (x * x)) ≈ ((1# * (x * x)) + d)
        split = sym (trans (+-cong (*-identityˡ _) refl)
          (trans (solve 3 (λ o v s → s :+ (v :- o) :* s := v :* s :+ (s :- o :* s)) refl 1# (w * w) (x * x))
          (trans (+-cong refl (trans (+-cong refl (-‿cong (*-identityˡ _))) (-‿inverseʳ _))) (+-identityʳ _))))

    L≤R+Ld : L ≤ (R + (L * d))
    L≤R+Ld = ≤-respˡ-≈ (trans (solve 3 (λ o l d → l :* (o :- d) :+ l :* d := l :* o) refl 1# L d) (*-identityʳ L))
      (+-mono-≤ (L * d) scaled)
      where
        0≤1-d : 0# ≤ (1# - d)
        0≤1-d = <⇒≤ (Equivalence.to y<x⇔0<x-y d<1)
        scaled : (L * (1# - d)) ≤ R
        scaled = ≤-trans (*-mono-≤-nonneg 0≤1-d L≤) (≤-respˡ-≈ (sym (trans (*-assoc _ _ _)
          (*-cong refl (*-assoc _ _ _)))) (≤-respʳ-≈ (*-cong refl (*-identityʳ E))
          (≤-*ˡ 0≤four (≤-*ˡ (<⇒≤ (exp-pos _)) (exp*[1-x]≤1 d)))))

    absurd : ⊥
    absurd = irrefl refl (≤-<-trans L≤R+Ld (<-respʳ-≈ (x-y+y≈x L R)
      (<-respˡ-≈ (+-comm (L * d) R) (+-mono-< R (≤-<-trans Ld≤ cy<g)))))
      where
        Ld≤ : (L * d) ≤ (c * y)
        Ld≤ = ≤-respʳ-≈ (sym (*-assoc L _ y)) (≤-*ˡ 0≤L d≤)

  S-neg : ∀ x → S (- x) ≈ S x
  S-neg x = trans (+-cong refl (exp-cong (-‿involutive x))) (+-comm (exp (- x)) (exp x))

  bound : ∀ x → 0# ≤ x → (S x * S x) ≤ (four * exp (1# * (x * x)))
  bound x 0≤x lt = Refute.absurd x 0≤x lt

cosh-square : ∀ x → ((exp x + exp (- x)) * (exp x + exp (- x))) ≤ (((1# + 1#) * (1# + 1#)) * exp (x * x))
cosh-square x = ≤-respʳ-≈ (*-cong refl (exp-cong (*-identityˡ (x * x)))) general
  where
    general : (S x * S x) ≤ (four * exp (1# * (x * x)))
    general lt = bound (- x) 0≤-x (<-respˡ-≈ (*-cong refl (exp-cong (*-cong refl (sym neg²))))
      (<-respʳ-≈ (sym (*-cong (S-neg x) (S-neg x))) lt))
      where
        neg² : ((- x) * (- x)) ≈ (x * x)
        neg² = solve 1 (λ x → :- x :* :- x := x :* x) refl x
        x≤0 : x ≤ 0#
        x≤0 0<x = bound x (<⇒≤ 0<x) lt
        0≤-x : 0# ≤ (- x)
        0≤-x -x<0 = x≤0 (<-respʳ-≈ (-‿involutive x) (<-respˡ-≈ -0≈0 (-‿anti-< -x<0)))
          where
            -0≈0 : (- 0#) ≈ 0#
            -0≈0 = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)
