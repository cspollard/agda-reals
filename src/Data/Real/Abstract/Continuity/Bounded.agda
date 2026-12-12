{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A uniformly continuous function on a compact interval [ l , u ] is
-- bounded there (Bishop–Bridges, Constructive Analysis, ch. 2 §4; the
-- Archimedean field makes the bound a natural number):
--
--   uc⇒bounded  l ≤ u  and  IsUniformlyContinuous l u g  give a K with
--               ∣ g x ∣ ≤ fromℕ K  for every x ∈ [ l , u ].
--
-- Proof: take the modulus w for the error 1, a grid  l + k t  of step
-- t = 1/[1+ w ⊗ 1 ] (so t + t = 1/[1+ w ]) and show by induction on k that
-- ∣ g x ∣ ≤ k + 1 + B  for x < l + (k + 1) t, where ∣ g l ∣ ≤ B.  At each
-- step cotransitivity of  l + k t < l + (k + 1) t  at x gives either the
-- induction hypothesis or a point  l + k t < x  within  t + t  of x.  The
-- grid is exhausted after N steps for  N t ≥ u - l.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Continuity.Bounded
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  -- c ≤ x ≤ c + d  gives  ∣ x - c ∣ ≤ d
  abs-near : ∀ {x c d} → c ≤ x → x ≤ (c + d) → ∣ x - c ∣ ≤ d
  abs-near {x} {c} {d} c≤x x≤c+d = ∣∣≤-intro up dn
    where
    up : (x - c) ≤ d
    up = 0≤-⇒≤ {x - c} {d} (≤-respʳ-≈ (solve 3 (λ c d x → (c :+ d) :- x := d :- (x :- c)) refl c d x) (≤⇒0≤- x≤c+d))

    0≤d : 0# ≤ d
    0≤d = ≤-trans {0#} {x - c} {d} (≤⇒0≤- c≤x) up

    dn : (- (x - c)) ≤ d
    dn = ≤-trans { - (x - c)} {0#} {d} (≤-respʳ-≈ -0≈0 (-‿anti-≤ (≤⇒0≤- c≤x))) 0≤d

module _ (arch : IsArchimedean) {l u : A} {g : A → A} (l≤u : l ≤ u) (UC : IsUniformlyContinuous l u g) where

  open IsUniformlyContinuous UC

  private
    w : ℕ
    w = ω 0

    t s : A
    t = 1/[1+ w ⊗ 1 ]
    s = 1/[1+ w ]

    0<t : 0# < t
    0<t = 0<1/[1+] (w ⊗ 1)

    0≤t : 0# ≤ t
    0≤t = <⇒≤ 0<t

    t+t≈s : (t + t) ≈ s
    t+t≈s = 1/[1+]-half w

    l∈ : l ∈[ l , u ]
    l∈ = mk∈ ≤-refl l≤u

    B₀ : ℕ
    B₀ = proj₁ (bound-ℕ arch ∣ g l ∣)

    gl≤B₀ : ∣ g l ∣ ≤ fromℕ B₀
    gl≤B₀ = proj₂ (bound-ℕ arch ∣ g l ∣)

    -- a point within s of a point where g is bounded by M is bounded by M + 1
    near : ∀ {x c M} → x ∈[ l , u ] → c ∈[ l , u ] → ∣ g c ∣ ≤ fromℕ M → ∣ x - c ∣ ≤ s →
           ∣ g x ∣ ≤ fromℕ (suc M)
    near {x} {c} {M} x∈ c∈ gc h =
      ∣∣≤-resp-≈ (solve 2 (λ gc gx → gc :+ (gx :- gc) := gx) refl (g c) (g x))
        (≤-respʳ-≈ (+-comm (fromℕ M) 1#) (∣+∣≤ gc one))
      where
      one : ∣ g x - g c ∣ ≤ 1#
      one = ≤-trans {∣ g x - g c ∣} {1/[1+ 0 ]} {1#} (est 0 x c x∈ c∈ h) (1/[1+]≤1 0)

    pk : ℕ → A
    pk k = l + (fromℕ k * t)

    pk-suc : ∀ k → pk (suc k) ≈ (pk k + t)
    pk-suc k = solve 3 (λ l fk t → l :+ (con (+ 1) :+ fk) :* t := (l :+ fk :* t) :+ t) refl l (fromℕ k) t

    pk-suc² : ∀ k → pk (suc (suc k)) ≈ (pk k + (t + t))
    pk-suc² k = solve 3 (λ l fk t → l :+ (con (+ 1) :+ (con (+ 1) :+ fk)) :* t := (l :+ fk :* t) :+ (t :+ t)) refl l (fromℕ k) t

    pk-0 : pk 0 ≈ l
    pk-0 = solve 2 (λ l t → l :+ con (+ 0) :* t := l) refl l t

    pk<pk : ∀ k → pk k < pk (suc k)
    pk<pk k = <-respʳ-≈ (sym (pk-suc k)) (<-respˡ-≈ (+-identityʳ (pk k)) (+-mono-<ˡ (pk k) 0<t))

    l≤pk : ∀ k → l ≤ pk k
    l≤pk k = ≤-addʳ (0≤*0≤ (0≤fromℕ k) 0≤t)

    claim : ∀ k x → x ∈[ l , u ] → x < pk (suc k) → ∣ g x ∣ ≤ fromℕ (suc k ℕ.+ B₀)
    claim zero x x∈ lt =
      near {x} {l} {B₀} x∈ l∈ gl≤B₀
        (∣∣≤-mono (abs-near (_∈[_,_].lo x∈) (≤-trans {x} {pk 1} {l + t} (<⇒≤ lt) (≤-trans {pk 1} {pk 0 + t} {l + t} (≤-reflexive (pk-suc 0)) (≤-reflexive (+-cong pk-0 refl))))) (≤-trans {t} {t + t} {s} (≤-respˡ-≈ (+-identityʳ t) (+-mono-≤ˡ t 0≤t)) (≤-reflexive t+t≈s)))
    claim (suc k) x x∈ lt = [ right , left ]′ (cotrans (pk<pk k) x)
      where
      left : x < pk (suc k) → ∣ g x ∣ ≤ fromℕ (suc (suc k) ℕ.+ B₀)
      left x<p = ≤-trans {∣ g x ∣} {fromℕ (suc k ℕ.+ B₀)} {fromℕ (suc (suc k) ℕ.+ B₀)}
                   (claim k x x∈ x<p) (fromℕ-mono-≤ (ℕP.n≤1+n (suc k ℕ.+ B₀)))

      right : pk k < x → ∣ g x ∣ ≤ fromℕ (suc (suc k) ℕ.+ B₀)
      right c<x = near {x} {pk k} {suc k ℕ.+ B₀} x∈ c∈ (claim k (pk k) c∈ (pk<pk k)) h
        where
        c∈ : pk k ∈[ l , u ]
        c∈ = mk∈ (l≤pk k) (≤-trans {pk k} {x} {u} (<⇒≤ c<x) (_∈[_,_].hi x∈))

        h : ∣ x - pk k ∣ ≤ s
        h = ≤-trans {∣ x - pk k ∣} {t + t} {s}
              (abs-near (<⇒≤ c<x) (≤-trans {x} {pk (suc (suc k))} {pk k + (t + t)} (<⇒≤ lt) (≤-reflexive (pk-suc² k))))
              (≤-reflexive t+t≈s)

    Nb : Σ[ N ∈ ℕ ] (((u - l) * fromℕ (suc (w ⊗ 1))) ≤ fromℕ N)
    Nb = bound-ℕ arch ((u - l) * fromℕ (suc (w ⊗ 1)))

    N : ℕ
    N = proj₁ Nb

    u≤pkN : u ≤ pk N
    u≤pkN = 0≤-⇒≤ {u} {pk N} (≤-respʳ-≈ eq (≤⇒0≤- ub))
      where
      Ft : (fromℕ (suc (w ⊗ 1)) * t) ≈ 1#
      Ft = 1/[1+]-inverse (w ⊗ 1)

      ub : (u - l) ≤ (fromℕ N * t)
      ub = ≤-respˡ-≈ (trans (solve 3 (λ d f t → (d :* f) :* t := d :* (f :* t)) refl (u - l) (fromℕ (suc (w ⊗ 1))) t)
                            (trans (*-cong refl Ft) (*-identityʳ (u - l))))
             (*-mono-≤-nonneg 0≤t (proj₂ Nb))

      eq : ((fromℕ N * t) - (u - l)) ≈ (pk N - u)
      eq = solve 4 (λ n t u l → n :* t :- (u :- l) := (l :+ n :* t) :- u) refl (fromℕ N) t u l

  -- opaque: later modules only use the statement, and unfolding the natural
  -- number (built from the grid) would bloat every type that mentions it
  opaque
    uc⇒bounded : Σ[ K ∈ ℕ ] (∀ x → x ∈[ l , u ] → ∣ g x ∣ ≤ fromℕ K)
    uc⇒bounded = suc N ℕ.+ B₀ , λ x x∈ →
      claim N x x∈ (≤-<-trans {x} {pk N} {pk (suc N)} (≤-trans {x} {u} {pk N} (_∈[_,_].hi x∈) u≤pkN) (pk<pk N))
