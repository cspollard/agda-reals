{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sine and cosine are 1-Lipschitz (PLAN.md M17b), over an Archimedean
-- field (abstractly, from IsTrig):
--
--   ∣ sin x ∣ ≤ ∣ x ∣                      for every x
--   ∣ sin x - sin y ∣ ≤ ∣ x - y ∣,  ∣ cos x - cos y ∣ ≤ ∣ x - y ∣
--   hence IsUniformlyContinuous (modulus ω n = n) on every [ l , u ]
--   sin x ≤ x (0 ≤ x),   1 - x² / 2 ≤ cos x
--
-- Proof of ∣ sin x ∣ ≤ ∣ x ∣.  From the small-angle bound,
-- ∣ sin x ∣ ≤ ∣ x ∣ + x * x for ∣ x ∣ ≤ 1.  With h = x / 2,
-- sin x = 2 sin h cos h gives ∣ sin x ∣ ≤ 2 ∣ sin h ∣, and by induction on k
--
--   ∣ sin x ∣ ≤ ∣ x ∣ + x * x * d k       (∣ x ∣ ≤ 1),   d k = 1/[1+ e k ],
--
-- where e 0 = 0, e (suc k) = e k ⊗ 1, so that d (suc k) + d (suc k) = d k
-- and k ≤ e k.  So ∣ sin x ∣ ≤ ∣ x ∣ + 1/[1+ k ] for every k, which gives
-- the claim (arch-≤).  For ∣ x ∣ > 1 use ∣ sin x ∣ ≤ 1, and for
-- ∣ x ∣ < 2 halve once more (cotransitivity).  The Lipschitz bounds come from
--   sin x - sin y = 2 cos m sin d,   cos x - cos y = - 2 sin m sin d,
-- with m = (x + y) / 2 and d = (x - y) / 2.
--
-- The bounds  x - x³/6 ≤ sin x  and  cos x ≤ 1 - x²/2 + x⁴/24  are not
-- derived here: they need the series (alternating estimates) and are left to
-- the series model (stage d).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Lipschitz
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-anti; 1/[1+]-half)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Series.Convergence F L using (arch-≤)
open import Data.Real.Abstract.Trig.Properties T
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

private
  -- the half 1/[1+ 1 ] and its properties
  q : A
  q = 1/[1+ 1 ]

  0≤q : 0# ≤ q
  0≤q = 0≤1/[1+] 1

  e0≈1 : 1/[1+ 0 ] ≈ 1#
  e0≈1 = trans (sym (*-identityˡ 1/[1+ 0 ])) (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

  q+q≈1 : (q + q) ≈ 1#
  q+q≈1 = trans (1/[1+]-half 0) e0≈1

  two*q≈1 : ((1# + 1#) * q) ≈ 1#
  two*q≈1 = trans (*-cong (+-cong refl (sym (+-identityʳ 1#))) refl) (1/[1+]-inverse 1)

  abs-nonneg : ∀ {c} → 0# ≤ c → ∣ c ∣ ≈ c
  abs-nonneg {c} 0≤c = ≤-antisym (∣∣≤-nonneg 0≤c) (x≤∣x∣ c)

  -- x = x / 2 + x / 2
  half+half : ∀ x → ((x * q) + (x * q)) ≈ x
  half+half x = trans (solve 2 (λ x q → x :* q :+ x :* q := x :* (q :+ q)) refl x q)
                      (trans (*-cong refl q+q≈1) (*-identityʳ x))

  abs-half : ∀ x → (∣ x * q ∣ + ∣ x * q ∣) ≈ ∣ x ∣
  abs-half x = trans (+-cong ah ah) (trans (solve 2 (λ X q → X :* q :+ X :* q := X :* (q :+ q)) refl ∣ x ∣ q)
                                           (trans (*-cong refl q+q≈1) (*-identityʳ ∣ x ∣)))
    where
    ah : ∣ x * q ∣ ≈ (∣ x ∣ * q)
    ah = trans (∣x*y∣≈∣x∣*∣y∣ x q) (*-cong refl (abs-nonneg 0≤q))

  -- ∣ x ∣ ≤ 1 gives ∣ x / 2 ∣ ≤ 1
  half-small : ∀ {x} → ∣ x ∣ ≤ 1# → ∣ x * q ∣ ≤ 1#
  half-small {x} h = ≤-trans {∣ x * q ∣} {1# * q} {1#}
    (∣*∣≤ {x} {q} {1#} {q} h (∣∣≤-nonneg 0≤q))
    (≤-respˡ-≈ (sym (*-identityˡ q)) (1/[1+]≤1 1))

  -- ∣ sin (u + u) ∣ ≤ ∣ sin u ∣ + ∣ sin u ∣
  dbl : ∀ u → ∣ sin (u + u) ∣ ≤ (∣ sin u ∣ + ∣ sin u ∣)
  dbl u = ≤-respˡ-≈ (sym (∣∣-cong (sin-double u)))
    (≤-respʳ-≈ (+-cong (*-identityʳ ∣ sin u ∣) (*-identityʳ ∣ sin u ∣))
      (∣+∣≤ {sin u * cos u} {sin u * cos u} {∣ sin u ∣ * 1#} {∣ sin u ∣ * 1#}
         (∣*∣≤ {sin u} {cos u} {∣ sin u ∣} {1#} ≤-refl (∣cos∣≤1 u))
         (∣*∣≤ {sin u} {cos u} {∣ sin u ∣} {1#} ≤-refl (∣cos∣≤1 u))))

  e : ℕ → ℕ
  e zero    = 0
  e (suc k) = e k ⊗ 1

  k≤e : ∀ k → k ℕ.≤ e k
  k≤e zero    = ℕ.z≤n
  k≤e (suc k) = ℕP.≤-trans (ℕ.s≤s (k≤e k)) (ℕ.s≤s (ℕP.m≤m*n (e k) 2))

  -- the bound by induction on k, for small arguments
  R : ∀ k x → ∣ x ∣ ≤ 1# → ∣ sin x ∣ ≤ (∣ x ∣ + ((x * x) * 1/[1+ e k ]))
  R zero x h≤1 =
    ≤-respʳ-≈ (trans (+-comm (x * x) ∣ x ∣) (+-cong refl (sym (trans (*-cong refl e0≈1) (*-identityʳ (x * x))))))
      (∣∣≤-resp-≈ (x-y+y≈x (sin x) x) (∣+∣≤ (sin-small x h≤1) (≤-refl {∣ x ∣})))
  R (suc k) x h≤1 = begin
    ∣ sin x ∣
      ≈⟨ ∣∣-cong (sin-cong (sym (half+half x))) ⟩
    ∣ sin ((x * q) + (x * q)) ∣
      ≤⟨ dbl (x * q) ⟩
    ∣ sin (x * q) ∣ + ∣ sin (x * q) ∣
      ≤⟨ +-mono-≤-≤ (R k (x * q) (half-small h≤1)) (R k (x * q) (half-small h≤1)) ⟩
    (∣ x * q ∣ + (((x * q) * (x * q)) * D)) + (∣ x * q ∣ + (((x * q) * (x * q)) * D))
      ≈⟨ solve 2 (λ a b → (a :+ b) :+ (a :+ b) := (a :+ a) :+ (b :+ b)) refl ∣ x * q ∣ (((x * q) * (x * q)) * D) ⟩
    (∣ x * q ∣ + ∣ x * q ∣) + ((((x * q) * (x * q)) * D) + (((x * q) * (x * q)) * D))
      ≈⟨ +-cong (abs-half x) quarter ⟩
    ∣ x ∣ + ((x * x) * D′)
      ∎
    where
    D D′ : A
    D  = 1/[1+ e k ]
    D′ = 1/[1+ e k ⊗ 1 ]

    -- D = D′ + D′ and q + q = 1
    quarter : ((((x * q) * (x * q)) * D) + (((x * q) * (x * q)) * D)) ≈ ((x * x) * D′)
    quarter = trans (+-cong (*-cong refl (sym (1/[1+]-half (e k)))) (*-cong refl (sym (1/[1+]-half (e k)))))
      (trans (solve 3 (λ x q u → ((x :* q) :* (x :* q)) :* (u :+ u) :+ ((x :* q) :* (x :* q)) :* (u :+ u)
                                 := ((x :* x) :* ((q :+ q) :* (q :+ q))) :* u) refl x q D′)
        (trans (*-cong (*-cong refl (trans (*-cong q+q≈1 q+q≈1) (*-identityˡ 1#))) refl) (*-cong (*-identityʳ (x * x)) refl)))

  xx≤1 : ∀ {x} → ∣ x ∣ ≤ 1# → (x * x) ≤ 1#
  xx≤1 {x} h = ≤-trans {x * x} {∣ x * x ∣} {1#} (x≤∣x∣ (x * x))
                 (≤-respʳ-≈ (*-identityˡ 1#) (∣*∣≤ {x} {x} {1#} {1#} h h))

  small : IsArchimedean → ∀ x → ∣ x ∣ ≤ 1# → ∣ sin x ∣ ≤ ∣ x ∣
  small arch x h≤1 = arch-≤ arch step
    where
    step : ∀ k → ∣ sin x ∣ ≤ (∣ x ∣ + 1/[1+ k ])
    step k = ≤-trans {∣ sin x ∣} {∣ x ∣ + ((x * x) * 1/[1+ e k ])} {∣ x ∣ + 1/[1+ k ]}
      (R k x h≤1)
      (+-mono-≤ˡ ∣ x ∣ (≤-trans {(x * x) * 1/[1+ e k ]} {1# * 1/[1+ e k ]} {1/[1+ k ]}
         (*-mono-≤-nonneg (0≤1/[1+] (e k)) (xx≤1 h≤1))
         (≤-respˡ-≈ (sym (*-identityˡ _)) (1/[1+]-anti (k≤e k)))))

∣sin∣≤∣∣ : IsArchimedean → ∀ x → ∣ sin x ∣ ≤ ∣ x ∣
∣sin∣≤∣∣ arch x = [ big , small′ ]′ (cotrans 1<2 ∣ x ∣)
  where
  1<2 : 1# < (1# + 1#)
  1<2 = <-respˡ-≈ (+-identityʳ 1#) (+-mono-<ˡ 1# 0<1)

  big : 1# < ∣ x ∣ → ∣ sin x ∣ ≤ ∣ x ∣
  big 1<x = ≤-trans {∣ sin x ∣} {1#} {∣ x ∣} (∣sin∣≤1 x) (<⇒≤ 1<x)

  small′ : ∣ x ∣ < (1# + 1#) → ∣ sin x ∣ ≤ ∣ x ∣
  small′ x<2 = begin
    ∣ sin x ∣
      ≈⟨ ∣∣-cong (sin-cong (sym (half+half x))) ⟩
    ∣ sin ((x * q) + (x * q)) ∣
      ≤⟨ dbl (x * q) ⟩
    ∣ sin (x * q) ∣ + ∣ sin (x * q) ∣
      ≤⟨ +-mono-≤-≤ (small arch (x * q) h) (small arch (x * q) h) ⟩
    ∣ x * q ∣ + ∣ x * q ∣
      ≈⟨ abs-half x ⟩
    ∣ x ∣
      ∎
    where
    h : ∣ x * q ∣ ≤ 1#
    h = ≤-trans {∣ x * q ∣} {(1# + 1#) * q} {1#}
          (∣*∣≤ {x} {q} {1# + 1#} {q} (<⇒≤ x<2) (∣∣≤-nonneg 0≤q))
          (≤-respʳ-≈ two*q≈1 ≤-refl)

-- m = (x + y) / 2 and d = (x - y) / 2 satisfy  m + d = x  and  m - d = y
private
  m+d : ∀ x y → (((x + y) * q) + ((x - y) * q)) ≈ x
  m+d x y = trans (solve 3 (λ x y q → (x :+ y) :* q :+ (x :- y) :* q := x :* (q :+ q)) refl x y q)
                  (trans (*-cong refl q+q≈1) (*-identityʳ x))

  m-d : ∀ x y → (((x + y) * q) - ((x - y) * q)) ≈ y
  m-d x y = trans (solve 3 (λ x y q → (x :+ y) :* q :- (x :- y) :* q := y :* (q :+ q)) refl x y q)
                  (trans (*-cong refl q+q≈1) (*-identityʳ y))

sin-lip : IsArchimedean → ∀ x y → ∣ sin x - sin y ∣ ≤ ∣ x - y ∣
sin-lip arch x y = begin
  ∣ sin x - sin y ∣
    ≈⟨ ∣∣-cong (+-cong (sin-cong (sym (m+d x y))) (-‿cong (sin-cong (sym (m-d x y))))) ⟩
  ∣ sin (m + d) - sin (m - d) ∣
    ≈⟨ ∣∣-cong (trans (+-cong (sin-+ m d) (-‿cong (sin-- m d)))
         (solve 4 (λ sm cm sd cd → (sm :* cd :+ cm :* sd) :- (sm :* cd :- cm :* sd) := (cm :* sd) :+ (cm :* sd))
            refl (sin m) (cos m) (sin d) (cos d))) ⟩
  ∣ (cos m * sin d) + (cos m * sin d) ∣
    ≤⟨ ∣+∣≤ {cos m * sin d} {cos m * sin d} {1# * ∣ d ∣} {1# * ∣ d ∣} bd bd ⟩
  (1# * ∣ d ∣) + (1# * ∣ d ∣)
    ≈⟨ +-cong (*-identityˡ ∣ d ∣) (*-identityˡ ∣ d ∣) ⟩
  ∣ d ∣ + ∣ d ∣
    ≈⟨ abs-half (x - y) ⟩
  ∣ x - y ∣
    ∎
  where
  m d : A
  m = (x + y) * q
  d = (x - y) * q

  bd : ∣ cos m * sin d ∣ ≤ (1# * ∣ d ∣)
  bd = ∣*∣≤ {cos m} {sin d} {1#} {∣ d ∣} (∣cos∣≤1 m) (∣sin∣≤∣∣ arch d)

cos-lip : IsArchimedean → ∀ x y → ∣ cos x - cos y ∣ ≤ ∣ x - y ∣
cos-lip arch x y = begin
  ∣ cos x - cos y ∣
    ≈⟨ ∣∣-cong (+-cong (cos-cong (sym (m+d x y))) (-‿cong (cos-cong (sym (m-d x y))))) ⟩
  ∣ cos (m + d) - cos (m - d) ∣
    ≈⟨ ∣∣-cong (trans (+-cong (cos-+ m d) (-‿cong (cos-- m d)))
         (solve 4 (λ sm cm sd cd → (cm :* cd :- sm :* sd) :- (cm :* cd :+ sm :* sd) := :- ((sm :* sd) :+ (sm :* sd)))
            refl (sin m) (cos m) (sin d) (cos d))) ⟩
  ∣ - ((sin m * sin d) + (sin m * sin d)) ∣
    ≈⟨ ∣-x∣≈∣x∣ ((sin m * sin d) + (sin m * sin d)) ⟩
  ∣ (sin m * sin d) + (sin m * sin d) ∣
    ≤⟨ ∣+∣≤ {sin m * sin d} {sin m * sin d} {1# * ∣ d ∣} {1# * ∣ d ∣} bd bd ⟩
  (1# * ∣ d ∣) + (1# * ∣ d ∣)
    ≈⟨ +-cong (*-identityˡ ∣ d ∣) (*-identityˡ ∣ d ∣) ⟩
  ∣ d ∣ + ∣ d ∣
    ≈⟨ abs-half (x - y) ⟩
  ∣ x - y ∣
    ∎
  where
  m d : A
  m = (x + y) * q
  d = (x - y) * q

  bd : ∣ sin m * sin d ∣ ≤ (1# * ∣ d ∣)
  bd = ∣*∣≤ {sin m} {sin d} {1#} {∣ d ∣} (∣sin∣≤1 m) (∣sin∣≤∣∣ arch d)

sin-uc : IsArchimedean → ∀ l u → IsUniformlyContinuous l u sin
sin-uc arch l u = record
  { ω   = λ n → n
  ; est = λ n x y _ _ h → ≤-trans {∣ sin x - sin y ∣} {∣ x - y ∣} {1/[1+ n ]} (sin-lip arch x y) h
  }

cos-uc : IsArchimedean → ∀ l u → IsUniformlyContinuous l u cos
cos-uc arch l u = record
  { ω   = λ n → n
  ; est = λ n x y _ _ h → ≤-trans {∣ cos x - cos y ∣} {∣ x - y ∣} {1/[1+ n ]} (cos-lip arch x y) h
  }

sin≤id : IsArchimedean → ∀ {x} → 0# ≤ x → sin x ≤ x
sin≤id arch {x} 0≤x = ≤-respʳ-≈ (abs-nonneg 0≤x) (∣∣≤-lower (∣sin∣≤∣∣ arch x))

-- 1 - x² / 2 ≤ cos x, for every x: cos x = 1 - 2 sin² (x / 2) and ∣ sin (x / 2) ∣ ≤ ∣ x / 2 ∣
cos-lower : IsArchimedean → ∀ x → (1# - ((x * x) * q)) ≤ cos x
cos-lower arch x = begin
  1# - ((x * x) * q)
    ≈⟨ +-cong refl (-‿cong (sym hh)) ⟩
  1# - ((h * h) + (h * h))
    ≤⟨ +-mono-≤ˡ 1# (-‿anti-≤ ss≤hh) ⟩
  1# - ((sin h * sin h) + (sin h * sin h))
    ≈˘⟨ cos-double-sin h ⟩
  cos (h + h)
    ≈⟨ cos-cong (half+half x) ⟩
  cos x
    ∎
  where
  h : A
  h = x * q

  hh : ((h * h) + (h * h)) ≈ ((x * x) * q)
  hh = trans (solve 2 (λ x q → (x :* q) :* (x :* q) :+ (x :* q) :* (x :* q) := (x :* x) :* (q :* (q :+ q))) refl x q)
             (trans (*-cong refl (*-cong refl q+q≈1)) (*-cong refl (*-identityʳ q)))

  hh∣ : (∣ h ∣ * ∣ h ∣) ≈ (h * h)
  hh∣ = trans (sym (∣x*y∣≈∣x∣*∣y∣ h h)) (abs-nonneg (square-nonneg h))

  s≤ : (sin h * sin h) ≤ (h * h)
  s≤ = ≤-trans {sin h * sin h} {∣ h ∣ * ∣ h ∣} {h * h}
         (≤-trans {sin h * sin h} {∣ sin h * sin h ∣} {∣ h ∣ * ∣ h ∣} (x≤∣x∣ (sin h * sin h))
            (∣*∣≤ {sin h} {sin h} {∣ h ∣} {∣ h ∣} (∣sin∣≤∣∣ arch h) (∣sin∣≤∣∣ arch h)))
         (≤-respʳ-≈ hh∣ ≤-refl)

  ss≤hh : ((sin h * sin h) + (sin h * sin h)) ≤ ((h * h) + (h * h))
  ss≤hh = +-mono-≤-≤ s≤ s≤
