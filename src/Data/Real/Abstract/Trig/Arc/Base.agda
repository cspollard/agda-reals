{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- sin is strictly increasing on [ - π/2 , π/2 ] (PLAN.md M17f), over an
-- IsTrig with  cos 2 < 0  (as Trig.Pi), an Archimedean Cauchy-complete
-- ordered Heyting field with a pseudo-ordered lattice.
--
--   sin y - sin x = 2 cos m sin d,   m = (x + y) / 2,  d = (y - x) / 2,
--
-- and for x, y ∈ [ - π/2 , π/2 ] the point m stays at least d away from the
-- ends:  ∣ m ∣ ≤ π/2 - d  (since m + d = y ≤ π/2 and d - m = - x ≤ π/2).
-- So  cos m ≥ cos (π/2 - d) = sin d  by cos-ge (Trig.Pi).  If
-- 1/[1+ n ] ≤ y - x, then  d ≥ ε = 1/[1+ j ],  j = n ⊗ 1  (ε + ε = 1/[1+ n ]),
-- ε ≤ 1/2,  d ≤ π/2, and  sin d ≥ sin ε ≥ ε - ε² ≥ ε/2 = r  (sin is monotone
-- on [ 0 , π/2 ], again cos-ge).  Hence
--
--   sin y - sin x ≥ 2 r² = ε² / 2 = 1/[1+ (j ⊗ j) ⊗ 1 ],
--
-- the modulus  ν n = (j ⊗ j) ⊗ 1.  Uniform continuity is sin-uc.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Arc.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-anti; 1/[1+]-half)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing)
open import Data.Real.Abstract.Root.Power F L using (1/[1+]-mul)
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Lipschitz T using (sin-uc)
open import Data.Real.Abstract.Trig.Pi.Interval T using (two; q; 0≤q; 0<q; q+q≈1; half+half)
open import Data.Real.Abstract.Trig.Pi T using (module Pis)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Sins (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#) where

  open Pis arch C cos2

  private
    -- (z + z) / 2 = z
    dbl*q : ∀ z → ((z + z) * q) ≈ z
    dbl*q z = trans (solve 2 (λ z q → (z :+ z) :* q := z :* q :+ z :* q) refl z q) (half+half z)

    -- 0 ≤ t ≤ 1  gives  t - t² ≤ sin t
    sin-lo : ∀ {t} → 0# ≤ t → t ≤ 1# → (t - (t * t)) ≤ sin t
    sin-lo {t} 0≤t t≤1 = begin
      t - (t * t)
        ≤⟨ +-mono-≤ˡ t lo ⟩
      t + (sin t - t)
        ≈⟨ solve 2 (λ t s → t :+ (s :- t) := s) refl t (sin t) ⟩
      sin t
        ∎
      where
      h : ∣ t ∣ ≤ 1#
      h = ∣∣≤-intro t≤1 (≤-trans { - t} {0#} {1#} (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤t)) (<⇒≤ 0<1))

      lo : (- (t * t)) ≤ (sin t - t)
      lo = ≤-respʳ-≈ (-‿involutive (sin t - t)) (-‿anti-≤ (∣∣≤-upper (sin-small t h)))

    -- 0 ≤ ε ≤ 1/2  gives  ε / 2 ≤ sin ε
    sin-half : ∀ {ε} → 0# ≤ ε → ε ≤ q → (ε * q) ≤ sin ε
    sin-half {ε} 0≤ε ε≤q = begin
      ε * q
        ≈˘⟨ solve 1 (λ x → (x :+ x) :- x := x) refl (ε * q) ⟩
      ((ε * q) + (ε * q)) - (ε * q)
        ≈⟨ +-cong (half+half ε) refl ⟩
      ε - (ε * q)
        ≤⟨ +-mono-≤ˡ ε (-‿anti-≤ (*-mono-≤ˡ 0≤ε ε≤q)) ⟩
      ε - (ε * ε)
        ≤⟨ sin-lo 0≤ε (≤-trans {ε} {q} {1#} ε≤q (≤-trans {q} {1#} {1#} (1/[1+]≤1 1) ≤-refl)) ⟩
      sin ε
        ∎

  -- sin is monotone on [ 0 , π/2 ]
  sin-mono-0 : ∀ {e d} → 0# ≤ e → e ≤ d → d ≤ π/2 → sin e ≤ sin d
  sin-mono-0 {e} {d} 0≤e e≤d d≤z = begin
    sin e
      ≈˘⟨ cos-π/2- e ⟩
    cos (π/2 - e)
      ≤⟨ cos-ge {π/2 - e} {π/2 - d} c≤z (∣∣≤-intro hi lo) ⟩
    cos (π/2 - d)
      ≈⟨ cos-π/2- d ⟩
    sin d
      ∎
    where
    e≤z : e ≤ π/2
    e≤z = ≤-trans {e} {d} {π/2} e≤d d≤z

    c≤z : (π/2 - e) ≤ π/2
    c≤z = ≤-trans {π/2 - e} {π/2 + 0#} {π/2}
            (+-mono-≤ˡ π/2 (≤-trans { - e} { - 0#} {0#} (-‿anti-≤ 0≤e) (≤-reflexive -0≈0)))
            (≤-reflexive (+-identityʳ π/2))

    hi : (π/2 - d) ≤ (π/2 - e)
    hi = +-mono-≤ˡ π/2 (-‿anti-≤ e≤d)

    lo : (- (π/2 - d)) ≤ (π/2 - e)
    lo = ≤-trans { - (π/2 - d)} {0#} {π/2 - e}
           (≤-trans { - (π/2 - d)} { - 0#} {0#} (-‿anti-≤ (≤⇒0≤- (≤-trans {d} {π/2} {π/2} d≤z ≤-refl))) (≤-reflexive -0≈0))
           (≤⇒0≤- e≤z)

  -- the modulus of strict increase
  ν-sin : ℕ → ℕ
  ν-sin n = ((n ⊗ 1) ⊗ (n ⊗ 1)) ⊗ 1

  sin-gap : ∀ n {x y} → x ∈[ - π/2 , π/2 ] → y ∈[ - π/2 , π/2 ] → 1/[1+ n ] ≤ (y - x) →
            1/[1+ ν-sin n ] ≤ (sin y - sin x)
  sin-gap n {x} {y} (mk∈ lox hix) (mk∈ loy hiy) h = begin
    1/[1+ ν-sin n ]
      ≈⟨ 1/[1+]-mul (j ⊗ j) 1 ⟩
    1/[1+ j ⊗ j ] * q
      ≈⟨ *-cong (1/[1+]-mul j j) refl ⟩
    (ε * ε) * q
      ≈˘⟨ rr ⟩
    (r * r) + (r * r)
      ≤⟨ +-mono-≤-≤ P P ⟩
    (cos m * sin d) + (cos m * sin d)
      ≈˘⟨ diffeq ⟩
    sin y - sin x
      ∎
    where
    j : ℕ
    j = n ⊗ 1

    ε r m d : A
    ε = 1/[1+ j ]
    r = ε * q
    m = (x + y) * q
    d = (y - x) * q

    0≤ε : 0# ≤ ε
    0≤ε = 0≤1/[1+] j

    ε≤q : ε ≤ q
    ε≤q = 1/[1+]-anti {1} {j} (ℕ.s≤s ℕ.z≤n)

    0≤r : 0# ≤ r
    0≤r = 0≤*0≤ 0≤ε 0≤q

    rr : ((r * r) + (r * r)) ≈ ((ε * ε) * q)
    rr = trans (solve 2 (λ e q → ((e :* q) :* (e :* q)) :+ ((e :* q) :* (e :* q)) := ((e :* e) :* q) :* (q :+ q)) refl ε q)
               (trans (*-cong refl q+q≈1) (*-identityʳ ((ε * ε) * q)))

    m+d≈y : (m + d) ≈ y
    m+d≈y = trans (solve 3 (λ x y q → (x :+ y) :* q :+ (y :- x) :* q := y :* (q :+ q)) refl x y q)
                  (trans (*-cong refl q+q≈1) (*-identityʳ y))

    m-d≈x : (m - d) ≈ x
    m-d≈x = trans (solve 3 (λ x y q → (x :+ y) :* q :- (y :- x) :* q := x :* (q :+ q)) refl x y q)
                  (trans (*-cong refl q+q≈1) (*-identityʳ x))

    y≤z : y ≤ π/2
    y≤z = hiy

    -x≤z : (- x) ≤ π/2
    -x≤z = ≤-respʳ-≈ (-‿involutive π/2) (-‿anti-≤ lox)

    0≤yx : 0# ≤ (y - x)
    0≤yx = ≤-trans {0#} {1/[1+ n ]} {y - x} (0≤1/[1+] n) h

    0≤d : 0# ≤ d
    0≤d = 0≤*0≤ 0≤yx 0≤q

    ε≤d : ε ≤ d
    ε≤d = begin
      ε
        ≈˘⟨ dbl*q ε ⟩
      (ε + ε) * q
        ≈⟨ *-cong (1/[1+]-half n) refl ⟩
      1/[1+ n ] * q
        ≤⟨ *-mono-≤-nonneg 0≤q h ⟩
      (y - x) * q
        ∎

    d≤z : d ≤ π/2
    d≤z = begin
      (y - x) * q
        ≤⟨ *-mono-≤-nonneg 0≤q (+-mono-≤-≤ y≤z -x≤z) ⟩
      (π/2 + π/2) * q
        ≈⟨ dbl*q π/2 ⟩
      π/2
        ∎

    c≤z : (π/2 - d) ≤ π/2
    c≤z = ≤-trans {π/2 - d} {π/2 + 0#} {π/2}
            (+-mono-≤ˡ π/2 (≤-trans { - d} { - 0#} {0#} (-‿anti-≤ 0≤d) (≤-reflexive -0≈0)))
            (≤-reflexive (+-identityʳ π/2))

    m≤c : m ≤ (π/2 - d)
    m≤c = begin
      m
        ≈˘⟨ solve 2 (λ m d → (m :+ d) :- d := m) refl m d ⟩
      (m + d) - d
        ≈⟨ +-cong m+d≈y refl ⟩
      y - d
        ≤⟨ +-mono-≤ (- d) y≤z ⟩
      π/2 - d
        ∎

    -m≤c : (- m) ≤ (π/2 - d)
    -m≤c = begin
      - m
        ≈⟨ solve 2 (λ m d → :- m := (:- (m :- d)) :- d) refl m d ⟩
      (- (m - d)) - d
        ≈⟨ +-cong (-‿cong m-d≈x) refl ⟩
      (- x) - d
        ≤⟨ +-mono-≤ (- d) -x≤z ⟩
      π/2 - d
        ∎

    sd≤cm : sin d ≤ cos m
    sd≤cm = begin
      sin d
        ≈˘⟨ cos-π/2- d ⟩
      cos (π/2 - d)
        ≤⟨ cos-ge {π/2 - d} {m} c≤z (∣∣≤-intro m≤c -m≤c) ⟩
      cos m
        ∎

    r≤sd : r ≤ sin d
    r≤sd = ≤-trans {r} {sin ε} {sin d} (sin-half 0≤ε ε≤q) (sin-mono-0 0≤ε ε≤d d≤z)

    r≤cm : r ≤ cos m
    r≤cm = ≤-trans {r} {sin d} {cos m} r≤sd sd≤cm

    P : (r * r) ≤ (cos m * sin d)
    P = ≤-trans {r * r} {cos m * r} {cos m * sin d}
          (*-mono-≤-nonneg 0≤r r≤cm)
          (*-mono-≤ˡ (≤-trans {0#} {r} {cos m} 0≤r r≤cm) r≤sd)

    diffeq : (sin y - sin x) ≈ ((cos m * sin d) + (cos m * sin d))
    diffeq = trans (+-cong (sin-cong (sym m+d≈y)) (-‿cong (sin-cong (sym m-d≈x))))
               (trans (+-cong (sin-+ m d) (-‿cong (sin-- m d)))
                 (solve 4 (λ sm cm sd cd → (sm :* cd :+ cm :* sd) :- (sm :* cd :- cm :* sd) := (cm :* sd) :+ (cm :* sd))
                    refl (sin m) (cos m) (sin d) (cos d)))

  sin-strictly-increasing : IsStrictlyIncreasing (- π/2) π/2 sin
  sin-strictly-increasing = record
    { cong   = sin-cong
    ; uc     = sin-uc arch (- π/2) π/2
    ; ν      = ν-sin
    ; strict = λ n x y x∈ y∈ h → sin-gap n x∈ y∈ h
    }
