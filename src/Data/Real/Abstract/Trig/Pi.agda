{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- π (PLAN.md M17d), over an Archimedean Cauchy-complete ordered Heyting
-- field, from any IsTrig with  cos 2 < 0  (Trig.Series.Bounds proves it
-- for the series model).  Following Bishop–Bridges only in spirit: the
-- classical definition of π/2 as the least zero of cos is replaced by the
-- unique zero of cos in [ 1 , 2 ], which exists constructively by the
-- exact intermediate value theorem (Inverse.exact-ivt) for - cos, strictly
-- increasing there (Trig.Pi.Interval).
--
--   π/2                the zero;  π = π/2 + π/2;  2 < π < 4
--   π/2-unique         any zero of cos in [ 1 , 2 ] is π/2 (so π is independent of proofs)
--   cos (π/2) ≈ 0, sin (π/2) ≈ 1
--   sin (x + π/2) ≈ cos x,  cos (x + π/2) ≈ - sin x,  sin (π/2 - x) ≈ cos x,  cos (π/2 - x) ≈ sin x
--   sin π ≈ 0, cos π ≈ - 1,  sin (π - x) ≈ sin x,  cos (π - x) ≈ - cos x
--   sin (x + π + π) ≈ sin x,  cos (x + π + π) ≈ cos x
--   cos-pos            ∣ x ∣ < π/2  →  0 < cos x
--   cos-ge             ∣ x ∣ ≤ c ≤ π/2  →  cos c ≤ cos x   (cos decreases on [ 0 , π/2 ])
--
-- cos-pos and cos-ge are the forms stages e and f need: tan on
-- [ - c , c ] with c < π/2 has cos x ≥ cos c > 0, and sin y - sin x =
-- 2 cos m sin d with ∣ m ∣ ≤ π/2 - d has cos m ≥ cos (π/2 - d) = sin d.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Pi
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]≤1; 1/[1+]-half)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Inverse F L
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Lipschitz T
open import Data.Real.Abstract.Trig.Pi.Interval T
open IsPseudoOrderedLattice L using (⊔-<-split)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Pis (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#) where

  open Facts arch cos2

  private
    S : IsStrictlyIncreasing 1# two (λ x → - cos x)
    S = -cos-increasing

    1∈ : 1# ∈[ 1# , two ]
    1∈ = mk∈ ≤-refl (<⇒≤ 1<2)

    2∈ : two ∈[ 1# , two ]
    2∈ = mk∈ (<⇒≤ 1<2) ≤-refl

    sol : Σ[ x ∈ A ] (x ∈[ 1# , two ] × ((- cos x) ≈ 0#))
    sol = exact-ivt arch S C (<⇒≤ 1<2) {0#}
            (≤-respʳ-≈ -0≈0 (-‿anti-≤ (<⇒≤ 0<cos1)))
            (<⇒≤ (<0⇒0<- cos2))

  π/2 : A
  π/2 = proj₁ sol

  π/2∈ : π/2 ∈[ 1# , two ]
  π/2∈ = proj₁ (proj₂ sol)

  private
    fz0 : (- cos π/2) ≈ 0#
    fz0 = proj₂ (proj₂ sol)

  cos-π/2 : cos π/2 ≈ 0#
  cos-π/2 = trans (sym (-‿involutive (cos π/2))) (trans (-‿cong fz0) -0≈0)

  π/2-unique : ∀ {w} → w ∈[ 1# , two ] → cos w ≈ 0# → w ≈ π/2
  π/2-unique {w} w∈ cw0 = injective arch S w∈ π/2∈ (trans (-‿cong cw0) (trans -0≈0 (sym fz0)))

  sin-π/2 : sin π/2 ≈ 1#
  sin-π/2 = ≤-antisym {sin π/2} {1#} (∣∣≤-lower (∣sin∣≤1 π/2)) not<1
    where
    0<s : 0# < sin π/2
    0<s = <-≤-trans {0#} {1/[1+ 3 ]} {sin π/2} (0<1/[1+] 3) (sin-low π/2∈)

    cc0 : (cos π/2 * cos π/2) ≈ 0#
    cc0 = trans (*-cong cos-π/2 cos-π/2) (zeroˡ 0#)

    ss≈1 : (sin π/2 * sin π/2) ≈ 1#
    ss≈1 = trans (sym (+-identityʳ _)) (trans (+-cong refl (sym cc0)) (sin²+cos² π/2))

    not<1 : ¬ sin π/2 < 1#
    not<1 s<1 = irrefl ss≈1 (<-trans (*-mono-<-pos {sin π/2} {1#} {sin π/2} 0<s s<1)
                                     (<-respˡ-≈ (sym (*-identityˡ (sin π/2))) s<1))

  1<π/2 : 1# < π/2
  1<π/2 = reflect-< arch S π/2∈ 1∈ (<-respʳ-≈ (sym fz0) (0<⇒-<0 0<cos1))

  π/2<2 : π/2 < two
  π/2<2 = reflect-< arch S 2∈ π/2∈ (<-respˡ-≈ (sym fz0) (<0⇒0<- cos2))

  π : A
  π = π/2 + π/2

  2<π : two < π
  2<π = +-mono-<-≤ 1<π/2 (<⇒≤ 1<π/2)

  π<4 : π < (two + two)
  π<4 = +-mono-<-≤ π/2<2 (<⇒≤ π/2<2)

  sin-+π/2 : ∀ x → sin (x + π/2) ≈ cos x
  sin-+π/2 x = trans (sin-+ x π/2)
    (trans (+-cong (*-cong refl cos-π/2) (*-cong refl sin-π/2))
      (trans (+-cong (zeroʳ (sin x)) (*-identityʳ (cos x))) (+-identityˡ (cos x))))

  cos-+π/2 : ∀ x → cos (x + π/2) ≈ (- sin x)
  cos-+π/2 x = trans (cos-+ x π/2)
    (trans (+-cong (*-cong refl cos-π/2) (-‿cong (*-cong refl sin-π/2)))
      (trans (+-cong (zeroʳ (cos x)) (-‿cong (*-identityʳ (sin x)))) (+-identityˡ (- sin x))))

  sin-π/2- : ∀ x → sin (π/2 - x) ≈ cos x
  sin-π/2- x = trans (sin-- π/2 x)
    (trans (+-cong (*-cong sin-π/2 refl) (-‿cong (*-cong cos-π/2 refl)))
      (trans (+-cong (*-identityˡ (cos x)) (-‿cong (zeroˡ (sin x)))) (trans (+-cong refl -0≈0) (+-identityʳ (cos x)))))

  cos-π/2- : ∀ x → cos (π/2 - x) ≈ sin x
  cos-π/2- x = trans (cos-- π/2 x)
    (trans (+-cong (*-cong cos-π/2 refl) (*-cong sin-π/2 refl))
      (trans (+-cong (zeroˡ (cos x)) (*-identityˡ (sin x))) (+-identityˡ (sin x))))

  sin-π : sin π ≈ 0#
  sin-π = trans (sin-double π/2)
    (trans (+-cong (*-cong refl cos-π/2) (*-cong refl cos-π/2)) (trans (+-cong (zeroʳ _) (zeroʳ _)) (+-identityˡ 0#)))

  cos-π : cos π ≈ (- 1#)
  cos-π = trans (cos-double π/2)
    (trans (+-cong (*-cong cos-π/2 cos-π/2) (-‿cong (*-cong sin-π/2 sin-π/2)))
      (trans (+-cong (zeroˡ 0#) (-‿cong (*-identityˡ 1#))) (+-identityˡ (- 1#))))

  sin-π- : ∀ x → sin (π - x) ≈ sin x
  sin-π- x = trans (sin-- π x)
    (trans (+-cong (*-cong sin-π refl) (-‿cong (*-cong cos-π refl)))
      (solve 2 (λ c s → (con (+ 0) :* c) :- ((:- con (+ 1)) :* s) := s) refl (cos x) (sin x)))

  cos-π- : ∀ x → cos (π - x) ≈ (- cos x)
  cos-π- x = trans (cos-- π x)
    (trans (+-cong (*-cong cos-π refl) (*-cong sin-π refl))
      (solve 2 (λ c s → ((:- con (+ 1)) :* c) :+ (con (+ 0) :* s) := :- c) refl (cos x) (sin x)))

  sin-+π : ∀ x → sin (x + π) ≈ (- sin x)
  sin-+π x = trans (sin-+ x π)
    (trans (+-cong (*-cong refl cos-π) (*-cong refl sin-π))
      (solve 2 (λ s c → (s :* :- con (+ 1)) :+ (c :* con (+ 0)) := :- s) refl (sin x) (cos x)))

  cos-+π : ∀ x → cos (x + π) ≈ (- cos x)
  cos-+π x = trans (cos-+ x π)
    (trans (+-cong (*-cong refl cos-π) (-‿cong (*-cong refl sin-π)))
      (solve 2 (λ c s → (c :* :- con (+ 1)) :- (s :* con (+ 0)) := :- c) refl (cos x) (sin x)))

  sin-periodic : ∀ x → sin ((x + π) + π) ≈ sin x
  sin-periodic x = trans (sin-+π (x + π)) (trans (-‿cong (sin-+π x)) (-‿involutive (sin x)))

  cos-periodic : ∀ x → cos ((x + π) + π) ≈ cos x
  cos-periodic x = trans (cos-+π (x + π)) (trans (-‿cong (cos-+π x)) (-‿involutive (cos x)))

  ----------------------------------------------------------------------
  -- Positivity of cos on (- π/2 , π/2)

  private
    u w : A
    u = 1/[1+ 3 ]
    w = 1# + u

    0≤u : 0# ≤ u
    0≤u = 0≤1/[1+] 3

    0<u : 0# < u
    0<u = 0<1/[1+] 3

    0<w : 0# < w
    0<w = 0<+0< 0<1 0<u

    1<w : 1# < w
    1<w = <-respˡ-≈ (+-identityʳ 1#) (+-mono-<ˡ 1# 0<u)

    4u≈1 : ((u + u) + (u + u)) ≈ 1#
    4u≈1 = trans (+-cong (1/[1+]-half 1) (1/[1+]-half 1)) q+q≈1

    -- (5/4)² < 2
    ww<2 : (w * w) < two
    ww<2 = ≤-<-trans {w * w} {1# + ((u + u) + u)} {two} le lt
      where
      le : (w * w) ≤ (1# + ((u + u) + u))
      le = begin
        w * w
          ≈⟨ solve 1 (λ u → (con (+ 1) :+ u) :* (con (+ 1) :+ u) := con (+ 1) :+ ((u :+ u) :+ u :* u)) refl u ⟩
        1# + ((u + u) + (u * u))
          ≤⟨ +-mono-≤ˡ 1# (+-mono-≤ˡ (u + u) (≤-respʳ-≈ (*-identityʳ u) (*-mono-≤ˡ 0≤u (1/[1+]≤1 3)))) ⟩
        1# + ((u + u) + u)
          ∎

      lt : (1# + ((u + u) + u)) < two
      lt = <-respʳ-≈ (+-cong refl 4u≈1)
             (+-mono-<ˡ 1# (+-mono-<ˡ (u + u) (<-respˡ-≈ (+-identityʳ u) (+-mono-<ˡ u 0<u))))

    pos-mid : ∀ {y} → 1# < y → y < π/2 → 0# < cos y
    pos-mid {y} 1<y y<z = <-respʳ-≈ (-‿involutive (cos y)) (<0⇒0<- (<-respʳ-≈ fz0 (strict-< arch S π/2∈ y∈ y<z)))
      where
      y∈ : y ∈[ 1# , two ]
      y∈ = mk∈ (<⇒≤ 1<y) (<⇒≤ (<-trans y<z π/2<2))

    pos-small : ∀ {x} → ∣ x ∣ < w → 0# < cos x
    pos-small {x} h = <-≤-trans {0#} {1# - ((x * x) * q)} {cos x} 0<1-xxq (cos-lower arch x)
      where
      xx≈ : (x * x) ≈ (∣ x ∣ * ∣ x ∣)
      xx≈ = trans (sym (≤-antisym (∣∣≤-nonneg (square-nonneg x)) (x≤∣x∣ (x * x)))) (∣x*y∣≈∣x∣*∣y∣ x x)

      xx<ww : (x * x) < (w * w)
      xx<ww = <-respˡ-≈ (sym xx≈)
                (≤-<-trans {∣ x ∣ * ∣ x ∣} {∣ x ∣ * w} {w * w} (*-mono-≤ˡ (0≤∣x∣ x) (<⇒≤ h)) (*-mono-<-pos 0<w h))

      xxq<1 : ((x * x) * q) < 1#
      xxq<1 = <-respʳ-≈ two*q≈1 (*-mono-<-pos 0<q (<-trans xx<ww ww<2))

      0<1-xxq : 0# < (1# - ((x * x) * q))
      0<1-xxq = Equivalence.to (y<x⇔0<x-y {1#} {(x * x) * q}) xxq<1

  cos-pos : ∀ {x} → ∣ x ∣ < π/2 → 0# < cos x
  cos-pos {x} h = [ big , pos-small ]′ (cotrans 1<w ∣ x ∣)
    where
    big : 1# < ∣ x ∣ → 0# < cos x
    big 1<∣x∣ = [ (λ 1<x → pos-mid 1<x (≤-<-trans {x} {∣ x ∣} {π/2} (x≤∣x∣ x) h))
                , (λ 1<-x → <-respʳ-≈ (cos-neg x) (pos-mid 1<-x (≤-<-trans { - x} {∣ x ∣} {π/2} (-x≤∣x∣ x) h)))
                ]′ (⊔-<-split 1<∣x∣)

  ----------------------------------------------------------------------
  -- cos decreases on [ 0 , π/2 ]:  cos c - cos x = 2 sin m sin d  with
  -- m = (c + x) / 2 and d = (c - x) / 2 in [ 0 , c ]

  cos-ge : ∀ {c x} → c ≤ π/2 → ∣ x ∣ ≤ c → cos c ≤ cos x
  cos-ge {c} {x} c≤z h = begin
    cos c
      ≈˘⟨ cos-cong m+d ⟩
    cos (m + d)
      ≈⟨ cos-+ m d ⟩
    (cos m * cos d) - (sin m * sin d)
      ≤⟨ +-mono-≤ˡ (cos m * cos d) (≤-trans { - (sin m * sin d)} {0#} {sin m * sin d} (≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤P)) 0≤P) ⟩
    (cos m * cos d) + (sin m * sin d)
      ≈˘⟨ cos-- m d ⟩
    cos (m - d)
      ≈⟨ cos-cong m-d ⟩
    cos x
      ∎
    where
    lo : (- c) ≤ x
    lo = ≤-respʳ-≈ (-‿involutive x) (-‿anti-≤ (∣∣≤-upper h))

    hi : x ≤ c
    hi = ∣∣≤-lower h

    c≤2 : c ≤ two
    c≤2 = ≤-trans {c} {π/2} {two} c≤z (<⇒≤ π/2<2)

    m d : A
    m = (c + x) * q
    d = (c - x) * q

    m+d : (m + d) ≈ c
    m+d = trans (solve 3 (λ c x q → (c :+ x) :* q :+ (c :- x) :* q := c :* (q :+ q)) refl c x q)
                (trans (*-cong refl q+q≈1) (*-identityʳ c))

    m-d : (m - d) ≈ x
    m-d = trans (solve 3 (λ c x q → (c :+ x) :* q :- (c :- x) :* q := x :* (q :+ q)) refl c x q)
                (trans (*-cong refl q+q≈1) (*-identityʳ x))

    cc≈ : ((c + c) * q) ≈ c
    cc≈ = trans (solve 2 (λ c q → (c :+ c) :* q := c :* q :+ c :* q) refl c q) (half+half c)

    0≤m : 0# ≤ m
    0≤m = 0≤*0≤ (≤-respʳ-≈ (solve 2 (λ x c → x :- :- c := c :+ x) refl x c) (≤⇒0≤- lo)) 0≤q

    0≤d : 0# ≤ d
    0≤d = 0≤*0≤ (≤⇒0≤- hi) 0≤q

    m≤c : m ≤ c
    m≤c = ≤-respʳ-≈ cc≈ (*-mono-≤-nonneg 0≤q (+-mono-≤ˡ c hi))

    d≤c : d ≤ c
    d≤c = ≤-respʳ-≈ cc≈ (*-mono-≤-nonneg 0≤q (+-mono-≤ˡ c (≤-respʳ-≈ (-‿involutive c) (-‿anti-≤ lo))))

    0≤P : 0# ≤ (sin m * sin d)
    0≤P = 0≤*0≤ (sin-nonneg 0≤m (≤-trans {m} {c} {two} m≤c c≤2)) (sin-nonneg 0≤d (≤-trans {d} {c} {two} d≤c c≤2))
