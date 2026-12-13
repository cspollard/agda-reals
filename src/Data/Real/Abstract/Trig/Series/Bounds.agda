{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Numerical bounds for the series model (PLAN.md M17d): cos 2 < 0.
--
-- The model needs one fact that the abstract structure cannot give, an
-- upper bound for cos 1.  The ratio tail exp-tail at index 4 (for the
-- series of ct 1, whose terms are 1, 0, - 1/2, 0, ...) gives
--
--   cos 1 ≤ Σ[< 4 ] ct 1 + 2 * expTerm 1 4 ≤ (1 - 1/2) + 2 * (1/2 * 1/2 * 1/4)
--         = 5/8   (the true value is 0.540...),
--
-- and with cos 1 ≥ 1/2 (cos-lower) and cos 2 = 2 (cos 1)² - 1 one gets
-- cos 2 ≤ 2 (5/8)² - 1 = - 7/32 < 0.  With u = 1/[1+ 3] = 1/4 (so that
-- 4 u ≈ 1, the only numerical relation used) the last step is a ideal-idnomial
-- identity modulo 4 u - 1:  2 B² - 1 = - 14 u³ + (4 u - 1) R(u) for
-- B = 1 - 2 u + 8 u³, found with a computer algebra system and checked by
-- the ring solver.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Trig.Series.Bounds
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]-anti; 1/[1+]-half; 1/[1+]≤1)
open import Data.Real.Abstract.Series.Base F L
open import Data.Real.Abstract.Series.Standard F L using (expTerm; expTerm-∣∣≤)
open import Data.Real.Abstract.Trig.Series.Terms F L
open import Data.Real.Abstract.Trig.Series F L
open import Data.Real.Abstract.Trig.Structures using (IsTrig)
import Data.Nat.Properties as ℕP

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Bounds (arch : IsArchimedean) (C : IsCauchyComplete) where

  open Trigs arch C
  open import Data.Real.Abstract.Trig.Properties isTrig
  open import Data.Real.Abstract.Trig.Lipschitz isTrig

  private
    -- the numeral n as the ring solver reads it (1 is 1#, then add 1# on the right)
    cc : ℕ → A
    cc zero          = 0#
    cc (suc zero)    = 1#
    cc (suc (suc n)) = cc (suc n) + 1#

    0<cc : ∀ n → 0# < cc (suc n)
    0<cc zero    = 0<1
    0<cc (suc n) = 0<+0< (0<cc n) 0<1

    fromℕ-cc : ∀ n → fromℕ n ≈ cc n
    fromℕ-cc zero          = refl
    fromℕ-cc (suc zero)    = +-identityʳ 1#
    fromℕ-cc (suc (suc n)) = trans (+-cong refl (fromℕ-cc (suc n))) (+-comm 1# (cc (suc n)))

    u q2 q3 p1 : A
    u  = 1/[1+ 3 ]
    q2 = 1/[1+ 1 ]
    q3 = 1/[1+ 2 ]
    p1 = 1/[1+ 0 ]

    0≤u : 0# ≤ u
    0≤u = 0≤1/[1+] 3

    0<u : 0# < u
    0<u = 0<1/[1+] 3

    0≤q2 : 0# ≤ q2
    0≤q2 = 0≤1/[1+] 1

    p1≈1 : p1 ≈ 1#
    p1≈1 = trans (sym (*-identityˡ p1)) (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

    q2≈2u : q2 ≈ (u + u)
    q2≈2u = sym (1/[1+]-half 1)

    h4 : (cc 4 * u) ≈ 1#
    h4 = trans (*-cong (sym (fromℕ-cc 4)) refl) (1/[1+]-inverse 3)

    h0 : ((cc 4 * u) - 1#) ≈ 0#
    h0 = trans (+-cong h4 refl) (-‿inverseʳ 1#)

    -- the bound B (u) = 1 - 2 u + 8 u³
    B : A
    B = (1# - (u + u)) + (cc 2 * (((u + u) * (u + u)) * u))

    -- the first terms of the cosine series of 1
    c1≈0 : ct 1# 1 ≈ 0#
    c1≈0 = trans (*-cong (trans (*-cong -0≈0 refl) (zeroˡ 1#)) refl) (zeroˡ p1)

    s1≈1 : st 1# 1 ≈ 1#
    s1≈1 = trans (*-cong (*-identityˡ 1#) p1≈1) (*-identityˡ 1#)

    c2≈ : ct 1# 2 ≈ (- q2)
    c2≈ = trans (*-cong (*-cong (-‿cong s1≈1) refl) refl)
                (solve 1 (λ q → ((:- con (+ 1)) :* con (+ 1)) :* q := :- q) refl q2)

    s2≈0 : st 1# 2 ≈ 0#
    s2≈0 = trans (*-cong (*-cong c1≈0 refl) refl) (trans (*-cong (zeroˡ 1#) refl) (zeroˡ q2))

    c3≈0 : ct 1# 3 ≈ 0#
    c3≈0 = trans (*-cong (*-cong (-‿cong s2≈0) refl) refl)
                 (trans (*-cong (trans (*-cong -0≈0 refl) (zeroˡ 1#)) refl) (zeroˡ q3))

    Σ4 : (Σ[< 4 ] ct 1#) ≈ (1# - q2)
    Σ4 = trans (+-cong (+-cong (+-cong refl c1≈0) c2≈) c3≈0)
               (solve 1 (λ q → (((con (+ 0) :+ con (+ 1)) :+ con (+ 0)) :+ :- q) :+ con (+ 0) := con (+ 1) :- q) refl q2)

    ∣1∣≤1 : ∣ 1# ∣ ≤ 1#
    ∣1∣≤1 = ∣∣≤-nonneg (<⇒≤ 0<1)

    h1 : ∣ ∣ 1# ∣ ∣ ≤ 1#
    h1 = ∣∣≤-mono (∣∣≤-nonneg (0≤∣x∣ 1#)) ∣1∣≤1

    tail : ∣ cos 1# - (Σ[< 4 ] ct 1#) ∣ ≤ (fromℕ 2 * ∣ expTerm (∣ 1# ∣) 4 ∣)
    tail = exp-tail arch 1# ∣1∣≤1 (ct 1#) (λ i → proj₁ (terms-∣∣≤ 1# i)) (cos-conv 1#) {4} (ℕ.s≤s (ℕ.s≤s ℕ.z≤n))

    ex : expTerm 1# 4 ≈ (((p1 * q2) * q3) * u)
    ex = solve 4 (λ p q r s → (((((((con (+ 1) :* con (+ 1)) :* p) :* con (+ 1)) :* q) :* con (+ 1)) :* r) :* con (+ 1)) :* s
                              := ((p :* q) :* r) :* s) refl p1 q2 q3 u

    ex′ : expTerm 1# 4 ≈ ((q2 * q3) * u)
    ex′ = trans ex (*-cong (*-cong (trans (*-cong p1≈1 refl) (*-identityˡ q2)) refl) refl)

    q3≤q2 : q3 ≤ q2
    q3≤q2 = 1/[1+]-anti {1} {2} (ℕ.s≤s ℕ.z≤n)

    e4≤ : ∣ expTerm (∣ 1# ∣) 4 ∣ ≤ (((u + u) * (u + u)) * u)
    e4≤ = begin
      ∣ expTerm (∣ 1# ∣) 4 ∣
        ≤⟨ expTerm-∣∣≤ {∣ 1# ∣} {1#} h1 4 ⟩
      expTerm 1# 4
        ≈⟨ ex′ ⟩
      (q2 * q3) * u
        ≤⟨ *-mono-≤-nonneg 0≤u (*-mono-≤ˡ 0≤q2 q3≤q2) ⟩
      (q2 * q2) * u
        ≈⟨ *-cong (*-cong q2≈2u q2≈2u) refl ⟩
      ((u + u) * (u + u)) * u
        ∎

  cos1≤B : cos 1# ≤ B
  cos1≤B = begin
    cos 1#
      ≈˘⟨ x-y+y≈x (cos 1#) (Σ[< 4 ] ct 1#) ⟩
    (cos 1# - (Σ[< 4 ] ct 1#)) + (Σ[< 4 ] ct 1#)
      ≤⟨ +-mono-≤ (Σ[< 4 ] ct 1#) (∣∣≤-lower tail) ⟩
    (fromℕ 2 * ∣ expTerm (∣ 1# ∣) 4 ∣) + (Σ[< 4 ] ct 1#)
      ≤⟨ +-mono-≤-≤ (≤-trans {fromℕ 2 * ∣ expTerm (∣ 1# ∣) 4 ∣} {fromℕ 2 * (((u + u) * (u + u)) * u)} {cc 2 * (((u + u) * (u + u)) * u)}
          (*-mono-≤ˡ (0≤fromℕ 2) e4≤) (≤-reflexive (*-cong (fromℕ-cc 2) refl))) (≤-reflexive Σ4) ⟩
    (cc 2 * (((u + u) * (u + u)) * u)) + (1# - q2)
      ≈⟨ trans (+-comm _ _) (+-cong (+-cong refl (-‿cong q2≈2u)) refl) ⟩
    B
      ∎

  private
    -- cos 1 ≥ 1/2 ≥ 0
    0≤cos1 : 0# ≤ cos 1#
    0≤cos1 = begin
      0#
        ≤⟨ ≤⇒0≤- {q2} {1#} (1/[1+]≤1 1) ⟩
      1# - q2
        ≈⟨ +-cong refl (-‿cong (sym (trans (*-cong (*-identityˡ 1#) refl) (*-identityˡ q2)))) ⟩
      1# - ((1# * 1#) * q2)
        ≤⟨ cos-lower arch 1# ⟩
      cos 1#
        ∎

    ideal-id : (((B * B) + (B * B)) - 1#) ≈ (- (cc 14 * ((u * u) * u)))
    ideal-id = trans (solve 1 (λ u → ((((con (+ 1) :- (u :+ u)) :+ (con (+ 2) :* (((u :+ u) :* (u :+ u)) :* u)))
                                  :* ((con (+ 1) :- (u :+ u)) :+ (con (+ 2) :* (((u :+ u) :* (u :+ u)) :* u))))
                                  :+ (((con (+ 1) :- (u :+ u)) :+ (con (+ 2) :* (((u :+ u) :* (u :+ u)) :* u)))
                                  :* ((con (+ 1) :- (u :+ u)) :+ (con (+ 2) :* (((u :+ u) :* (u :+ u)) :* u))))) :- con (+ 1)
                                  := :- (con (+ 14) :* ((u :* u) :* u))
                                     :+ ((con (+ 4) :* u :- con (+ 1))
                                         :* (con (+ 32) :* (u :* u :* u :* u :* u) :+ con (+ 8) :* (u :* u :* u :* u)
                                             :- con (+ 14) :* (u :* u :* u) :+ con (+ 8) :* (u :* u) :+ con (+ 4) :* u :- con (+ 1))))
                  refl u)
                (trans (+-cong refl (trans (*-cong h0 refl) (zeroˡ _))) (+-identityʳ _))

  cos-2<0 : cos (1# + 1#) < 0#
  cos-2<0 = ≤-<-trans {cos (1# + 1#)} {(- (cc 14 * ((u * u) * u)))} {0#} le
                      (0<⇒-<0 (*-pos (0<cc 13) (*-pos (*-pos 0<u 0<u) 0<u)))
    where
    0≤B : 0# ≤ B
    0≤B = ≤-trans {0#} {cos 1#} {B} 0≤cos1 cos1≤B

    sq : (cos 1# * cos 1#) ≤ (B * B)
    sq = ≤-trans {cos 1# * cos 1#} {B * cos 1#} {B * B}
           (*-mono-≤-nonneg 0≤cos1 cos1≤B) (*-mono-≤ˡ 0≤B cos1≤B)

    le : cos (1# + 1#) ≤ (- (cc 14 * ((u * u) * u)))
    le = begin
      cos (1# + 1#)
        ≈⟨ cos-double-cos 1# ⟩
      ((cos 1# * cos 1#) + (cos 1# * cos 1#)) - 1#
        ≤⟨ +-mono-≤ (- 1#) (+-mono-≤-≤ sq sq) ⟩
      ((B * B) + (B * B)) - 1#
        ≈⟨ ideal-id ⟩
      - (cc 14 * ((u * u) * u))
        ∎
