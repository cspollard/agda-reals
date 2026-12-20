{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The natural exponential via its power series, over an Archimedean
-- Cauchy-complete ordered Heyting field with a pseudo-ordered lattice:
--
--   exp x = Σ∞ (expTerm-summable arch x)
--
-- where expTerm x 0 = 1#, expTerm x (suc n) = expTerm x n * x * 1/[1+ n ]
-- (Bishop–Bridges, Constructive Analysis, ch. 2 §5; Bridges–Vîță,
-- Techniques of Constructive Analysis, §2.3).
--
-- From the Cauchy product identity (cauchy-weight) we get the binomial
-- identity cauchy (expTerm x) (expTerm y) n ≈ expTerm (x + y) n, hence
-- exp (x + y) ≈ exp x * exp y.  A telescoping geometric inequality
-- (1 - y) * Σ[< n ] expTerm y ≤ 1 for 0 ≤ y yields (1 - y) ≤ exp (- y),
-- and cotransitivity lifts 1 + x ≤ exp x from non-negative arguments to
-- all x, constructing IsNaturalExp F exp.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Exp.Series
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.Bundles using (Poset)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete; 1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (0≤1/[1+]; 1/[1+]-anti; 1/[1+]-half)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-intro; ∣∣≤-upper; -0≈0; ∣∣≤-resp-≈; 0≤*0≤; *-mono-≤ˡ)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-*ˡ)
open import Data.Real.Abstract.Series.Convergence F L
open import Data.Real.Abstract.Series.Product F L
  using (cauchy; cauchy-product; cauchy-weight; cauchy-scaleˡ; cauchy-scaleʳ; cancel)
open import Data.Real.Abstract.Series.Standard F L using (expTerm; expTerm-summable)
open import Data.Real.Abstract.PowerSeries.Sum F L
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; mkIsNaturalExp)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

  module EQ = SetoidReasoning setoid

  e0≈1 : 1/[1+ 0 ] ≈ 1#
  e0≈1 = trans (sym (*-identityˡ 1/[1+ 0 ]))
           (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

------------------------------------------------------------------------
-- Properties of expTerm

expTerm-cong : ∀ {x y} → x ≈ y → ∀ n → expTerm x n ≈ expTerm y n
expTerm-cong _ zero    = refl
expTerm-cong h (suc n) = *-cong (*-cong (expTerm-cong h n) h) refl

expTerm-weight : ∀ x n → (fromℕ (suc n) * expTerm x (suc n)) ≈ (x * expTerm x n)
expTerm-weight x n =
  trans (solve 4 (λ g q t x → g :* ((t :* x) :* q) := (x :* t) :* (g :* q)) refl
           (fromℕ (suc n)) 1/[1+ n ] (expTerm x n) x)
        (trans (*-cong refl (1/[1+]-inverse n)) (*-identityʳ _))

expTerm-binomial : ∀ x y n → cauchy (expTerm x) (expTerm y) n ≈ expTerm (x + y) n
expTerm-binomial x y zero = trans (+-identityˡ _) (*-identityˡ 1#)
expTerm-binomial x y (suc n) =
  trans (cancel n w)
        (*-cong (trans (*-cong refl (expTerm-binomial x y n)) (*-comm (x + y) (expTerm (x + y) n))) refl)
  where
  w : (fromℕ (suc n) * cauchy (expTerm x) (expTerm y) (suc n)) ≈
      ((x + y) * cauchy (expTerm x) (expTerm y) n)
  w = EQ.begin
    fromℕ (suc n) * cauchy (expTerm x) (expTerm y) (suc n)
      EQ.≈⟨ cauchy-weight (expTerm x) (expTerm y)
              (λ j → x * expTerm x j) (λ j → y * expTerm y j)
              (expTerm-weight x) (expTerm-weight y) n ⟩
    cauchy (λ j → x * expTerm x j) (expTerm y) n + cauchy (expTerm x) (λ j → y * expTerm y j) n
      EQ.≈⟨ +-cong (cauchy-scaleˡ x (expTerm x) (expTerm y) n)
                   (cauchy-scaleʳ y (expTerm x) (expTerm y) n) ⟩
    (x * cauchy (expTerm x) (expTerm y) n) + (y * cauchy (expTerm x) (expTerm y) n)
      EQ.≈⟨ solve 3 (λ x y C → (x :* C) :+ (y :* C) := (x :+ y) :* C) refl
              x y (cauchy (expTerm x) (expTerm y) n) ⟩
    (x + y) * cauchy (expTerm x) (expTerm y) n
      EQ.∎

expTerm-nonneg : ∀ {x} → 0# ≤ x → ∀ n → 0# ≤ expTerm x n
expTerm-nonneg _     zero    = <⇒≤ 0<1
expTerm-nonneg 0≤x (suc n) = 0≤*0≤ (0≤*0≤ (expTerm-nonneg 0≤x n) 0≤x) (0≤1/[1+] n)

expTerm-0 : ∀ n → expTerm 0# (suc n) ≈ 0#
expTerm-0 n = trans (*-cong (zeroʳ (expTerm 0# n)) refl) (zeroˡ 1/[1+ n ])

geo-J : ∀ {y} → 0# ≤ y → ∀ n → (((1# - y) * (Σ[< n ] expTerm y)) + expTerm y n) ≤ 1#
geo-J {y} _   zero    = ≤-respˡ-≈ (sym (trans (+-cong (zeroʳ (1# - y)) refl) (+-identityˡ 1#))) ≤-refl
geo-J {y} 0≤y (suc n) = +-reflects-≤ (T * y) (≤-respˡ-≈ (sym ring-id) added)
  where
  S T T′ : A
  S  = Σ[< n ] expTerm y
  T  = expTerm y n
  T′ = expTerm y (suc n)

  0≤Ty : 0# ≤ (T * y)
  0≤Ty = 0≤*0≤ (expTerm-nonneg 0≤y n) 0≤y

  T′≤Ty : T′ ≤ (T * y)
  T′≤Ty = ≤-respʳ-≈ (*-identityʳ (T * y))
            (*-mono-≤ˡ 0≤Ty (≤-respʳ-≈ e0≈1 (1/[1+]-anti (ℕ.z≤n {n}))))

  added : ((((1# - y) * S) + T) + T′) ≤ (1# + (T * y))
  added = +-mono-≤-≤ (geo-J 0≤y n) T′≤Ty

  ring-id : ((((1# - y) * (S + T)) + T′) + (T * y)) ≈ ((((1# - y) * S) + T) + T′)
  ring-id = solve 4 (λ y S T T′ →
    (((con (+ 1) :- y) :* (S :+ T)) :+ T′) :+ (T :* y) := (((con (+ 1) :- y) :* S) :+ T) :+ T′)
    refl y S T T′

geo-ineq : ∀ {y} → 0# ≤ y → ∀ n → ((1# - y) * (Σ[< n ] expTerm y)) ≤ 1#
geo-ineq {y} 0≤y n = ≤-trans {(1# - y) * (Σ[< n ] expTerm y)}
                       {((1# - y) * (Σ[< n ] expTerm y)) + expTerm y n}
                       {1#}
                       (≤-respˡ-≈ (+-identityʳ ((1# - y) * (Σ[< n ] expTerm y)))
                         (+-mono-≤ˡ ((1# - y) * (Σ[< n ] expTerm y)) (expTerm-nonneg 0≤y n)))
                       (geo-J 0≤y n)

------------------------------------------------------------------------
-- The exponential over an Archimedean Cauchy-complete ordered Heyting field

module Exps (arch : IsArchimedean) (C : IsCauchyComplete) where
  open Sums arch C

  exp : A → A
  exp x = Σ∞ (expTerm-summable arch x)

  exp-series : ∀ x → Converges (expTerm x) (exp x)
  exp-series x = Σ∞-conv (expTerm-summable arch x)

  exp-cong : ∀ {x y} → x ≈ y → exp x ≈ exp y
  exp-cong h = Σ∞-cong (expTerm-summable arch _) (expTerm-summable arch _) (expTerm-cong h)

  exp-0 : exp 0# ≈ 1#
  exp-0 = Σ∞-≈ (expTerm-summable arch 0#) conv
    where
    sum0 : ∀ n → (Σ[< suc n ] expTerm 0#) ≈ 1#
    sum0 zero    = +-identityˡ 1#
    sum0 (suc n) = trans (+-cong (sum0 n) (expTerm-0 n)) (+-identityʳ 1#)

    conv : Converges (expTerm 0#) 1#
    conv k = 1 , λ where
      zero    1≤0     → ⊥-elim (ℕP.1+n≰n 1≤0)
      (suc n) _       →
        let d : ((Σ[< suc n ] expTerm 0#) - 1#) ≈ 0#
            d = trans (+-cong (sum0 n) refl) (-‿inverseʳ 1#)
        in ∣∣≤-intro (≤-respˡ-≈ (sym d) (0≤1/[1+] k))
                     (≤-respˡ-≈ (sym (trans (-‿cong d) -0≈0)) (0≤1/[1+] k))

  exp-+ : ∀ x y → exp (x + y) ≈ (exp x * exp y)
  exp-+ x y = Σ∞-≈ (expTerm-summable arch (x + y))
    (Converges-resp-≈ (expTerm-binomial x y) refl
      (cauchy-product arch (expTerm-summable arch x) (expTerm-summable arch y)
        (exp-series x) (exp-series y)))

  exp-neg-inverse : ∀ x → (exp x * exp (- x)) ≈ 1#
  exp-neg-inverse x = trans (sym (exp-+ x (- x))) (trans (exp-cong (-‿inverseʳ x)) exp-0)

  exp-nonneg : ∀ x → 0# ≤ exp x
  exp-nonneg x = ≤-respʳ-≈ (sym eq) (square-nonneg (exp (half x)))
    where
    half : A → A
    half u = u * 1/[1+ 1 ]

    half+half : ∀ u → (half u + half u) ≈ u
    half+half u = trans (sym (proj₁ distrib u 1/[1+ 1 ] 1/[1+ 1 ]))
                    (trans (*-cong refl (trans (1/[1+]-half 0) e0≈1)) (*-identityʳ u))

    eq : exp x ≈ (exp (half x) * exp (half x))
    eq = trans (exp-cong (sym (half+half x))) (exp-+ (half x) (half x))

  1+≤exp-nonneg : ∀ {x} → 0# ≤ x → (1# + x) ≤ exp x
  1+≤exp-nonneg {x} 0≤x = limit-≤ arch {lin} {expTerm x} conv (exp-series x) pw
    where
    lin : ℕ → A
    lin zero          = 1#
    lin (suc zero)    = x
    lin (suc (suc _)) = 0#

    sum-lin : ∀ n → (Σ[< suc (suc n) ] lin) ≈ (1# + x)
    sum-lin zero    = +-cong (+-identityˡ 1#) refl
    sum-lin (suc n) = trans (+-cong (sum-lin n) refl) (+-identityʳ (1# + x))

    conv : Converges lin (1# + x)
    conv k = 2 , λ where
      zero          2≤0 → ⊥-elim (ℕP.1+n≰n (ℕP.≤-trans (ℕP.n≤1+n 1) 2≤0))
      (suc zero)    2≤1 → ⊥-elim (ℕP.1+n≰n (ℕP.≤-pred 2≤1))
      (suc (suc n)) _   →
        let d : ((Σ[< suc (suc n) ] lin) - (1# + x)) ≈ 0#
            d = trans (+-cong (sum-lin n) refl) (-‿inverseʳ (1# + x))
        in ∣∣≤-intro (≤-respˡ-≈ (sym d) (0≤1/[1+] k))
                     (≤-respˡ-≈ (sym (trans (-‿cong d) -0≈0)) (0≤1/[1+] k))

    pw : ∀ i → lin i ≤ expTerm x i
    pw zero          = ≤-refl
    pw (suc zero)    = ≤-respʳ-≈ (sym (trans (*-cong (*-identityˡ x) e0≈1) (*-identityʳ x))) ≤-refl
    pw (suc (suc n)) = expTerm-nonneg 0≤x (suc (suc n))

  geo-exp : ∀ {y} → 0# ≤ y → ((1# - y) * exp y) ≤ 1#
  geo-exp {y} 0≤y = arch-≤ arch step
    where
    step : ∀ k → ((1# - y) * exp y) ≤ (1# + 1/[1+ k ])
    step k = begin
      (1# - y) * exp y
        ≈˘⟨ solve 2 (λ p q → (q :- p) :+ p := q) refl (Σ[< n ] (λ i → (1# - y) * expTerm y i)) ((1# - y) * exp y) ⟩
      (((1# - y) * exp y) - (Σ[< n ] (λ i → (1# - y) * expTerm y i))) + (Σ[< n ] (λ i → (1# - y) * expTerm y i))
        ≤⟨ +-mono-≤-≤ err (≤-respˡ-≈ (sym (Σ-*ˡ (1# - y) (expTerm y) n)) (geo-ineq 0≤y n)) ⟩
      1/[1+ k ] + 1#
        ≈⟨ +-comm (1/[1+ k ]) 1# ⟩
      1# + 1/[1+ k ]
        ∎
      where
      cf : Converges (λ i → (1# - y) * expTerm y i) ((1# - y) * exp y)
      cf = Converges-*ˡ arch (1# - y) (exp-series y)

      n : ℕ
      n = proj₁ (cf k)

      err : (((1# - y) * exp y) - (Σ[< n ] (λ i → (1# - y) * expTerm y i))) ≤ 1/[1+ k ]
      err = ≤-respˡ-≈ (solve 2 (λ S l → :- (S :- l) := l :- S) refl
                        (Σ[< n ] (λ i → (1# - y) * expTerm y i)) ((1# - y) * exp y))
              (∣∣≤-upper (proj₂ (cf k) n ℕP.≤-refl))

  1-y≤exp-neg : ∀ {y} → 0# ≤ y → (1# - y) ≤ exp (- y)
  1-y≤exp-neg {y} 0≤y =
    ≤-respˡ-≈
      (trans (*-assoc (1# - y) (exp y) (exp (- y)))
        (trans (*-cong refl (exp-neg-inverse y)) (*-identityʳ (1# - y))))
      (≤-respʳ-≈ (*-identityˡ (exp (- y)))
        (*-mono-≤-nonneg (exp-nonneg (- y)) (geo-exp 0≤y)))

  1+≤exp : ∀ x → (1# + x) ≤ exp x
  1+≤exp x h = [ neg-branch , pos-branch ]′ (cotrans h 1#)
    where
    pos-branch : 1# < (1# + x) → ⊥
    pos-branch 1<1+x = 1+≤exp-nonneg (<⇒≤ 0<x) h
      where
      0<x : 0# < x
      0<x = +-reflects-< 1# (<-respˡ-≈ (sym (+-identityˡ 1#)) (<-respʳ-≈ (+-comm 1# x) 1<1+x))

    neg-branch : exp x < 1# → ⊥
    neg-branch e<1 = ≤-respˡ-≈ (+-cong refl (-‿involutive x))
                       (≤-respʳ-≈ (exp-cong (-‿involutive x)) (1-y≤exp-neg 0≤-x)) h
      where
      0≤-x : 0# ≤ (- x)
      0≤-x -x<0 = asym e<1 (<-≤-trans 1<1+x (1+≤exp-nonneg (<⇒≤ 0<x)))
        where
        0<x : 0# < x
        0<x = <-respʳ-≈ (-‿involutive x) (<0⇒0<- -x<0)

        1<1+x : 1# < (1# + x)
        1<1+x = <-respˡ-≈ (+-identityʳ 1#) (+-mono-<ˡ 1# 0<x)

  isNaturalExp : IsNaturalExp F exp
  isNaturalExp = mkIsNaturalExp exp-cong exp-+ 1+≤exp

  open IsNaturalExp isNaturalExp public using (isExp; exp-mono-<; exp-reflects-<)
  open import Data.Real.Abstract.Exp.Properties isExp public using (exp-pos)
