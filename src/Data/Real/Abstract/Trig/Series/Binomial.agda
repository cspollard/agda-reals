{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The binomial identity for the sine and cosine terms:
--
--   ReQ x y n = Σ[ i ≤ n ] (ct x i * ct y (n - i) - st x i * st y (n - i)) = ct (x + y) n
--   ImQ x y n = Σ[ i ≤ n ] (ct x i * st y (n - i) + st x i * ct y (n - i)) = st (x + y) n
--
-- i.e. the real and imaginary parts of the product of the series of (i x)^n / n!
-- and (i y)^n / n! have the terms of (i (x + y))^n / n!.  No factorial and no
-- binomial coefficients: by induction on n, multiplying by n + 1.  The key is
-- cauchy-weight: if (j + 1) f (j + 1) = α j and (j + 1) g (j + 1) = β j, then
--
--   (n + 1) * cauchy f g (n + 1) = cauchy α g n + cauchy f β n
--
-- (weigh the i-th term by n + 1 = i + (n + 1 - i); the first part shifts f, the
-- second shifts g).  With α = - x * st x, β = ..., the four cauchy products give
-- (n + 1) ReQ (n + 1) = - (x + y) ImQ n and (n + 1) ImQ (n + 1) = (x + y) ReQ n,
-- the recursion of ct (x + y) and st (x + y) with the division cleared.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Trig.Series.Binomial
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Field.Abs F L using (-0≈0)
open import Data.Real.Abstract.Series.Product F L
  using (cauchy)
open import Data.Real.Abstract.Series.Product F L public
  using (Σ-shift; cauchy-scaleˡ; cauchy-scaleʳ; fromℕ-≡; cauchy-weight; cancel)
open import Data.Real.Abstract.Trig.Series.Terms F L
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

module EQ = SetoidReasoning setoid

open import Data.Real.Abstract.Solver.Ring CR

-- the real and imaginary parts of the Cauchy product of the series of x and y
ReQ ImQ : A → A → ℕ → A
ReQ x y n = cauchy (ct x) (ct y) n - cauchy (st x) (st y) n
ImQ x y n = cauchy (ct x) (st y) n + cauchy (st x) (ct y) n

-- it is the series of x + y
binomial : ∀ x y n → (ReQ x y n ≈ ct (x + y) n) × (ImQ x y n ≈ st (x + y) n)
binomial x y zero =
  trans (+-cong (trans (+-identityˡ _) (*-identityˡ 1#)) (-‿cong (trans (+-identityˡ _) (zeroˡ 0#))))
        (trans (+-cong refl -0≈0) (+-identityʳ 1#)) ,
  trans (+-cong (trans (+-identityˡ _) (zeroʳ 1#)) (trans (+-identityˡ _) (zeroˡ 1#))) (+-identityˡ 0#)
binomial x y (suc n) with binomial x y n
... | r , i = re , im
  where
  p b c d : A
  p = cauchy (ct x) (ct y) n
  b = cauchy (st x) (st y) n
  c = cauchy (ct x) (st y) n
  d = cauchy (st x) (ct y) n

  W1 : (fromℕ (suc n) * cauchy (ct x) (ct y) (suc n)) ≈ (((- x) * d) + ((- y) * c))
  W1 = trans (cauchy-weight (ct x) (ct y) (λ j → (- x) * st x j) (λ j → (- y) * st y j) (ct-weight x) (ct-weight y) n)
             (+-cong (cauchy-scaleˡ (- x) (st x) (ct y) n) (cauchy-scaleʳ (- y) (ct x) (st y) n))

  W2 : (fromℕ (suc n) * cauchy (st x) (st y) (suc n)) ≈ ((x * c) + (y * d))
  W2 = trans (cauchy-weight (st x) (st y) (λ j → x * ct x j) (λ j → y * ct y j) (st-weight x) (st-weight y) n)
             (+-cong (cauchy-scaleˡ x (ct x) (st y) n) (cauchy-scaleʳ y (st x) (ct y) n))

  W3 : (fromℕ (suc n) * cauchy (ct x) (st y) (suc n)) ≈ (((- x) * b) + (y * p))
  W3 = trans (cauchy-weight (ct x) (st y) (λ j → (- x) * st x j) (λ j → y * ct y j) (ct-weight x) (st-weight y) n)
             (+-cong (cauchy-scaleˡ (- x) (st x) (st y) n) (cauchy-scaleʳ y (ct x) (ct y) n))

  W4 : (fromℕ (suc n) * cauchy (st x) (ct y) (suc n)) ≈ ((x * p) + ((- y) * b))
  W4 = trans (cauchy-weight (st x) (ct y) (λ j → x * ct x j) (λ j → (- y) * st y j) (st-weight x) (ct-weight y) n)
             (+-cong (cauchy-scaleˡ x (ct x) (ct y) n) (cauchy-scaleʳ (- y) (st x) (st y) n))

  reW : (fromℕ (suc n) * ReQ x y (suc n)) ≈ ((- (x + y)) * ImQ x y n)
  reW = EQ.begin
    fromℕ (suc n) * ReQ x y (suc n)
      EQ.≈⟨ solve 3 (λ g u v → g :* (u :- v) := g :* u :- g :* v) refl (fromℕ (suc n)) (cauchy (ct x) (ct y) (suc n)) (cauchy (st x) (st y) (suc n)) ⟩
    (fromℕ (suc n) * cauchy (ct x) (ct y) (suc n)) - (fromℕ (suc n) * cauchy (st x) (st y) (suc n))
      EQ.≈⟨ +-cong W1 (-‿cong W2) ⟩
    (((- x) * d) + ((- y) * c)) - ((x * c) + (y * d))
      EQ.≈⟨ solve 4 (λ x y c d → (:- x :* d :+ :- y :* c) :- (x :* c :+ y :* d) := :- (x :+ y) :* (c :+ d)) refl x y c d ⟩
    (- (x + y)) * ImQ x y n
      EQ.∎

  imW : (fromℕ (suc n) * ImQ x y (suc n)) ≈ ((x + y) * ReQ x y n)
  imW = EQ.begin
    fromℕ (suc n) * ImQ x y (suc n)
      EQ.≈⟨ solve 3 (λ g u v → g :* (u :+ v) := g :* u :+ g :* v) refl (fromℕ (suc n)) (cauchy (ct x) (st y) (suc n)) (cauchy (st x) (ct y) (suc n)) ⟩
    (fromℕ (suc n) * cauchy (ct x) (st y) (suc n)) + (fromℕ (suc n) * cauchy (st x) (ct y) (suc n))
      EQ.≈⟨ +-cong W3 W4 ⟩
    (((- x) * b) + (y * p)) + ((x * p) + ((- y) * b))
      EQ.≈⟨ solve 4 (λ x y p b → (:- x :* b :+ y :* p) :+ (x :* p :+ :- y :* b) := (x :+ y) :* (p :- b)) refl x y p b ⟩
    (x + y) * ReQ x y n
      EQ.∎

  re : ReQ x y (suc n) ≈ ct (x + y) (suc n)
  re = trans (cancel n reW)
             (*-cong (trans (*-cong refl i) (solve 2 (λ z s → :- z :* s := :- s :* z) refl (x + y) (st (x + y) n))) refl)

  im : ImQ x y (suc n) ≈ st (x + y) (suc n)
  im = trans (cancel n imW) (*-cong (trans (*-cong refl r) (*-comm (x + y) (ct (x + y) n))) refl)
