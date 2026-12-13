{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The binomial identity for the sine and cosine terms (PLAN.md M17b):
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
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L using (-0≈0)
open import Data.Real.Abstract.Series.Base F L
open import Data.Real.Abstract.Series.Product F L using (cauchy)
open import Data.Real.Abstract.Trig.Series.Terms F L
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

module EQ = SetoidReasoning setoid

open import Data.Real.Abstract.Solver.Ring CR

-- Σ[< suc m ] G = G 0 + Σ[< m ] (G ∘ suc)
Σ-shift : ∀ (G : ℕ → A) m → (Σ[< suc m ] G) ≈ (G 0 + (Σ[< m ] (λ j → G (suc j))))
Σ-shift G m = trans (Σ-split G 1 m) (+-cong (+-identityˡ (G 0)) refl)

cauchy-scaleˡ : ∀ k (f g : ℕ → A) n → cauchy (λ i → k * f i) g n ≈ (k * cauchy f g n)
cauchy-scaleˡ k f g n =
  trans (Σ-cong (suc n) (λ i → *-assoc k (f i) (g (n ℕ.∸ i)))) (Σ-*ˡ k (λ i → f i * g (n ℕ.∸ i)) (suc n))

cauchy-scaleʳ : ∀ k (f g : ℕ → A) n → cauchy f (λ i → k * g i) n ≈ (k * cauchy f g n)
cauchy-scaleʳ k f g n =
  trans (Σ-cong (suc n) (λ i → solve 3 (λ a k b → a :* (k :* b) := k :* (a :* b)) refl (f i) k (g (n ℕ.∸ i))))
        (Σ-*ˡ k (λ i → f i * g (n ℕ.∸ i)) (suc n))

fromℕ-≡ : ∀ {m n} → m ≡ n → fromℕ m ≈ fromℕ n
fromℕ-≡ ≡.refl = refl

-- (n + 1) * cauchy f g (n + 1) = cauchy α g n + cauchy f β n
-- when  (j + 1) f (j + 1) = α j  and  (j + 1) g (j + 1) = β j:
-- weigh the term i by n + 1 = i + (n + 1 - i); the first part shifts f, the second g
cauchy-weight : ∀ (f g α β : ℕ → A) →
  (∀ j → (fromℕ (suc j) * f (suc j)) ≈ α j) →
  (∀ j → (fromℕ (suc j) * g (suc j)) ≈ β j) →
  ∀ n → (fromℕ (suc n) * cauchy f g (suc n)) ≈ (cauchy α g n + cauchy f β n)
cauchy-weight f g α β hf hg n = EQ.begin
  fromℕ (suc n) * cauchy f g (suc n)
    EQ.≈˘⟨ Σ-*ˡ (fromℕ (suc n)) (λ i → f i * g (suc n ℕ.∸ i)) (suc (suc n)) ⟩
  Σ[< suc (suc n) ] (λ i → fromℕ (suc n) * (f i * g (suc n ℕ.∸ i)))
    EQ.≈⟨ Σ-cong< (suc (suc n)) split ⟩
  Σ[< suc (suc n) ] (λ i → U i + V i)
    EQ.≈⟨ Σ-+ U V (suc (suc n)) ⟩
  (Σ[< suc (suc n) ] U) + (Σ[< suc (suc n) ] V)
    EQ.≈⟨ +-cong sU sV ⟩
  cauchy α g n + cauchy f β n
    EQ.∎
  where
  U V : ℕ → A
  U i = fromℕ i * (f i * g (suc n ℕ.∸ i))
  V i = fromℕ (suc n ℕ.∸ i) * (f i * g (suc n ℕ.∸ i))

  split : ∀ i → i ℕ.< suc (suc n) → (fromℕ (suc n) * (f i * g (suc n ℕ.∸ i))) ≈ (U i + V i)
  split i i< = trans (*-cong (trans (fromℕ-≡ (≡.sym (ℕP.m+[n∸m]≡n (ℕP.≤-pred i<)))) (fromℕ-+ i (suc n ℕ.∸ i))) refl)
                 (solve 3 (λ p q w → (p :+ q) :* w := p :* w :+ q :* w) refl (fromℕ i) (fromℕ (suc n ℕ.∸ i)) (f i * g (suc n ℕ.∸ i)))

  U0 : U 0 ≈ 0#
  U0 = trans (*-cong fromℕ-zero refl) (zeroˡ _)

  Us : ∀ j → U (suc j) ≈ (α j * g (n ℕ.∸ j))
  Us j = trans (solve 3 (λ G a b → G :* (a :* b) := (G :* a) :* b) refl (fromℕ (suc j)) (f (suc j)) (g (n ℕ.∸ j)))
               (*-cong (hf j) refl)

  sU : (Σ[< suc (suc n) ] U) ≈ cauchy α g n
  sU = trans (Σ-shift U (suc n)) (trans (+-cong U0 (Σ-cong (suc n) Us)) (+-identityˡ _))

  Vgen : ∀ i m k → m ≡ suc k → (fromℕ m * (f i * g m)) ≈ (f i * β k)
  Vgen i m k ≡.refl = trans (solve 3 (λ G a b → G :* (a :* b) := a :* (G :* b)) refl (fromℕ (suc k)) (f i) (g (suc k)))
                            (*-cong refl (hg k))

  Vi : ∀ i → i ℕ.< suc n → V i ≈ (f i * β (n ℕ.∸ i))
  Vi i i< = Vgen i (suc n ℕ.∸ i) (n ℕ.∸ i) (ℕP.+-∸-assoc 1 (ℕP.≤-pred i<))

  Vlast : V (suc n) ≈ 0#
  Vlast = trans (*-cong (trans (fromℕ-≡ (ℕP.n∸n≡0 n)) fromℕ-zero) refl) (zeroˡ _)

  sV : (Σ[< suc (suc n) ] V) ≈ cauchy f β n
  sV = trans (+-cong (Σ-cong< (suc n) Vi) Vlast) (+-identityʳ _)

-- the real and imaginary parts of the Cauchy product of the series of x and y
ReQ ImQ : A → A → ℕ → A
ReQ x y n = cauchy (ct x) (ct y) n - cauchy (st x) (st y) n
ImQ x y n = cauchy (ct x) (st y) n + cauchy (st x) (ct y) n

-- (n + 1) R ≈ W gives R ≈ W / (n + 1)
cancel : ∀ n {R W} → (fromℕ (suc n) * R) ≈ W → R ≈ (W * 1/[1+ n ])
cancel n {R} {W} h =
  trans (sym (*-identityʳ R)) (trans (*-cong refl (sym (1/[1+]-inverse n)))
    (trans (sym (*-assoc R (fromℕ (suc n)) 1/[1+ n ])) (*-cong (trans (*-comm R (fromℕ (suc n))) h) refl)))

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
