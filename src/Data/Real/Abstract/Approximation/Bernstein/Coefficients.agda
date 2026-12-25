{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bernstein polynomials in the monomial basis, and Weierstrass' theorem
-- on [0, 1] with explicit coefficients (Weierstrass 1885; the proof is
-- Bernstein 1912, Approximation.Bernstein).
--
--   coeff n g j   the coefficient of yʲ in S n g y = Σₖ≤ₙ g k · b n k y,
--                 by the recursion of the basis, in its form
--                 S (n+1) g = P + y·(Q − P) with P = S n g and
--                 Q = S n (g ∘ suc)
--   coeff-above   coeff n g j = 0 for j > n
--   S-coeff       S n g y = Σⱼ≤ₙ coeff n g j · yʲ
--   polynomial-approximation
--                 a uniformly continuous f on [0, 1] is within 1/[1+ n ]
--                 of a polynomial
--
-- S-coeff uses only the laws of a commutative ring.  yʲ is stdlib's
-- power of the field's semiring (Root.Structures._^_).  The field's _*_
-- is a module parameter with the default fixity, which binds tighter
-- than _^_, so the monomials are written c * (y ^ j).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Approximation.Bernstein.Coefficients
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong; Σ-split; Σ-+; Σ--; Σ-*ˡ)
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Continuity.Box F L using (uc⇒ucᴮ)
open import Data.Real.Abstract.Approximation.Bernstein F L using (b; S; S-step; Bern; 0ᵖ; 1ᵖ; bernstein)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  Sd : Setoid a ℓ
  Sd = record { isEquivalence = isEquivalence }

open import Data.Real.Abstract.Solver.Ring CR
open SetoidReasoning Sd

coeff : ℕ → (ℕ → A) → ℕ → A
coeff zero    g zero    = g 0
coeff zero    g (suc j) = 0#
coeff (suc n) g zero    = coeff n g 0
coeff (suc n) g (suc j) = (coeff n g (suc j) - coeff n g j) + coeff n (λ k → g (suc k)) j

coeff-above : ∀ n g j → n ℕ.< j → coeff n g j ≈ 0#
coeff-above zero    g (suc j) _         = refl
coeff-above (suc n) g (suc j) (s≤s n<j) =
  trans (+-cong (+-cong (coeff-above n g (suc j) (ℕP.m<n⇒m<1+n n<j))
                        (-‿cong (coeff-above n g j n<j)))
                (coeff-above n (λ k → g (suc k)) j n<j))
        (solve 0 ((con (+ 0) :- con (+ 0)) :+ con (+ 0) := con (+ 0)) refl)

S-coeff : ∀ n g y → S n g y ≈ (Σ[< suc n ] (λ j → coeff n g j * (y ^ j)))
S-coeff zero    g y = refl
S-coeff (suc n) g y = begin
  S (suc n) g y
    ≈⟨ S-step n g y ⟩
  (((1# - y) * S n g y) + (y * S n g′ y))
    ≈⟨ +-cong (*-cong refl (S-coeff n g y)) (*-cong refl (S-coeff n g′ y)) ⟩
  (((1# - y) * Sp) + (y * Sq))
    ≈⟨ solve 3 (λ y P Q → ((con (+ 1) :- y) :* P) :+ (y :* Q) := (P :- (y :* P)) :+ (y :* Q))
             refl y Sp Sq ⟩
  ((Sp - (y * Sp)) + (y * Sq))
    ≈⟨ +-cong (+-cong (sym whole) refl) refl ⟩
  ((((0# + p 0) + T) - (y * Sp)) + (y * Sq))
    ≈⟨ solve 4 (λ c T A B → ((c :+ T) :- A) :+ B := c :+ ((T :- A) :+ B))
             refl (0# + p 0) T (y * Sp) (y * Sq) ⟩
  ((0# + p 0) + ((T - (y * Sp)) + (y * Sq)))
    ≈⟨ +-cong refl (sym tail) ⟩
  ((0# + p 0) + (Σ[< suc n ] (λ i → c (suc i))))
    ≈⟨ sym (Σ-split c 1 (suc n)) ⟩
  Σ[< suc (suc n) ] c ∎
  where
  g′ : ℕ → A
  g′ k = g (suc k)

  c p q : ℕ → A
  c j = coeff (suc n) g j * (y ^ j)
  p j = coeff n g j * (y ^ j)
  q j = coeff n g′ j * (y ^ j)

  Sp Sq T : A
  Sp = Σ[< suc n ] p
  Sq = Σ[< suc n ] q
  T  = Σ[< suc n ] (λ i → p (suc i))

  -- The sum of P to degree n + 1 is its sum to degree n.
  whole : ((0# + p 0) + T) ≈ Sp
  whole = trans (sym (Σ-split p 1 (suc n)))
    (trans (+-cong refl (trans (*-cong (coeff-above n g (suc n) (ℕP.n<1+n n)) refl) (zeroˡ (y ^ suc n))))
           (+-identityʳ Sp))

  term : ∀ i → c (suc i) ≈ ((p (suc i) - (y * p i)) + (y * q i))
  term i = solve 5 (λ P₁ P₀ Q y Y → ((P₁ :- P₀) :+ Q) :* (y :* Y)
                                 := ((P₁ :* (y :* Y)) :- (y :* (P₀ :* Y))) :+ (y :* (Q :* Y)))
                   refl (coeff n g (suc i)) (coeff n g i) (coeff n g′ i) y (y ^ i)

  tail : (Σ[< suc n ] (λ i → c (suc i))) ≈ ((T - (y * Sp)) + (y * Sq))
  tail = trans (Σ-cong (suc n) term)
        (trans (Σ-+ (λ i → p (suc i) - (y * p i)) (λ i → y * q i) (suc n))
               (+-cong (trans (Σ-- (λ i → p (suc i)) (λ i → y * p i) (suc n))
                              (+-cong refl (-‿cong (Σ-*ˡ y p (suc n)))))
                       (Σ-*ˡ y q (suc n))))

polynomial-approximation :
  IsArchimedean → ∀ (f : A → A) → IsUniformlyContinuous 0# 1# f → ∀ n →
  Σ[ m ∈ ℕ ] Σ[ c ∈ (ℕ → A) ]
    (∀ x → x ∈[ 0# , 1# ] → ∣ f x - (Σ[< suc m ] (λ j → c j * (x ^ j))) ∣ ≤ 1/[1+ n ])
polynomial-approximation arch f uc n =
  suc m , coeff (suc m) g , within
  where
  uc′ = uc⇒ucᴮ {l = 0ᵖ} {u = 1ᵖ} {f = f} uc
  bern = bernstein arch 1 (λ x → f (x 0)) uc′ n

  m : ℕ
  m = proj₁ bern

  -- the values of f at the grid points
  g : ℕ → A
  g k = f (fromℕ k * 1/[1+ m ])

  within : ∀ x → x ∈[ 0# , 1# ] →
           ∣ f x - (Σ[< suc (suc m) ] (λ j → coeff (suc m) g j * (x ^ j))) ∣ ≤ 1/[1+ n ]
  within x x∈ = ∣∣≤-resp-≈ (+-cong refl (-‿cong eq)) (proj₂ bern (λ _ → x) (λ _ _ → x∈))
    where
    eq : Bern 1 (suc m) 1/[1+ m ] (λ y → f (y 0)) (λ _ → x)
         ≈ (Σ[< suc (suc m) ] (λ j → coeff (suc m) g j * (x ^ j)))
    eq = trans (Σ-cong (suc (suc m)) (λ k → *-cong refl (*-identityʳ (b (suc m) k x))))
               (S-coeff (suc m) g x)
