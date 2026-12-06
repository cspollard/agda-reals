{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop reals form a commutative ring (Bishop–Bridges, Ch. 2, 2.7).
--
-- Each law compares terms of the two sides at (possibly different)
-- indices ≥ n; the estimates ∣ xᵢ - xⱼ ∣ ≤ 2/n (regular-≥) and the
-- canonical bounds give ∣ lhsₙ - rhsₙ ∣ ≤ c/n, which suffices by
-- ≃-by-bound.  Left-handed laws give the right-handed ones by
-- commutativity. Also the subtraction laws sub-add, add-sub, neg-sub.
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Ring where

open import Algebra.Bundles using (CommutativeRing; RawRing)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_)
import Data.Rational.Base as ℚ
import Data.Rational.Properties as ℚ
open import Data.Rational.Solver using (module +-*-Solver)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; subst; sym; trans; cong)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
import Data.Real.Rational as Q
open import Algebra.Definitions _≃_
  using (Congruent₁; Congruent₂; Associative; Commutative; LeftIdentity;
         LeftInverse; _DistributesOverˡ_)
open import Algebra.Structures _≃_
  using (IsMagma; IsSemigroup; IsMonoid; IsGroup; IsAbelianGroup;
         IsRing; IsCommutativeRing)

open +-*-Solver using (solve; _:=_; _:+_; _:-_; _:*_; :-_; con)

private
  -- The canonical bound of x as a rational.
  K : ℝ → ℚ.ℚ
  K x = ℕ→ℚ (canonicalBound x)

  ∣x∣≤K : ∀ x i → ℚ.∣ x [ i ] ∣ ℚ.≤ K x
  ∣x∣≤K = canonicalBound-bound

  n≤1·⁺n : ∀ n → n ℕ.≤ 1 ·⁺ n
  n≤1·⁺n = i≤j·⁺i 1

------------------------------------------------------------------------
-- Congruence

+-cong : Congruent₂ _+_
+-cong {x} {x′} {y} {y′} (mk≃ x≃x′) (mk≃ y≃y′) = mk≃ λ n → ℚ.≤-trans
  (Q.∣[p+q]-[r+s]∣≤ (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ]) (x′ [ 1 ·⁺ n ]) (y′ [ 1 ·⁺ n ]))
  (subst (ℚ.∣ x [ 1 ·⁺ n ] ℚ.- x′ [ 1 ·⁺ n ] ∣ ℚ.+ ℚ.∣ y [ 1 ·⁺ n ] ℚ.- y′ [ 1 ·⁺ n ] ∣ ℚ.≤_)
         (Q.+-regular-arith n n)
         (ℚ.+-mono-≤ (x≃x′ (1 ·⁺ n)) (y≃y′ (1 ·⁺ n))))

-‿cong : Congruent₁ (-_)
-‿cong {x} {y} (mk≃ x≃y) = mk≃ λ n →
  subst (ℚ._≤ 2/[1+ n ]) (sym (Q.∣-p--q∣≡∣p-q∣ (x [ n ]) (y [ n ]))) (x≃y n)

-- ∣ xₐ yₐ - x′_b y′_b ∣ ≤ K_x · 4/n + K_y′ · 4/n.
opaque
  unfolding *-seq

  *-cong : Congruent₂ _*_
  *-cong {x} {x′} {y} {y′} x≃x′ y≃y′ = ≃-by-bound c λ n →
    let a = *-index x y n
        b = *-index x′ y′ n
        u = 1/[1+ n ]
    in ℚ.≤-trans
      (Q.∣pq-rs∣≤-bounded {x [ a ]} {y [ a ]} {x′ [ b ]} {y′ [ b ]}
        (∣x∣≤K x a) (∣x∣≤K y′ b)
        (≃-≥ y≃y′ (n≤*-index x y n) (n≤*-index x′ y′ n))
        (≃-≥ x≃x′ (n≤*-index x y n) (n≤*-index x′ y′ n)))
      (ℚ.≤-reflexive
        (solve 3 (λ k l u → k :* ((u :+ u) :+ (u :+ u)) :+ l :* ((u :+ u) :+ (u :+ u))
                          := (((k :+ l) :+ (k :+ l)) :+ ((k :+ l) :+ (k :+ l))) :* u)
               refl (K x) (K y′) u))
    where
    c : ℚ.ℚ
    c = ((K x ℚ.+ K y′) ℚ.+ (K x ℚ.+ K y′)) ℚ.+ ((K x ℚ.+ K y′) ℚ.+ (K x ℚ.+ K y′))

------------------------------------------------------------------------
-- Addition: an abelian group

+-comm : Commutative _+_
+-comm x y = pointwise-≃ λ n → ℚ.+-comm (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])

-- ((x + y) + z)ₙ - (x + (y + z))ₙ = (x_b - xₐ) + (zₐ - z_b) with
-- a = 2n, b = 4n.
+-assoc : Associative _+_
+-assoc x y z = ≃-by-bound c λ n →
  let a = 1 ·⁺ n
      b = 1 ·⁺ a
      u = 1/[1+ n ]
      n≤a = n≤1·⁺n n
      n≤b = ℕ.≤-trans n≤a (n≤1·⁺n a)
  in begin
    ℚ.∣ ((x [ b ] ℚ.+ y [ b ]) ℚ.+ z [ a ]) ℚ.- (x [ a ] ℚ.+ (y [ b ] ℚ.+ z [ b ])) ∣
      ≡⟨ cong ℚ.∣_∣ (solve 5 (λ xa xb yb za zb →
           ((xb :+ yb) :+ za) :- (xa :+ (yb :+ zb)) := (xb :- xa) :+ (za :- zb))
           refl (x [ a ]) (x [ b ]) (y [ b ]) (z [ a ]) (z [ b ])) ⟩
    ℚ.∣ (x [ b ] ℚ.- x [ a ]) ℚ.+ (z [ a ] ℚ.- z [ b ]) ∣
      ≤⟨ ℚ.∣p+q∣≤∣p∣+∣q∣ (x [ b ] ℚ.- x [ a ]) (z [ a ] ℚ.- z [ b ]) ⟩
    ℚ.∣ x [ b ] ℚ.- x [ a ] ∣ ℚ.+ ℚ.∣ z [ a ] ℚ.- z [ b ] ∣
      ≤⟨ ℚ.+-mono-≤ (regular-≥ x n≤b n≤a) (regular-≥ z n≤a n≤b) ⟩
    (u ℚ.+ u) ℚ.+ (u ℚ.+ u)
      ≡⟨ solve 1 (λ u → (u :+ u) :+ (u :+ u) := con c :* u) refl u ⟩
    c ℚ.* u ∎
  where
  open ℚ.≤-Reasoning
  c : ℚ.ℚ
  c = (ℚ.1ℚ ℚ.+ ℚ.1ℚ) ℚ.+ (ℚ.1ℚ ℚ.+ ℚ.1ℚ)

+-identityˡ : LeftIdentity 0ℝ _+_
+-identityˡ x = mk≃ λ n →
  subst (λ q → ℚ.∣ q ℚ.- x [ n ] ∣ ℚ.≤ 2/[1+ n ]) (sym (ℚ.+-identityˡ (x [ 1 ·⁺ n ])))
        (regular-≥ x (n≤1·⁺n n) ℕ.≤-refl)

+-identityʳ : ∀ x → x + 0ℝ ≃ x
+-identityʳ x = ≃-trans (+-comm x 0ℝ) (+-identityˡ x)

-‿inverseˡ : LeftInverse 0ℝ (-_) _+_
-‿inverseˡ x = pointwise-≃ λ n → ℚ.+-inverseˡ (x [ 1 ·⁺ n ])

-‿inverseʳ : ∀ x → x - x ≃ 0ℝ
-‿inverseʳ x = ≃-trans (+-comm x (- x)) (-‿inverseˡ x)

sub-add : ∀ x y → (x - y) + y ≃ x
sub-add x y = ≃-trans {(x - y) + y} {x + (- y + y)} {x} (+-assoc x (- y) y)
  (≃-trans {x + (- y + y)} {x + 0ℝ} {x}
    (+-cong {x} {x} { - y + y } {0ℝ} (≃-refl {x}) (-‿inverseˡ y)) (+-identityʳ x))

add-sub : ∀ x y → (x + y) - y ≃ x
add-sub x y = ≃-trans {(x + y) + - y} {x + (y + - y)} {x} (+-assoc x y (- y))
  (≃-trans {x + (y + - y)} {x + 0ℝ} {x}
    (+-cong {x} {x} {y + - y} {0ℝ} (≃-refl {x}) (-‿inverseʳ y)) (+-identityʳ x))

neg-sub : ∀ x y → - (x - y) ≃ y - x
neg-sub x y = pointwise-≃ { - (x - y)} {y - x} λ n →
  solve 2 (λ p q → :- (p :+ :- q) := q :+ :- p) refl (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ])

+-isAbelianGroup : IsAbelianGroup _+_ 0ℝ (-_)
+-isAbelianGroup = record
  { isGroup = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = ≃-isEquivalence ; ∙-cong = +-cong }
        ; assoc   = +-assoc
        }
      ; identity = +-identityˡ , +-identityʳ
      }
    ; inverse = -‿inverseˡ , -‿inverseʳ
    ; ⁻¹-cong = -‿cong
    }
  ; comm = +-comm
  }

------------------------------------------------------------------------
-- Multiplication

opaque
  unfolding *-seq

  *-comm : Commutative _*_
  *-comm x y = pointwise-≃ λ n → trans
    (ℚ.*-comm (x [ *-index x y n ]) (y [ *-index x y n ]))
    (cong (λ k → y [ k ·⁺ (1 ·⁺ n) ] ℚ.* x [ k ·⁺ (1 ·⁺ n) ])
          (ℕ.⊔-comm (canonicalBound⁻ x) (canonicalBound⁻ y)))

  *-identityˡ : LeftIdentity 1ℝ _*_
  *-identityˡ x = mk≃ λ n →
    subst (λ q → ℚ.∣ q ℚ.- x [ n ] ∣ ℚ.≤ 2/[1+ n ])
          (sym (ℚ.*-identityˡ (x [ *-index 1ℝ x n ])))
          (regular-≥ x (n≤*-index 1ℝ x n) ℕ.≤-refl)

*-identityʳ : ∀ x → x * 1ℝ ≃ x
*-identityʳ x = ≃-trans (*-comm x 1ℝ) (*-identityˡ x)

opaque
  unfolding *-seq

  -- ((xy)z)ₙ = x_c y_c z_a and (x(yz))ₙ = x_d y_e z_e, all indices ≥ n:
  --   ∣ x_c (y_c z_a) - x_d (y_e z_e) ∣
  --     ≤ K_x (K_y 2/n + K_z 2/n) + K_y K_z 2/n.
  *-assoc : Associative _*_
  *-assoc x y z = ≃-by-bound c λ n →
    let a = *-index (x * y) z n
        c′ = *-index x y a
        d = *-index x (y * z) n
        e = *-index y z d
        u = 1/[1+ n ]
        n≤a = n≤*-index (x * y) z n
        n≤c = ℕ.≤-trans n≤a (n≤*-index x y a)
        n≤d = n≤*-index x (y * z) n
        n≤e = ℕ.≤-trans n≤d (n≤*-index y z d)
    in begin
      ℚ.∣ (x [ c′ ] ℚ.* y [ c′ ]) ℚ.* z [ a ] ℚ.- x [ d ] ℚ.* (y [ e ] ℚ.* z [ e ]) ∣
        ≡⟨ cong (λ q → ℚ.∣ q ℚ.- x [ d ] ℚ.* (y [ e ] ℚ.* z [ e ]) ∣)
                (ℚ.*-assoc (x [ c′ ]) (y [ c′ ]) (z [ a ])) ⟩
      ℚ.∣ x [ c′ ] ℚ.* (y [ c′ ] ℚ.* z [ a ]) ℚ.- x [ d ] ℚ.* (y [ e ] ℚ.* z [ e ]) ∣
        ≤⟨ Q.∣pq-rs∣≤-bounded {x [ c′ ]} {y [ c′ ] ℚ.* z [ a ]} {x [ d ]} {y [ e ] ℚ.* z [ e ]}
             (∣x∣≤K x c′) (Q.∣pq∣≤ {y [ e ]} {z [ e ]} (∣x∣≤K y e) (∣x∣≤K z e))
             (Q.∣pq-rs∣≤-bounded {y [ c′ ]} {z [ a ]} {y [ e ]} {z [ e ]}
                (∣x∣≤K y c′) (∣x∣≤K z e) (regular-≥ z n≤a n≤e) (regular-≥ y n≤c n≤e))
             (regular-≥ x n≤c n≤d) ⟩
      K x ℚ.* (K y ℚ.* (u ℚ.+ u) ℚ.+ K z ℚ.* (u ℚ.+ u)) ℚ.+ (K y ℚ.* K z) ℚ.* (u ℚ.+ u)
        ≡⟨ solve 4 (λ kx ky kz u →
             kx :* (ky :* (u :+ u) :+ kz :* (u :+ u)) :+ (ky :* kz) :* (u :+ u)
             := (((kx :* ky :+ kx :* kz) :+ ky :* kz) :+ ((kx :* ky :+ kx :* kz) :+ ky :* kz)) :* u)
             refl (K x) (K y) (K z) u ⟩
      c ℚ.* u ∎
    where
    open ℚ.≤-Reasoning
    k : ℚ.ℚ
    k = (K x ℚ.* K y ℚ.+ K x ℚ.* K z) ℚ.+ K y ℚ.* K z
    c : ℚ.ℚ
    c = k ℚ.+ k

  -- (x(y + z))ₙ = xₐ (y_a′ + z_a′), (xy + xz)ₙ = x_b y_b + x_c z_c:
  --   ∣ … ∣ ≤ (K_x 2/n + K_y 2/n) + (K_x 2/n + K_z 2/n).
  *-distribˡ-+ : _*_ DistributesOverˡ _+_
  *-distribˡ-+ x y z = ≃-by-bound c λ n →
    let a = *-index x (y + z) n
        a′ = 1 ·⁺ a
        b = *-index x y (1 ·⁺ n)
        c′ = *-index x z (1 ·⁺ n)
        u = 1/[1+ n ]
        n≤a = n≤*-index x (y + z) n
        n≤a′ = ℕ.≤-trans n≤a (n≤1·⁺n a)
        n≤b = ℕ.≤-trans (n≤1·⁺n n) (n≤*-index x y (1 ·⁺ n))
        n≤c = ℕ.≤-trans (n≤1·⁺n n) (n≤*-index x z (1 ·⁺ n))
    in begin
      ℚ.∣ x [ a ] ℚ.* (y [ a′ ] ℚ.+ z [ a′ ]) ℚ.- (x [ b ] ℚ.* y [ b ] ℚ.+ x [ c′ ] ℚ.* z [ c′ ]) ∣
        ≡⟨ cong ℚ.∣_∣ (solve 7 (λ xa ya za xb yb xc zc →
             xa :* (ya :+ za) :- (xb :* yb :+ xc :* zc)
             := (xa :* ya :- xb :* yb) :+ (xa :* za :- xc :* zc))
             refl (x [ a ]) (y [ a′ ]) (z [ a′ ]) (x [ b ]) (y [ b ]) (x [ c′ ]) (z [ c′ ])) ⟩
      ℚ.∣ (x [ a ] ℚ.* y [ a′ ] ℚ.- x [ b ] ℚ.* y [ b ]) ℚ.+ (x [ a ] ℚ.* z [ a′ ] ℚ.- x [ c′ ] ℚ.* z [ c′ ]) ∣
        ≤⟨ ℚ.∣p+q∣≤∣p∣+∣q∣ (x [ a ] ℚ.* y [ a′ ] ℚ.- x [ b ] ℚ.* y [ b ]) (x [ a ] ℚ.* z [ a′ ] ℚ.- x [ c′ ] ℚ.* z [ c′ ]) ⟩
      ℚ.∣ x [ a ] ℚ.* y [ a′ ] ℚ.- x [ b ] ℚ.* y [ b ] ∣ ℚ.+ ℚ.∣ x [ a ] ℚ.* z [ a′ ] ℚ.- x [ c′ ] ℚ.* z [ c′ ] ∣
        ≤⟨ ℚ.+-mono-≤
             (Q.∣pq-rs∣≤-bounded {x [ a ]} {y [ a′ ]} {x [ b ]} {y [ b ]}
                (∣x∣≤K x a) (∣x∣≤K y b) (regular-≥ y n≤a′ n≤b) (regular-≥ x n≤a n≤b))
             (Q.∣pq-rs∣≤-bounded {x [ a ]} {z [ a′ ]} {x [ c′ ]} {z [ c′ ]}
                (∣x∣≤K x a) (∣x∣≤K z c′) (regular-≥ z n≤a′ n≤c) (regular-≥ x n≤a n≤c)) ⟩
      (K x ℚ.* (u ℚ.+ u) ℚ.+ K y ℚ.* (u ℚ.+ u)) ℚ.+ (K x ℚ.* (u ℚ.+ u) ℚ.+ K z ℚ.* (u ℚ.+ u))
        ≡⟨ solve 4 (λ kx ky kz u →
             (kx :* (u :+ u) :+ ky :* (u :+ u)) :+ (kx :* (u :+ u) :+ kz :* (u :+ u))
             := (((kx :+ ky) :+ (kx :+ kz)) :+ ((kx :+ ky) :+ (kx :+ kz))) :* u)
             refl (K x) (K y) (K z) u ⟩
      c ℚ.* u ∎
    where
    open ℚ.≤-Reasoning
    c : ℚ.ℚ
    c = ((K x ℚ.+ K y) ℚ.+ (K x ℚ.+ K z)) ℚ.+ ((K x ℚ.+ K y) ℚ.+ (K x ℚ.+ K z))

*-distribʳ-+ : ∀ x y z → (y + z) * x ≃ y * x + z * x
*-distribʳ-+ x y z = ≃-trans (*-comm (y + z) x)
  (≃-trans (*-distribˡ-+ x y z)
    -- implicits given explicitly: inferring them unifies _+_-terms,
    -- which unfolds into ℚ arithmetic (see Performance.md)
    (+-cong {x * y} {y * x} {x * z} {z * x} (*-comm x y) (*-comm x z)))

------------------------------------------------------------------------
-- The commutative ring

+-*-isCommutativeRing : IsCommutativeRing _+_ _*_ (-_) 0ℝ 1ℝ
+-*-isCommutativeRing = record
  { isRing = record
    { +-isAbelianGroup = +-isAbelianGroup
    ; *-cong           = *-cong
    ; *-assoc          = *-assoc
    ; *-identity       = *-identityˡ , *-identityʳ
    ; distrib          = *-distribˡ-+ , *-distribʳ-+
    }
  ; *-comm = *-comm
  }

+-*-commutativeRing : CommutativeRing 0ℓ 0ℓ
+-*-commutativeRing = record { isCommutativeRing = +-*-isCommutativeRing }

+-*-rawRing : RawRing 0ℓ 0ℓ
+-*-rawRing = CommutativeRing.rawRing +-*-commutativeRing
