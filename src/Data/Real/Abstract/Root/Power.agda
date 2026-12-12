{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Powers on an ordered Heyting field with a pseudo-ordered lattice, for
-- the n-th roots (PLAN.md M15b).  x ^ n is stdlib's repeated
-- multiplication (Data.Real.Abstract.Root.Structures).
--
--   ^-nonneg, ^-pos, ^-mono-≤         0 ≤ x ≤ y  gives  x ^ n ≤ y ^ n
--   ^-gap       0 ≤ x ≤ y → (y - x) * y ^ n ≤ y ^ suc n - x ^ suc n
--               (y ^ suc n - x ^ suc n = (y - x) y ^ n + x (y ^ n - x ^ n))
--   ^-mono-<    0 ≤ x < y → x ^ suc n < y ^ suc n
--   unique-root 0 ≤ y, 0 ≤ z, y ^ suc n ≈ z ^ suc n  give  y ≈ z
--
-- and the moduli: with  pw k n  such that  suc (pw k n) = suc n ^ k,
--
--   1/[1+ pw k n ] ≈ 1/[1+ n ] ^ k
--   pow-gap     1/[1+ n ] ≤ y - x  →  1/[1+ pw (suc m) n ] ≤ y ^ suc m - x ^ suc m
--
-- on [ 0 , b ], and the Lipschitz estimate  ∣ y ^ k - x ^ k ∣ ≤ c k * ∣ y - x ∣
-- with  c zero = 0,  c (suc k) = b * c k + b ^ k  (an element of the field,
-- bounded by a natural number in an Archimedean field), whence the
-- uniform continuity of  t ↦ t ^ suc m  on [ 0 , b ].
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Root.Power
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsLip)
open import Data.Real.Abstract.Continuity F L
open import Data.Real.Abstract.Root.Structures F L using (_^_)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Order properties of powers

^-nonneg : ∀ n {x} → 0# ≤ x → 0# ≤ (x ^ n)
^-nonneg zero    0≤x = <⇒≤ 0<1
^-nonneg (suc n) 0≤x = 0≤*0≤ 0≤x (^-nonneg n 0≤x)

^-pos : ∀ n {x} → 0# < x → 0# < (x ^ n)
^-pos zero    0<x = 0<1
^-pos (suc n) 0<x = *-pos 0<x (^-pos n 0<x)

^-mono-≤ : ∀ n {x y} → 0# ≤ x → x ≤ y → (x ^ n) ≤ (y ^ n)
^-mono-≤ zero    0≤x x≤y = ≤-refl
^-mono-≤ (suc n) {x} {y} 0≤x x≤y =
  ≤-trans {x * (x ^ n)} {x * (y ^ n)} {y * (y ^ n)}
    (*-mono-≤ˡ 0≤x (^-mono-≤ n 0≤x x≤y))
    (*-mono-≤-nonneg (^-nonneg n (≤-trans {0#} {x} {y} 0≤x x≤y)) x≤y)

^-1≤ : ∀ n {x} → 1# ≤ x → 1# ≤ (x ^ n)
^-1≤ zero    1≤x = ≤-refl
^-1≤ (suc n) {x} 1≤x =
  ≤-trans {1#} {x} {x * (x ^ n)} 1≤x
    (≤-respˡ-≈ (*-identityʳ x) (*-mono-≤ˡ (≤-trans {0#} {1#} {x} (<⇒≤ 0<1) 1≤x) (^-1≤ n 1≤x)))

^-gap : ∀ n {x y} → 0# ≤ x → x ≤ y → ((y - x) * (y ^ n)) ≤ ((y ^ suc n) - (x ^ suc n))
^-gap n {x} {y} 0≤x x≤y =
  ≤-respʳ-≈ (solve 4 (λ x y Y X → (y :- x) :* Y :+ x :* (Y :- X) := y :* Y :- x :* X) refl x y (y ^ n) (x ^ n))
    (≤-respˡ-≈ (+-identityʳ ((y - x) * (y ^ n))) (+-mono-≤ˡ ((y - x) * (y ^ n)) 0≤t))
  where
  0≤t : 0# ≤ (x * ((y ^ n) - (x ^ n)))
  0≤t = 0≤*0≤ 0≤x (≤⇒0≤- (^-mono-≤ n 0≤x x≤y))

^-mono-< : ∀ n {x y} → 0# ≤ x → x < y → (x ^ suc n) < (y ^ suc n)
^-mono-< n {x} {y} 0≤x x<y =
  Equivalence.from (x<y⇔0<y-x {x ^ suc n} {y ^ suc n})
    (<-≤-trans {0#} {(y - x) * (y ^ n)} {(y ^ suc n) - (x ^ suc n)}
       (*-pos (Equivalence.to (x<y⇔0<y-x {x} {y}) x<y) (^-pos n (≤-<-trans {0#} {x} {y} 0≤x x<y)))
       (^-gap n 0≤x (<⇒≤ x<y)))

unique-root : ∀ n {y z} → 0# ≤ y → 0# ≤ z → (y ^ suc n) ≈ (z ^ suc n) → y ≈ z
unique-root n 0≤y 0≤z e =
  ≤-antisym (λ z<y → irrefl (sym e) (^-mono-< n 0≤z z<y))
            (λ y<z → irrefl e (^-mono-< n 0≤y y<z))

------------------------------------------------------------------------
-- Moduli of powers

1/[1+]-mul : ∀ n k → 1/[1+ n ⊗ k ] ≈ (1/[1+ n ] * 1/[1+ k ])
1/[1+]-mul n k = inverse-unique {Fn * Fk} {1/[1+ n ⊗ k ]} {1/[1+ n ] * 1/[1+ k ]} lhs rhs
  where
  Fn Fk : A
  Fn = fromℕ (suc n)
  Fk = fromℕ (suc k)

  FM : fromℕ (suc (n ⊗ k)) ≈ (Fn * Fk)
  FM = fromℕ-* (suc n) (suc k)

  lhs : ((Fn * Fk) * 1/[1+ n ⊗ k ]) ≈ 1#
  lhs = trans (*-cong (sym FM) refl) (1/[1+]-inverse (n ⊗ k))

  rhs : ((Fn * Fk) * (1/[1+ n ] * 1/[1+ k ])) ≈ 1#
  rhs = trans (solve 4 (λ fn fk p q → (fn :* fk) :* (p :* q) := (fn :* p) :* (fk :* q)) refl Fn Fk (1/[1+ n ]) (1/[1+ k ]))
              (trans (*-cong (1/[1+]-inverse n) (1/[1+]-inverse k)) (*-identityˡ 1#))

-- suc (pw k n) = suc n ^ k
pw : ℕ → ℕ → ℕ
pw zero    n = 0
pw (suc k) n = n ⊗ pw k n

1/[1+]-pw : ∀ k n → 1/[1+ pw k n ] ≈ (1/[1+ n ] ^ k)
1/[1+]-pw zero    n = trans (sym (*-identityˡ (1/[1+ 0 ]))) (trans (*-cong (sym (+-identityʳ 1#)) refl) (1/[1+]-inverse 0))
1/[1+]-pw (suc k) n = trans (1/[1+]-mul n (pw k n)) (*-cong refl (1/[1+]-pw k n))

pow-gap : ∀ m n {x y} → x ∈[ 0# , y ] → 1/[1+ n ] ≤ (y - x) →
          1/[1+ pw (suc m) n ] ≤ ((y ^ suc m) - (x ^ suc m))
pow-gap m n {x} {y} x∈ g =
  ≤-respˡ-≈ (sym (1/[1+]-pw (suc m) n))
    (≤-trans {G * (G ^ m)} {(y - x) * (G ^ m)} {(y ^ suc m) - (x ^ suc m)}
       (*-mono-≤-nonneg (^-nonneg m 0≤G) g)
       (≤-trans {(y - x) * (G ^ m)} {(y - x) * (y ^ m)} {(y ^ suc m) - (x ^ suc m)}
          (*-mono-≤ˡ 0≤d (^-mono-≤ m 0≤G G≤y))
          (^-gap m (_∈[_,_].lo x∈) (_∈[_,_].hi x∈))))
  where
  G : A
  G = 1/[1+ n ]

  0≤G : 0# ≤ G
  0≤G = <⇒≤ (0<1/[1+] n)

  0≤d : 0# ≤ (y - x)
  0≤d = ≤-trans {0#} {G} {y - x} 0≤G g

  y-x≤y : (y - x) ≤ y
  y-x≤y = ≤-respʳ-≈ (x-y+y≈x y x) (≤-respˡ-≈ (+-identityʳ (y - x)) (+-mono-≤ˡ (y - x) (_∈[_,_].lo x∈)))

  G≤y : G ≤ y
  G≤y = ≤-trans {G} {y - x} {y} g y-x≤y

------------------------------------------------------------------------
-- Lipschitz estimate and uniform continuity

lipc : A → ℕ → A
lipc b zero    = 0#
lipc b (suc k) = (b * lipc b k) + (b ^ k)

private
  ∣∣≤b : ∀ {b x} → x ∈[ 0# , b ] → ∣ x ∣ ≤ b
  ∣∣≤b {b} {x} x∈ = ≤-trans {∣ x ∣} {x} {b} (∣∣≤-nonneg (_∈[_,_].lo x∈)) (_∈[_,_].hi x∈)

lip-pow : ∀ {b} → 0# ≤ b → ∀ k {x y} → x ∈[ 0# , b ] → y ∈[ 0# , b ] →
          ∣ (y ^ k) - (x ^ k) ∣ ≤ (lipc b k * ∣ y - x ∣)
lip-pow {b} 0≤b zero {x} {y} x∈ y∈ =
  ∣∣≤-intro (≤-reflexive (solve 1 (λ t → con (+ 1) :- con (+ 1) := con (+ 0) :* t) refl ∣ y - x ∣))
            (≤-reflexive (solve 1 (λ t → :- (con (+ 1) :- con (+ 1)) := con (+ 0) :* t) refl ∣ y - x ∣))
lip-pow {b} 0≤b (suc k) {x} {y} x∈ y∈ =
  ∣∣≤-resp-≈ (solve 4 (λ y x Y X → y :* (Y :- X) :+ (y :- x) :* X := y :* Y :- x :* X) refl y x (y ^ k) (x ^ k))
    (≤-respʳ-≈ (solve 4 (λ b c t B → b :* (c :* t) :+ t :* B := (b :* c :+ B) :* t) refl b (lipc b k) ∣ y - x ∣ (b ^ k))
      (∣+∣≤ {y * ((y ^ k) - (x ^ k))} {(y - x) * (x ^ k)} {b * (lipc b k * ∣ y - x ∣)} {∣ y - x ∣ * (b ^ k)}
        (∣*∣≤ {y} {(y ^ k) - (x ^ k)} (∣∣≤b y∈) (lip-pow 0≤b k x∈ y∈))
        (∣*∣≤ {y - x} {x ^ k} {∣ y - x ∣} {b ^ k} ≤-refl xk)))
  where
  xk : ∣ x ^ k ∣ ≤ (b ^ k)
  xk = ≤-trans {∣ x ^ k ∣} {x ^ k} {b ^ k} (∣∣≤-nonneg (^-nonneg k (_∈[_,_].lo x∈)))
         (^-mono-≤ k (_∈[_,_].lo x∈) (_∈[_,_].hi x∈))

pow-uc : IsArchimedean → ∀ {b} → 0# ≤ b → ∀ m → IsUniformlyContinuous 0# b (λ t → t ^ suc m)
pow-uc arch {b} 0≤b m = lip⇒uc K (record { w = 0 ; est = est })
  where
  K : ℕ
  K = proj₁ (bound-ℕ arch (lipc b (suc m)))

  c≤K : lipc b (suc m) ≤ fromℕ K
  c≤K = proj₂ (bound-ℕ arch (lipc b (suc m)))

  est : ∀ x y → x ∈[ 0# , b ] → y ∈[ 0# , b ] → ∣ x - y ∣ ≤ 1/[1+ 0 ] →
        ∣ (y ^ suc m) - (x ^ suc m) ∣ ≤ (fromℕ (suc K) * ∣ y - x ∣)
  est x y x∈ y∈ _ =
    ≤-trans {∣ (y ^ suc m) - (x ^ suc m) ∣} {lipc b (suc m) * ∣ y - x ∣} {fromℕ (suc K) * ∣ y - x ∣}
      (lip-pow 0≤b (suc m) x∈ y∈)
      (*-mono-≤-nonneg (0≤∣x∣ (y - x)) (≤-trans {lipc b (suc m)} {fromℕ K} {fromℕ (suc K)} c≤K (fromℕ≤suc K)))
