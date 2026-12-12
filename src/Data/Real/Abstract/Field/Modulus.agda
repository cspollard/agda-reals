{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Calculus of the moduli 1/[1+ n ] = 1/(n+1) of an ordered Heyting
-- field (Data.Real.Abstract.Complete), used to build explicit ℕ → ℕ
-- moduli of continuity and differentiability without any proof-dependent
-- functions:
--
--   fromℕ (m * n) ≈ fromℕ m * fromℕ n
--   m ⊗ n          the index with  suc (m ⊗ n) = suc m * suc n
--   fromℕ (suc k) * 1/[1+ n ⊗ k ] ≈ 1/[1+ n ]     (scaling by k + 1)
--   1/[1+ n ⊗ 1 ] + 1/[1+ n ⊗ 1 ] ≈ 1/[1+ n ]     (halving)
--   m ≤ n → 1/[1+ n ] ≤ 1/[1+ m ]                  (antitone), 1/[1+ n ] ≤ 1
--
-- and, in an Archimedean field, natural bounds for elements.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Abstract.Field.Modulus
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F
  using (fromℕ; IsArchimedean; 0≤fromℕ; 0<fromℕ-suc; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; small-modulus)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR
open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring CR) using (×1-homo-*)

infixl 7 _⊗_

_⊗_ : ℕ → ℕ → ℕ
m ⊗ n = n ℕ.+ m ℕ.* suc n

fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≈ (fromℕ m * fromℕ n)
fromℕ-* = ×1-homo-*

0≤1/[1+] : ∀ n → 0# ≤ 1/[1+ n ]
0≤1/[1+] n = <⇒≤ (0<1/[1+] n)

1≤fromℕ-suc : ∀ n → 1# ≤ fromℕ (suc n)
1≤fromℕ-suc n = ≤-respˡ-≈ (+-identityʳ 1#) (+-mono-≤ˡ 1# (0≤fromℕ n))

1/[1+]≤1 : ∀ n → 1/[1+ n ] ≤ 1#
1/[1+]≤1 n h = 1≤fromℕ-suc n (<-respʳ-≈ (trans (*-comm (1/[1+ n ]) (fromℕ (suc n))) (1/[1+]-inverse n))
                                          (<-respˡ-≈ (*-identityˡ (fromℕ (suc n)))
                                             (*-mono-<-pos (0<fromℕ-suc n) h)))

1/[1+]-anti : ∀ {m n} → m ℕ.≤ n → 1/[1+ n ] ≤ 1/[1+ m ]
1/[1+]-anti {m} {n} m≤n h = fromℕ-mono-≤ (s≤s m≤n) Fn<Fm
  where
  Fm Fn : A
  Fm = fromℕ (suc m)
  Fn = fromℕ (suc n)

  h1 : 1# < (1/[1+ n ] * Fm)
  h1 = <-respˡ-≈ (trans (*-comm (1/[1+ m ]) Fm) (1/[1+]-inverse m))
                 (*-mono-<-pos {1/[1+ m ]} {1/[1+ n ]} {Fm} (0<fromℕ-suc m) h)

  h2 : (1# * Fn) < ((1/[1+ n ] * Fm) * Fn)
  h2 = *-mono-<-pos {1#} {1/[1+ n ] * Fm} {Fn} (0<fromℕ-suc n) h1

  e : ((1/[1+ n ] * Fm) * Fn) ≈ Fm
  e = trans (solve 3 (λ x f g → (x :* f) :* g := f :* (g :* x)) refl (1/[1+ n ]) Fm Fn)
            (trans (*-cong refl (1/[1+]-inverse n)) (*-identityʳ Fm))

  Fn<Fm : Fn < Fm
  Fn<Fm = <-respʳ-≈ e (<-respˡ-≈ (*-identityˡ Fn) h2)

1/[1+]-⊗ : ∀ n k → (fromℕ (suc k) * 1/[1+ n ⊗ k ]) ≈ 1/[1+ n ]
1/[1+]-⊗ n k = inverse-unique {Fn} {Fk * 1/[1+ n ⊗ k ]} {1/[1+ n ]} lhs (1/[1+]-inverse n)
  where
  Fn Fk : A
  Fn = fromℕ (suc n)
  Fk = fromℕ (suc k)

  -- suc (n ⊗ k) = suc n * suc k
  FM : fromℕ (suc (n ⊗ k)) ≈ (Fn * Fk)
  FM = fromℕ-* (suc n) (suc k)

  lhs : (Fn * (Fk * 1/[1+ n ⊗ k ])) ≈ 1#
  lhs = trans (sym (*-assoc Fn Fk (1/[1+ n ⊗ k ])))
              (trans (*-cong (sym FM) refl) (1/[1+]-inverse (n ⊗ k)))

1/[1+]-half : ∀ n → (1/[1+ n ⊗ 1 ] + 1/[1+ n ⊗ 1 ]) ≈ 1/[1+ n ]
1/[1+]-half n = trans (solve 1 (λ x → x :+ x := (con (+ 1) :+ (con (+ 1) :+ con (+ 0))) :* x) refl (1/[1+ n ⊗ 1 ]))
                      (1/[1+]-⊗ n 1)

-- Shrinking the modulus: 1/[1+ a + b ] ≤ 1/[1+ a ] and 1/[1+ b ].
shrink-ˡ : ∀ a b {z} → z ≤ 1/[1+ a ℕ.+ b ] → z ≤ 1/[1+ a ]
shrink-ˡ a b {z} h =
  ≤-trans {z} {1/[1+ a ℕ.+ b ]} {1/[1+ a ]} h (1/[1+]-anti {a} {a ℕ.+ b} (ℕP.m≤m+n a b))

shrink-ʳ : ∀ a b {z} → z ≤ 1/[1+ a ℕ.+ b ] → z ≤ 1/[1+ b ]
shrink-ʳ a b {z} h =
  ≤-trans {z} {1/[1+ a ℕ.+ b ]} {1/[1+ b ]} h (1/[1+]-anti {b} {a ℕ.+ b} (ℕP.m≤n+m b a))

fromℕ≤suc : ∀ k → fromℕ k ≤ fromℕ (suc k)
fromℕ≤suc k = fromℕ-mono-≤ (ℕP.n≤1+n k)

-- Natural bounds in an Archimedean field.
bound-ℕ : IsArchimedean → ∀ x → Σ[ K ∈ ℕ ] x ≤ fromℕ K
bound-ℕ arch x = proj₁ r , <⇒≤ (proj₂ r)
  where
  r = IsArchimedean.archimedean arch x

small-ℕ : IsArchimedean → ∀ {c} → 0# < c → Σ[ K ∈ ℕ ] 1/[1+ K ] ≤ c
small-ℕ arch {c} 0<c = proj₁ r , ≤-trans {1/[1+ proj₁ r ]} {1/[1+ proj₁ r ] + 1/[1+ proj₁ r ]} {c} step (<⇒≤ (proj₂ r))
  where
  r = small-modulus arch 0<c

  step : 1/[1+ proj₁ r ] ≤ (1/[1+ proj₁ r ] + 1/[1+ proj₁ r ])
  step = ≤-respˡ-≈ (+-identityʳ (1/[1+ proj₁ r ])) (+-mono-≤ˡ (1/[1+ proj₁ r ]) (0≤1/[1+] (proj₁ r)))
