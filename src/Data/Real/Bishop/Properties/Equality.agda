{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Equality of Bishop reals is an equivalence relation, with a useful
-- "eventually close" characterisation (Bishop–Bridges, Ch. 2).
------------------------------------------------------------------------

module Data.Real.Bishop.Properties.Equality where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (∃-syntax; _×_; _,_; proj₁; proj₂)
import Data.Integer.Base as ℤ
import Data.Rational.Base as ℚ
import Data.Rational.Properties as ℚ
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst; sym)
open import Level using (0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsEquivalence)

open import Data.Real.Bishop.Base
import Data.Real.Rational as Q

------------------------------------------------------------------------
-- x ≃ y iff for each j there is N with ∣ xₙ - yₙ ∣ ≤ 1/j for all n ≥ N.

EventuallyClose : ℝ → ℝ → Set
EventuallyClose x y =
  ∀ j → ∃[ N ] ∀ n → N ℕ.≤ n → ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.≤ 1/[1+ j ]

-- (⇒) For n ≥ 2j: ∣ xₙ - yₙ ∣ ≤ 2/n ≤ 1/j.
≃⇒eventuallyClose : ∀ {x y} → x ≃ y → EventuallyClose x y
≃⇒eventuallyClose {x} {y} (mk≃ x≃y) j = 1 ·⁺ j , λ n N≤n → ℚ.≤-trans (x≃y n)
  (subst (2/[1+ n ] ℚ.≤_) (Q.1/[1+1·⁺]-half j)
    (ℚ.+-mono-≤ (Q.1/[1+]-antimono N≤n) (Q.1/[1+]-antimono N≤n)))

-- Closeness at one index spreads to all indices: if for every j there is
-- an index m ≥ 4j with ∣ xₘ - yₘ ∣ ≤ 1/(4j), then x ≃ y, estimating
--   ∣ xₙ - yₙ ∣ ≤ ∣ xₙ - xₘ ∣ + ∣ xₘ - yₘ ∣ + ∣ yₘ - yₙ ∣ ≤ 2/n + 1/j.
-- (Shared by eventuallyClose⇒≃ and ≤-antisym.)
CloseSomewhere : ℝ → ℝ → Set
CloseSomewhere x y = ∀ j → ∃[ m ] (1 ·⁺ (1 ·⁺ j) ℕ.≤ m ×
  ℚ.∣ x [ m ] ℚ.- y [ m ] ∣ ℚ.≤ 1/[1+ 1 ·⁺ (1 ·⁺ j) ])

spread-close : ∀ {x y} → CloseSomewhere x y → x ≃ y
spread-close {x} {y} close = mk≃ λ n → Q.≤-from-1/[1+] (bound n)
  where
  bound : ∀ n j → ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.≤ 2/[1+ n ] ℚ.+ 1/[1+ j ]
  bound n j = begin
    ℚ.∣ x [ n ] ℚ.- y [ n ] ∣
      ≤⟨ Q.∣p-r∣≤∣p-q∣+∣q-r∣ (x [ n ]) (x [ m ]) (y [ n ]) ⟩
    ℚ.∣ x [ n ] ℚ.- x [ m ] ∣ ℚ.+ ℚ.∣ x [ m ] ℚ.- y [ n ] ∣
      ≤⟨ ℚ.+-monoʳ-≤ ℚ.∣ x [ n ] ℚ.- x [ m ] ∣
           (Q.∣p-r∣≤∣p-q∣+∣q-r∣ (x [ m ]) (y [ m ]) (y [ n ])) ⟩
    ℚ.∣ x [ n ] ℚ.- x [ m ] ∣ ℚ.+ (ℚ.∣ x [ m ] ℚ.- y [ m ] ∣ ℚ.+ ℚ.∣ y [ m ] ℚ.- y [ n ] ∣)
      ≤⟨ ℚ.+-mono-≤ (regular x n m) (ℚ.+-monoʳ-≤ ℚ.∣ x [ m ] ℚ.- y [ m ] ∣ (regular y m n)) ⟩
    (1/[1+ n ] ℚ.+ 1/[1+ m ]) ℚ.+ (ℚ.∣ x [ m ] ℚ.- y [ m ] ∣ ℚ.+ (1/[1+ m ] ℚ.+ 1/[1+ n ]))
      ≤⟨ Q.close-arith {1/[1+ n ]} {1/[1+ m ]} {ℚ.∣ x [ m ] ℚ.- y [ m ] ∣} j
           (Q.1/[1+]-antimono (proj₁ (proj₂ (close j)))) (proj₂ (proj₂ (close j))) ⟩
    2/[1+ n ] ℚ.+ 1/[1+ j ] ∎
    where
    open ℚ.≤-Reasoning
    m : ℕ
    m = proj₁ (close j)

-- (⇐) For every j, pick m ≥ 4j large enough that xₘ, yₘ are 1/(4j)-close.
eventuallyClose⇒≃ : ∀ {x y} → EventuallyClose x y → x ≃ y
eventuallyClose⇒≃ {x} {y} close = spread-close {x} {y} λ j →
  let j′ = 1 ·⁺ (1 ·⁺ j)
      N  = proj₁ (close j′)
  in N ℕ.⊔ j′ , ℕ.m≤n⊔m N j′ , proj₂ (close j′) (N ℕ.⊔ j′) (ℕ.m≤m⊔n N j′)

≃⇔eventuallyClose : ∀ {x y} → x ≃ y ⇔ EventuallyClose x y
≃⇔eventuallyClose = mk⇔ ≃⇒eventuallyClose eventuallyClose⇒≃

------------------------------------------------------------------------
-- _≃_ is an equivalence relation (transitivity uses the characterisation)

≃-refl : ∀ {x} → x ≃ x
≃-refl {x} = mk≃ λ n → subst (ℚ._≤ 2/[1+ n ]) (sym (Q.∣p-p∣≡0 (x [ n ])))
  (subst (ℚ._≤ 2/[1+ n ]) (ℚ.+-identityʳ ℚ.0ℚ)
    (ℚ.+-mono-≤ (Q.1/[1+]-nonNeg n) (Q.1/[1+]-nonNeg n)))

≃-sym : ∀ {x y} → x ≃ y → y ≃ x
≃-sym {x} {y} (mk≃ x≃y) = mk≃ λ n → Q.∣p-q∣≤e-sym {x [ n ]} {y [ n ]} (x≃y n)

-- Eventually 1/(2j)-close, twice, is eventually 1/j-close.
≃-trans : ∀ {x y z} → x ≃ y → y ≃ z → x ≃ z
≃-trans {x} {y} {z} x≃y y≃z = eventuallyClose⇒≃ close
  where
  close : EventuallyClose x z
  close j = N₁ ℕ.⊔ N₂ , λ n N≤n → ℚ.≤-trans
    (Q.∣p-r∣≤∣p-q∣+∣q-r∣ (x [ n ]) (y [ n ]) (z [ n ]))
    (subst (ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.+ ℚ.∣ y [ n ] ℚ.- z [ n ] ∣ ℚ.≤_)
           (Q.1/[1+1·⁺]-half j)
           (ℚ.+-mono-≤ (c₁ n (ℕ.≤-trans (ℕ.m≤m⊔n N₁ N₂) N≤n))
                       (c₂ n (ℕ.≤-trans (ℕ.m≤n⊔m N₁ N₂) N≤n))))
    where
    xy : EventuallyClose x y
    xy = ≃⇒eventuallyClose x≃y
    yz : EventuallyClose y z
    yz = ≃⇒eventuallyClose y≃z
    N₁ N₂ : ℕ
    N₁ = proj₁ (xy (1 ·⁺ j))
    N₂ = proj₁ (yz (1 ·⁺ j))
    c₁ : ∀ n → N₁ ℕ.≤ n → ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.≤ 1/[1+ 1 ·⁺ j ]
    c₁ = proj₂ (xy (1 ·⁺ j))
    c₂ : ∀ n → N₂ ℕ.≤ n → ℚ.∣ y [ n ] ℚ.- z [ n ] ∣ ℚ.≤ 1/[1+ 1 ·⁺ j ]
    c₂ = proj₂ (yz (1 ·⁺ j))

≃-isEquivalence : IsEquivalence _≃_
≃-isEquivalence = record { refl = ≃-refl ; sym = ≃-sym ; trans = ≃-trans }

≃-setoid : Setoid 0ℓ 0ℓ
≃-setoid = record { isEquivalence = ≃-isEquivalence }

------------------------------------------------------------------------
-- Tools for proving equalities of reals

-- Terms at indices ≥ n are within 2/n of each other.
regular-≥ : ∀ x {n i j} → n ℕ.≤ i → n ℕ.≤ j → ℚ.∣ x [ i ] ℚ.- x [ j ] ∣ ℚ.≤ 2/[1+ n ]
regular-≥ x {n} {i} {j} n≤i n≤j = ℚ.≤-trans (regular x i j)
  (ℚ.+-mono-≤ (Q.1/[1+]-antimono n≤i) (Q.1/[1+]-antimono n≤j))

-- Terms of equal reals at indices ≥ n are within 4/n of each other.
≃-≥ : ∀ {x y} → x ≃ y → ∀ {n i j} → n ℕ.≤ i → n ℕ.≤ j →
      ℚ.∣ x [ i ] ℚ.- y [ j ] ∣ ℚ.≤ 2/[1+ n ] ℚ.+ 2/[1+ n ]
≃-≥ {x} {y} (mk≃ x≃y) {n} {i} {j} n≤i n≤j = ℚ.≤-trans
  (Q.∣p-r∣≤∣p-q∣+∣q-r∣ (x [ i ]) (x [ j ]) (y [ j ]))
  (ℚ.+-mono-≤ (regular-≥ x n≤i n≤j)
    (ℚ.≤-trans (x≃y j) (ℚ.+-mono-≤ (Q.1/[1+]-antimono n≤j) (Q.1/[1+]-antimono n≤j))))

-- Reals with equal terms are equal.
pointwise-≃ : ∀ {x y} → (∀ n → x [ n ] ≡ y [ n ]) → x ≃ y
pointwise-≃ {x} {y} eq = mk≃ λ n →
  subst (λ q → ℚ.∣ x [ n ] ℚ.- q ∣ ℚ.≤ 2/[1+ n ]) (eq n) (_≃_.bound (≃-refl {x}) n)

-- x ≃ y as soon as ∣ xₙ - yₙ ∣ ≤ c/n for a constant c (via Lemma 2.3).
≃-by-bound : ∀ {x y} c → (∀ n → ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.≤ c ℚ.* 1/[1+ n ]) → x ≃ y
≃-by-bound {x} {y} c h = eventuallyClose⇒≃ close
  where
  C : ℕ
  C = ℤ.∣ ℚ.↥ c ∣
  close : EventuallyClose x y
  close j = C ·⁺ j , λ n N≤n → ℚ.≤-trans (h n) (Q.scale-bound c C j n (Q.≤ℕ→ℚ c) N≤n)
