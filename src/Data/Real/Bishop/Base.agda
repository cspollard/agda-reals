{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's constructive real numbers: regular sequences of rationals.
--
-- Follows E. Bishop & D. Bridges, "Constructive Analysis" (1985),
-- Chapter 2.
--
-- INDEXING.  Bishop–Bridges index sequences by the positive integers.
-- We index by ℕ, shifted by one: `x [ i ]` is Bishop's x_{i+1}, and
-- `1/[1+ i ]` is Bishop's 1/(i+1).  This avoids carrying NonZero proofs
-- (and instance arguments) around; every NonZero that stdlib's `_/_`
-- demands is for a `suc _` and is solved automatically.
-- Bishop's subsequence x_{kn} is `x [ j ·⁺ i ]` with k = j+1, n = i+1.
--
-- Comments cite Bishop–Bridges by content, not by equation number;
-- precise numbers are to be added once checked against the text.
------------------------------------------------------------------------

module Data.Real.Bishop.Base where

open import Data.Nat.Base as ℕ using (ℕ; suc; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Integer.Base as ℤ using ()
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst; sym; cong; cong₂)
open import Data.Rational.Base as ℚ using (ℚ; _/_)
import Data.Rational.Properties as ℚ
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Unary using (Pred)

-- Unit fractions 1/[1+ i ], 2/[1+ i ] and the index product _·⁺_
-- (suc (j ·⁺ i) ≡ suc j * suc i) live in Data.Real.Rational.
import Data.Real.Rational as Q
open Q public using (1/[1+_]; 2/[1+_]; _·⁺_; suc-·⁺; i≤j·⁺i; ℕ→ℚ)

------------------------------------------------------------------------
-- Real numbers: regular sequences of rationals,
--   ∣ xₘ - xₙ ∣ ≤ 1/m + 1/n   (Bishop indexing).

IsRegular : (ℕ → ℚ) → Set
IsRegular x = ∀ m n → ℚ.∣ x m ℚ.- x n ∣ ℚ.≤ 1/[1+ m ] ℚ.+ 1/[1+ n ]

record ℝ : Set where
  constructor mkℝ
  field
    seq     : ℕ → ℚ
    regular : IsRegular seq

open ℝ public

infixl 10 _[_]
_[_] : ℝ → ℕ → ℚ
x [ i ] = seq x i

------------------------------------------------------------------------
-- Equality: ∣ xₙ - yₙ ∣ ≤ 2/n for all n

-- A record rather than a plain definition, so that x ≃ y determines x
-- and y during unification (see Performance.md).
infix 4 _≃_
record _≃_ (x y : ℝ) : Set where
  constructor mk≃
  field
    bound : ∀ n → ℚ.∣ x [ n ] ℚ.- y [ n ] ∣ ℚ.≤ 2/[1+ n ]

------------------------------------------------------------------------
-- Positive and nonnegative reals

-- x is positive: xₙ > 1/n for some n (the witness is data)
record Positive (x : ℝ) : Set where
  constructor positive
  field
    n     : ℕ
    bound : 1/[1+ n ] ℚ.< x [ n ]

NonNegative : Pred ℝ 0ℓ
NonNegative x = ∀ n → ℚ.- 1/[1+ n ] ℚ.≤ x [ n ]

------------------------------------------------------------------------
-- Rationals as reals: constant sequences

fromℚ-regular : ∀ q → IsRegular (λ _ → q)
fromℚ-regular q m n = subst (ℚ._≤ _) (sym (Q.∣p-p∣≡0 q))
  (ℚ.+-mono-≤ (Q.1/[1+]-nonNeg m) (Q.1/[1+]-nonNeg n))

fromℚ : ℚ → ℝ
fromℚ q = mkℝ (λ _ → q) (fromℚ-regular q)

0ℝ 1ℝ : ℝ
0ℝ = fromℚ ℚ.0ℚ
1ℝ = fromℚ ℚ.1ℚ

------------------------------------------------------------------------
-- Arithmetic

infixl 6 _+_ _-_
infixl 7 _*_
infix  8 -_

-- (x + y)ₙ = x₂ₙ + y₂ₙ
+-seq : ℝ → ℝ → ℕ → ℚ
+-seq x y n = x [ 1 ·⁺ n ] ℚ.+ y [ 1 ·⁺ n ]

-- Opaque: a proof, and comparing two sums (even identical ones) expands
-- them by eta and would otherwise normalise it (Performance.md, M13d).
opaque
  +-regular : ∀ x y → IsRegular (+-seq x y)
  +-regular x y m n = ℚ.≤-trans
    (Q.∣[p+q]-[r+s]∣≤ (x [ 1 ·⁺ m ]) (y [ 1 ·⁺ m ]) (x [ 1 ·⁺ n ]) (y [ 1 ·⁺ n ]))
    (subst (ε ℚ.≤_) (Q.+-regular-arith m n)
      (ℚ.+-mono-≤ (regular x (1 ·⁺ m) (1 ·⁺ n)) (regular y (1 ·⁺ m) (1 ·⁺ n))))
    where
    ε : ℚ
    ε = ℚ.∣ x [ 1 ·⁺ m ] ℚ.- x [ 1 ·⁺ n ] ∣ ℚ.+ ℚ.∣ y [ 1 ·⁺ m ] ℚ.- y [ 1 ·⁺ n ] ∣

_+_ : ℝ → ℝ → ℝ
x + y = mkℝ (+-seq x y) (+-regular x y)

-- (-x)ₙ = -xₙ
opaque
  neg-regular : ∀ x → IsRegular (λ n → ℚ.- x [ n ])
  neg-regular x m n =
    subst (ℚ._≤ _) (sym (Q.∣-p--q∣≡∣p-q∣ (x [ m ]) (x [ n ]))) (regular x m n)

-_ : ℝ → ℝ
- x = mkℝ (λ n → ℚ.- x [ n ]) (neg-regular x)

_-_ : ℝ → ℝ → ℝ
x - y = x + - y

-- ∣x∣ₙ = ∣xₙ∣
abs-regular : ∀ x → IsRegular (λ n → ℚ.∣ x [ n ] ∣)
abs-regular x m n = ℚ.≤-trans (Q.∣∣p∣-∣q∣∣≤∣p-q∣ (x [ m ]) (x [ n ])) (regular x m n)

∣_∣ : ℝ → ℝ
∣ x ∣ = mkℝ (λ n → ℚ.∣ x [ n ] ∣) (abs-regular x)

-- max and min, pointwise
⊔-regular : ∀ x y → IsRegular (λ n → x [ n ] ℚ.⊔ y [ n ])
⊔-regular x y m n =
  Q.∣p⊔q-r⊔s∣≤e {x [ m ]} {x [ n ]} {_} {y [ m ]} {y [ n ]} (regular x m n) (regular y m n)

⊓-regular : ∀ x y → IsRegular (λ n → x [ n ] ℚ.⊓ y [ n ])
⊓-regular x y m n =
  Q.∣p⊓q-r⊓s∣≤e {x [ m ]} {x [ n ]} {_} {y [ m ]} {y [ n ]} (regular x m n) (regular y m n)

infixl 6 _⊔_ _⊓_
_⊔_ _⊓_ : ℝ → ℝ → ℝ
x ⊔ y = mkℝ (λ n → x [ n ] ℚ.⊔ y [ n ]) (⊔-regular x y)
x ⊓ y = mkℝ (λ n → x [ n ] ℚ.⊓ y [ n ]) (⊓-regular x y)

-- Canonical bound.  Bishop–Bridges take K_x = the least integer
-- > ∣x₁∣ + 2.  We take K_x = ∣num(x₁)∣ + 2, which also satisfies
-- ∣xₙ∣ ≤ K_x for all n (canonicalBound-bound), the only property the
-- proofs use, and needs no reasoning about ceilings.
-- canonicalBound⁻ x = K_x - 1.
canonicalBound⁻ : ℝ → ℕ
canonicalBound⁻ x = suc ℤ.∣ ℚ.↥ (x [ 0 ]) ∣

canonicalBound : ℝ → ℕ
canonicalBound x = suc (canonicalBound⁻ x)

canonicalBound-bound : ∀ x n → ℚ.∣ x [ n ] ∣ ℚ.≤ ℕ→ℚ (canonicalBound x)
canonicalBound-bound x n = begin
  ℚ.∣ x [ n ] ∣                                  ≤⟨ Q.∣p∣≤∣q∣+∣p-q∣ (x [ n ]) (x [ 0 ]) ⟩
  ℚ.∣ x [ 0 ] ∣ ℚ.+ ℚ.∣ x [ n ] ℚ.- x [ 0 ] ∣    ≤⟨ ℚ.+-mono-≤ (Q.∣p∣≤∣↥p∣ (x [ 0 ]))
                                                      (ℚ.≤-trans (regular x n 0)
                                                        (ℚ.+-mono-≤ (Q.1/[1+]≤1 n) (Q.1/[1+]≤1 0))) ⟩
  ℕ→ℚ a ℚ.+ (ℚ.1ℚ ℚ.+ ℚ.1ℚ)                    ≡⟨ ℚ.+-comm (ℕ→ℚ a) _ ⟩
  (ℚ.1ℚ ℚ.+ ℚ.1ℚ) ℚ.+ ℕ→ℚ a                    ≡⟨ cong (ℚ._+ ℕ→ℚ a) (sym Q.ℕ→ℚ2≡1+1) ⟩
  ℕ→ℚ 2 ℚ.+ ℕ→ℚ a                              ≡⟨ Q.ℕ→ℚ-homo-+ 2 a ⟩
  ℕ→ℚ (canonicalBound x)                       ∎
  where open ℚ.≤-Reasoning; a = ℤ.∣ ℚ.↥ (x [ 0 ]) ∣

-- (x · y)ₙ = x₂ₖₙ · y₂ₖₙ with k = max(K_x, K_y).
-- mulBound⁻ x y = k - 1.
mulBound⁻ : ℝ → ℝ → ℕ
mulBound⁻ x y = canonicalBound⁻ x ℕ.⊔ canonicalBound⁻ y

-- The shifted index of Bishop's 2kn.
*-index : ℝ → ℝ → ℕ → ℕ
*-index x y n = mulBound⁻ x y ·⁺ (1 ·⁺ n)

n≤*-index : ∀ x y n → n ℕ.≤ *-index x y n
n≤*-index x y n = ℕ.≤-trans (i≤j·⁺i 1 n) (i≤j·⁺i (mulBound⁻ x y) (1 ·⁺ n))

-- Opaque, so that comparing x * y with x * y′ for convertible y, y′
-- compares y with y′ instead of unfolding ℚ arithmetic (see
-- Performance.md). Proofs about products say `unfolding *-seq`.
opaque
  *-seq : ℝ → ℝ → ℕ → ℚ
  *-seq x y n = x [ *-index x y n ] ℚ.* y [ *-index x y n ]

  *-regular : ∀ x y → IsRegular (*-seq x y)
  *-regular x y m n = ℚ.≤-trans (Q.∣pq-rs∣≤ (x [ a ]) (y [ a ]) (x [ b ]) (y [ b ]))
    (subst (ε ℚ.≤_) (Q.*-regular-arith k m n)
      (ℚ.+-mono-≤
        (Q.*-mono-≤-nonNeg (ℚ.0≤∣p∣ (x [ a ])) (ℚ.0≤∣p∣ (y [ a ] ℚ.- y [ b ])) (boundˣ a) (regular y a b))
        (Q.*-mono-≤-nonNeg (ℚ.0≤∣p∣ (y [ b ])) (ℚ.0≤∣p∣ (x [ a ] ℚ.- x [ b ])) (boundʸ b) (regular x a b))))
    where
    k a b : ℕ
    k = mulBound⁻ x y
    a = *-index x y m
    b = *-index x y n
    ε : ℚ
    ε = ℚ.∣ x [ a ] ∣ ℚ.* ℚ.∣ y [ a ] ℚ.- y [ b ] ∣ ℚ.+ ℚ.∣ y [ b ] ∣ ℚ.* ℚ.∣ x [ a ] ℚ.- x [ b ] ∣
    boundˣ : ∀ i → ℚ.∣ x [ i ] ∣ ℚ.≤ ℕ→ℚ (suc k)
    boundˣ i = ℚ.≤-trans (canonicalBound-bound x i)
      (Q.ℕ→ℚ-mono-≤ (s≤s (ℕ.m≤m⊔n (canonicalBound⁻ x) (canonicalBound⁻ y))))
    boundʸ : ∀ i → ℚ.∣ y [ i ] ∣ ℚ.≤ ℕ→ℚ (suc k)
    boundʸ i = ℚ.≤-trans (canonicalBound-bound y i)
      (Q.ℕ→ℚ-mono-≤ (s≤s (ℕ.m≤n⊔m (canonicalBound⁻ x) (canonicalBound⁻ y))))

_*_ : ℝ → ℝ → ℝ
x * y = mkℝ (*-seq x y) (*-regular x y)

------------------------------------------------------------------------
-- Order and apartness

infix 4 _<_ _≤_ _>_ _≥_ _#_

-- x < y iff y - x is positive and x ≤ y iff y - x is nonnegative
-- (Bishop–Bridges 2.11, 2.16), spelled out on the terms of y - x:
-- (y - x) [ n ] is definitionally y [ 1 ·⁺ n ] ℚ.- x [ 1 ·⁺ n ].
--
-- They are records rather than plain definitions. Record types are
-- injective, so unifying x < y against metas solves them at once,
-- whereas a definition would unfold through ℚ arithmetic. The fields
-- avoid mentioning _-_ on ℝ: a data or record type whose field mentions
-- our ℝ operations makes the positivity checker walk into their
-- regularity proofs, which took minutes.

record _<_ (x y : ℝ) : Set where
  constructor mk<
  field
    n     : ℕ
    bound : 1/[1+ n ] ℚ.< y [ 1 ·⁺ n ] ℚ.- x [ 1 ·⁺ n ]

record _≤_ (x y : ℝ) : Set where
  constructor mk≤
  field
    bound : ∀ n → ℚ.- 1/[1+ n ] ℚ.≤ y [ 1 ·⁺ n ] ℚ.- x [ 1 ·⁺ n ]

<⇒positive : ∀ {x y} → x < y → Positive (y - x)
<⇒positive (mk< n b) = positive n b

positive⇒< : ∀ {x y} → Positive (y - x) → x < y
positive⇒< (positive n b) = mk< n b

≤⇒nonNegative : ∀ {x y} → x ≤ y → NonNegative (y - x)
≤⇒nonNegative (mk≤ b) = b

nonNegative⇒≤ : ∀ {x y} → NonNegative (y - x) → x ≤ y
nonNegative⇒≤ b = mk≤ b

_>_ _≥_ : Rel ℝ 0ℓ
x > y = y < x
x ≥ y = y ≤ x

-- Apartness: x # y iff x < y or y < x
_#_ : Rel ℝ 0ℓ
x # y = x < y ⊎ y < x

------------------------------------------------------------------------
-- Inverse of a real apart from zero.
--
-- If x # 0 there is N with ∣xₘ∣ ≥ 1/N for all m ≥ N; Bishop–Bridges then set
--   (x⁻¹)ₙ = 1 / x_{N³}   if n < N,
--   (x⁻¹)ₙ = 1 / x_{nN²}  if n ≥ N,
-- i.e. (x⁻¹)ₙ = 1 / x_{N² max(n,N)}.

-- The witness N and its bound, shifted: ∣xₘ∣ ≥ 1/(N+1) for all m ≥ N.
record AwayFromZero (x : ℝ) : Set where
  constructor awayFromZero
  field
    N     : ℕ
    bound : ∀ m → N ℕ.≤ m → 1/[1+ N ] ℚ.≤ ℚ.∣ x [ m ] ∣

-- One term with ∣xᵢ∣ > 1/i suffices.
awayFromZero-intro : ∀ x i → 1/[1+ i ] ℚ.< ℚ.∣ x [ i ] ∣ → AwayFromZero x
awayFromZero-intro x i h with Q.∃2/[1+]≤ (ℚ.∣ x [ i ] ∣ ℚ.- 1/[1+ i ])
                                   (Q.p<q⇒0<q-p {1/[1+ i ]} {ℚ.∣ x [ i ] ∣} h)
... | N , 2/N≤ = awayFromZero N λ m N≤m →
  Q.away-bound {x [ i ]} {x [ m ]} i m N N≤m 2/N≤ (regular x i m)

-- A positive real is eventually bounded away from zero (Bishop–Bridges
-- prove xₘ ≥ 1/N for m ≥ N; we only record ∣xₘ∣ ≥ 1/N).
positive⇒awayFromZero : ∀ {x} → Positive x → AwayFromZero x
positive⇒awayFromZero {x} (positive n b) =
  awayFromZero-intro x n (ℚ.<-≤-trans {1/[1+ n ]} {x [ n ]} b (Q.p≤∣p∣ (x [ n ])))

-- 1/(2n) ≤ 1/n, used by #0⇒awayFromZero
private
  step : ∀ {q} n → 1/[1+ n ] ℚ.< q → 1/[1+ 1 ·⁺ n ] ℚ.< q
  step n = ℚ.≤-<-trans (Q.1/[1+]-antimono (ℕ.m≤m+n n _))

#0⇒awayFromZero : ∀ {x} → x # 0ℝ → AwayFromZero x
#0⇒awayFromZero {x} (inj₁ (mk< n b)) =   -- x < 0
  awayFromZero-intro x (1 ·⁺ n) (step n (begin-strict
    1/[1+ n ]               <⟨ b ⟩
    ℚ.0ℚ ℚ.+ ℚ.- xₙ         ≡⟨ ℚ.+-identityˡ (ℚ.- xₙ) ⟩
    ℚ.- xₙ                  ≤⟨ Q.-p≤∣p∣ xₙ ⟩
    ℚ.∣ xₙ ∣                ∎))
  where open ℚ.≤-Reasoning; xₙ = x [ 1 ·⁺ n ]
#0⇒awayFromZero {x} (inj₂ (mk< n b)) =   -- 0 < x
  awayFromZero-intro x (1 ·⁺ n) (step n (begin-strict
    1/[1+ n ]               <⟨ b ⟩
    xₙ ℚ.+ ℚ.- ℚ.0ℚ         ≡⟨ ℚ.+-identityʳ xₙ ⟩
    xₙ                      ≤⟨ Q.p≤∣p∣ xₙ ⟩
    ℚ.∣ xₙ ∣                ∎))
  where open ℚ.≤-Reasoning; xₙ = x [ 1 ·⁺ n ]

-- Terms beyond N are non-zero; stdlib's `1/_` needs this (passed
-- explicitly) at its call sites in inv-seq.
awayFromZero⇒nonZero : ∀ {x} (a : AwayFromZero x) m →
                       AwayFromZero.N a ℕ.≤ m → ℚ.NonZero (x [ m ])
awayFromZero⇒nonZero {x} a m N≤m =
  Q.1/[1+]≤∣p∣⇒nonZero (x [ m ]) (AwayFromZero.bound a m N≤m)

-- The shifted index of Bishop's N² max(n, N).
inv-index : ℕ → ℕ → ℕ
inv-index N n = (N ·⁺ N) ·⁺ (n ℕ.⊔ N)

N≤inv-index : ∀ N n → N ℕ.≤ inv-index N n
N≤inv-index N n = ℕ.≤-trans (ℕ.m≤n⊔m n N) (ℕ.m≤m+n (n ℕ.⊔ N) _)

inv-seq : ∀ x → AwayFromZero x → ℕ → ℚ
inv-seq x a n = ℚ.1/_ (x [ i ]) {{awayFromZero⇒nonZero a i (N≤inv-index N n)}}
  where N = AwayFromZero.N a; i = inv-index N n

inv-regular : ∀ x (a : AwayFromZero x) → IsRegular (inv-seq x a)
inv-regular x a m n = begin
  ℚ.∣ ip ℚ.- iq ∣                                ≡⟨ cong ℚ.∣_∣ (Q.recip-diff p q ip iq (inverse m) (inverse n)) ⟩
  ℚ.∣ (q ℚ.- p) ℚ.* (ip ℚ.* iq) ∣                ≡⟨ ℚ.∣p*q∣≡∣p∣*∣q∣ (q ℚ.- p) (ip ℚ.* iq) ⟩
  ℚ.∣ q ℚ.- p ∣ ℚ.* ℚ.∣ ip ℚ.* iq ∣              ≤⟨ Q.*-mono-≤-nonNeg (ℚ.0≤∣p∣ (q ℚ.- p)) (ℚ.0≤∣p∣ (ip ℚ.* iq))
                                                      (Q.∣p-q∣≤e-sym {p} {q} (regular x i j)) ∣ip*iq∣≤K² ⟩
  (1/[1+ i ] ℚ.+ 1/[1+ j ]) ℚ.* K²               ≡⟨ ℚ.*-distribʳ-+ K² 1/[1+ i ] 1/[1+ j ] ⟩
  1/[1+ i ] ℚ.* K² ℚ.+ 1/[1+ j ] ℚ.* K²          ≡⟨ cong₂ ℚ._+_ (Q.inv-regular-arith N (m ℕ.⊔ N))
                                                                    (Q.inv-regular-arith N (n ℕ.⊔ N)) ⟩
  1/[1+ m ℕ.⊔ N ] ℚ.+ 1/[1+ n ℕ.⊔ N ]            ≤⟨ ℚ.+-mono-≤ (Q.1/[1+]-antimono (ℕ.m≤m⊔n m N))
                                                               (Q.1/[1+]-antimono (ℕ.m≤m⊔n n N)) ⟩
  1/[1+ m ] ℚ.+ 1/[1+ n ]                        ∎
  where
  open ℚ.≤-Reasoning
  N = AwayFromZero.N a
  K = ℕ→ℚ (suc N)
  K² = K ℚ.* K
  i = inv-index N m
  j = inv-index N n
  p = x [ i ]
  q = x [ j ]
  ip = inv-seq x a m
  iq = inv-seq x a n
  inverse : ∀ k → x [ inv-index N k ] ℚ.* inv-seq x a k ≡ ℚ.1ℚ
  inverse k = ℚ.*-inverseʳ (x [ inv-index N k ])
    {{awayFromZero⇒nonZero a (inv-index N k) (N≤inv-index N k)}}
  recip-bound : ∀ k → ℚ.∣ inv-seq x a k ∣ ℚ.≤ K
  recip-bound k = Q.recip-bound N (x [ inv-index N k ]) (inv-seq x a k)
    (AwayFromZero.bound a (inv-index N k) (N≤inv-index N k)) (inverse k)
  ∣ip*iq∣≤K² : ℚ.∣ ip ℚ.* iq ∣ ℚ.≤ K²
  ∣ip*iq∣≤K² = subst (ℚ._≤ K²) (sym (ℚ.∣p*q∣≡∣p∣*∣q∣ ip iq))
    (Q.*-mono-≤-nonNeg (ℚ.0≤∣p∣ ip) (ℚ.0≤∣p∣ iq) (recip-bound m) (recip-bound n))

-- The result depends on the proof of x # 0ℝ, but only up to _≃_
-- (inv-cong in Data.Real.Bishop.Properties.Field).
inv : (x : ℝ) → x # 0ℝ → ℝ
inv x x#0 = mkℝ (inv-seq x a) (inv-regular x a)
  where
  a : AwayFromZero x
  a = #0⇒awayFromZero x#0
