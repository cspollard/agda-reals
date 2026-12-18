{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Auxiliary facts about the rationals used by the constructions of the
-- reals: unit fractions 1/(i+1), and estimates for ∣ p - q ∣.
--
-- Equalities between concrete rationals are proved by transferring to
-- unnormalised rationals (toℚᵘ), where they reduce to integer
-- arithmetic; ring identities use stdlib's ring solver.
------------------------------------------------------------------------

module Data.Real.Rational where

open import Data.Nat.Base as ℕ using (ℕ; suc; s≤s; z≤n)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤ
import Data.Nat.Properties as ℕ
open import Data.Rational.Base
open import Data.Rational.Properties
open import Data.Rational.Unnormalised.Base as ℚᵘ
  using (ℚᵘ; mkℚᵘ; *≤*)
  renaming (_≃_ to _≃ᵘ_; _≤_ to _≤ᵘ_; _<_ to _<ᵘ_)
import Data.Rational.Unnormalised.Properties as ℚᵘ
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum.Base using ([_,_]′)
open import Data.Product.Base using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality

open +-*-Solver using (solve; _:=_; _:+_; _:-_; _:*_; :-_)
open ≤-Reasoning

-- Generalised implicit arguments are bound in order of first occurrence.
private
  variable
    p q r s e : ℚ

------------------------------------------------------------------------
-- Transfer to unnormalised rationals

-- i / (n+1) is, by definition, fromℚᵘ (mkℚᵘ i n).
toℚᵘ-/ : ∀ i n → toℚᵘ (i / suc n) ≃ᵘ mkℚᵘ i n
toℚᵘ-/ i n = toℚᵘ-fromℚᵘ (mkℚᵘ i n)

/-≤ : ∀ {i j m n} → i ℤ.* + suc n ℤ.≤ j ℤ.* + suc m → i / suc m ≤ j / suc n
/-≤ {i} {j} {m} {n} h = toℚᵘ-cancel-≤
  (ℚᵘ.≤-respʳ-≃ (ℚᵘ.≃-sym (toℚᵘ-/ j n))
  (ℚᵘ.≤-respˡ-≃ (ℚᵘ.≃-sym (toℚᵘ-/ i m)) (*≤* h)))

/-< : ∀ {i j m n} → i ℤ.* + suc n ℤ.< j ℤ.* + suc m → i / suc m < j / suc n
/-< {i} {j} {m} {n} h = toℚᵘ-cancel-<
  (ℚᵘ.<-respʳ-≃ (ℚᵘ.≃-sym (toℚᵘ-/ j n))
  (ℚᵘ.<-respˡ-≃ (ℚᵘ.≃-sym (toℚᵘ-/ i m)) (ℚᵘ.*<* h)))

------------------------------------------------------------------------
-- Unit fractions and index arithmetic

-- 1/(i+1)
-- Opaque: unfolding it exposes stdlib's gcd-based normalisation, which
-- makes unification very slow.  Lemmas below that need the definition
-- say `unfolding 1/[1+_]`.
opaque
  1/[1+_] : ℕ → ℚ
  1/[1+ i ] = + 1 / suc i

-- j ·⁺ i is the shifted index of the position (j+1)(i+1):
-- suc (j ·⁺ i) = suc j * suc i holds definitionally.
infixl 7 _·⁺_
_·⁺_ : ℕ → ℕ → ℕ
j ·⁺ i = i ℕ.+ j ℕ.* suc i

-- 2/(i+1), as a sum so that it unfolds directly in estimates.
2/[1+_] : ℕ → ℚ
2/[1+ i ] = 1/[1+ i ] + 1/[1+ i ]

suc-·⁺ : ∀ j i → suc (j ·⁺ i) ≡ suc j ℕ.* suc i
suc-·⁺ j i = refl

i≤j·⁺i : ∀ j i → i ℕ.≤ j ·⁺ i
i≤j·⁺i j i = ℕ.m≤m+n i (j ℕ.* suc i)

opaque
  unfolding 1/[1+_]
  1/[1+]-pos : ∀ i → 0ℚ < 1/[1+ i ]
  1/[1+]-pos i = /-< {+ 0} {+ 1} {0} {i}
    (subst (ℤ._< + 1) (sym (ℤ.*-zeroˡ (+ suc i))) (ℤ.+<+ (s≤s z≤n)))

1/[1+]-nonNeg : ∀ i → 0ℚ ≤ 1/[1+ i ]
1/[1+]-nonNeg i = <⇒≤ (1/[1+]-pos i)

opaque
  unfolding 1/[1+_]
  1/[1+]-antimono : ∀ {i j} → i ℕ.≤ j → 1/[1+ j ] ≤ 1/[1+ i ]
  1/[1+]-antimono {i} {j} i≤j = /-≤ {+ 1} {+ 1} {j} {i}
    (subst₂ ℤ._≤_ (sym (ℤ.*-identityˡ _)) (sym (ℤ.*-identityˡ _)) (ℤ.+≤+ (s≤s i≤j)))

opaque
  unfolding 1/[1+_]
  1/[1+]≤1 : ∀ i → 1/[1+ i ] ≤ 1ℚ
  1/[1+]≤1 i = 1/[1+]-antimono {0} {i} z≤n

opaque
  unfolding 1/[1+_]
  1/[1+]-·⁺ : ∀ j i → 1/[1+ j ·⁺ i ] ≡ 1/[1+ j ] * 1/[1+ i ]
  1/[1+]-·⁺ j i = toℚᵘ-injective (ℚᵘ.≃-trans
    -- mkℚᵘ 1 (j ·⁺ i) is, by computation, mkℚᵘ 1 j ℚᵘ.* mkℚᵘ 1 i
    (toℚᵘ-/ (+ 1) (j ·⁺ i))
    (ℚᵘ.≃-trans
      (ℚᵘ.*-cong (ℚᵘ.≃-sym (toℚᵘ-/ (+ 1) j)) (ℚᵘ.≃-sym (toℚᵘ-/ (+ 1) i)))
      (ℚᵘ.≃-sym (toℚᵘ-homo-* 1/[1+ j ] 1/[1+ i ]))))

opaque
  unfolding 1/[1+_]
  ½+½≡1 : 1/[1+ 1 ] + 1/[1+ 1 ] ≡ 1ℚ
  ½+½≡1 = refl

-- Two halves make a whole: 1/(2n) + 1/(2n) = 1/n.
1/[1+1·⁺]-half : ∀ i → 1/[1+ 1 ·⁺ i ] + 1/[1+ 1 ·⁺ i ] ≡ 1/[1+ i ]
1/[1+1·⁺]-half i = begin-equality
  h + h                     ≡⟨ cong₂ _+_ (1/[1+]-·⁺ 1 i) (1/[1+]-·⁺ 1 i) ⟩
  c * u + c * u             ≡⟨ sym (*-distribʳ-+ u c c) ⟩
  (c + c) * u               ≡⟨ cong (_* u) ½+½≡1 ⟩
  1ℚ * u                    ≡⟨ *-identityˡ u ⟩
  u                         ∎
  where h = 1/[1+ 1 ·⁺ i ]; u = 1/[1+ i ]; c = 1/[1+ 1 ]

------------------------------------------------------------------------
-- Natural numbers as rationals, n / 1 (opaque, for the same reason as
-- 1/[1+_])

opaque
  ℕ→ℚ : ℕ → ℚ
  ℕ→ℚ n = + n / 1

opaque
  unfolding ℕ→ℚ 1/[1+_]
  ℕ→ℚ2≡1+1 : ℕ→ℚ 2 ≡ 1ℚ + 1ℚ
  ℕ→ℚ2≡1+1 = refl

opaque
  unfolding ℕ→ℚ
  ℕ→ℚ-mono-≤ : ∀ {m n} → m ℕ.≤ n → ℕ→ℚ m ≤ ℕ→ℚ n
  ℕ→ℚ-mono-≤ {m} {n} m≤n = /-≤ {+ m} {+ n} {0} {0}
    (subst₂ ℤ._≤_ (sym (ℤ.*-identityʳ (+ m))) (sym (ℤ.*-identityʳ (+ n))) (ℤ.+≤+ m≤n))

opaque
  unfolding ℕ→ℚ
  ℕ→ℚ-homo-+ : ∀ m n → ℕ→ℚ m + ℕ→ℚ n ≡ ℕ→ℚ (m ℕ.+ n)
  ℕ→ℚ-homo-+ m n = toℚᵘ-injective (ℚᵘ.≃-trans (toℚᵘ-homo-+ (ℕ→ℚ m) (ℕ→ℚ n))
    (ℚᵘ.≃-trans (ℚᵘ.+-cong (toℚᵘ-/ (+ m) 0) (toℚᵘ-/ (+ n) 0))
    (ℚᵘ.≃-trans (ℚᵘ.*≡* (trans (ℤ.*-identityʳ _)
                  (trans (cong₂ ℤ._+_ (ℤ.*-identityʳ (+ m)) (ℤ.*-identityʳ (+ n)))
                  (trans (sym (ℤ.pos-+ m n)) (sym (ℤ.*-identityʳ _))))))
    (ℚᵘ.≃-sym (toℚᵘ-/ (+ (m ℕ.+ n)) 0)))))

-- ℕ→ℚ on zero, one and successor.
opaque
  unfolding ℕ→ℚ

  ℕ→ℚ-zero : ℕ→ℚ 0 ≡ 0ℚ
  ℕ→ℚ-zero = refl

  ℕ→ℚ-one : ℕ→ℚ 1 ≡ 1ℚ
  ℕ→ℚ-one = refl

ℕ→ℚ-suc : ∀ n → ℕ→ℚ (suc n) ≡ 1ℚ + ℕ→ℚ n
ℕ→ℚ-suc n = trans (sym (ℕ→ℚ-homo-+ 1 n)) (cong (_+ ℕ→ℚ n) ℕ→ℚ-one)

-- (m+1) · 1/(m+1) = 1
opaque
  unfolding 1/[1+_] ℕ→ℚ
  ℕ→ℚ[1+m]*1/[1+m] : ∀ m → ℕ→ℚ (suc m) * 1/[1+ m ] ≡ 1ℚ
  ℕ→ℚ[1+m]*1/[1+m] m = toℚᵘ-injective (ℚᵘ.≃-trans (toℚᵘ-homo-* (ℕ→ℚ (suc m)) 1/[1+ m ])
    (ℚᵘ.≃-trans (ℚᵘ.*-cong (toℚᵘ-/ (+ suc m) 0) (toℚᵘ-/ (+ 1) m))
    (ℚᵘ.*≡* (trans (ℤ.*-identityʳ _) (trans (ℤ.*-identityʳ _)
      (trans (cong (λ k → + suc k) (sym (ℕ.+-identityʳ m))) (sym (ℤ.*-identityˡ _))))))))

-- A rational is bounded by the absolute value of its numerator.
opaque
  unfolding ℕ→ℚ
  ∣p∣≤∣↥p∣ : ∀ p → ∣ p ∣ ≤ ℕ→ℚ ℤ.∣ ↥ p ∣
  ∣p∣≤∣↥p∣ (mkℚ n d _) = toℚᵘ-cancel-≤
    (ℚᵘ.≤-respʳ-≃ (ℚᵘ.≃-sym (toℚᵘ-/ (+ ℤ.∣ n ∣) 0))
    (*≤* (ℤ.*-monoˡ-≤-nonNeg (+ ℤ.∣ n ∣) (ℤ.+≤+ (s≤s z≤n)))))

------------------------------------------------------------------------
-- Absolute value

p≤∣p∣ : ∀ p → p ≤ ∣ p ∣
p≤∣p∣ (mkℚ (+ _)    _ _) = ≤-refl
p≤∣p∣ p@(mkℚ ℤ.-[1+ _ ] _ _) = ≤-trans (nonPositive⁻¹ p) (0≤∣p∣ p)

-p≤∣p∣ : ∀ p → - p ≤ ∣ p ∣
-p≤∣p∣ p = subst (- p ≤_) (∣-p∣≡∣p∣ p) (p≤∣p∣ (- p))

∣p∣≤e-intro : p ≤ e → - p ≤ e → ∣ p ∣ ≤ e
∣p∣≤e-intro {p} p≤e -p≤e =
  [ (λ eq → subst (_≤ _) (sym eq) p≤e)
  , (λ eq → subst (_≤ _) (sym eq) -p≤e)
  ]′ (∣p∣≡p∨∣p∣≡-p p)

-- The absolute value is the maximum of p and - p.
∣p∣≡p⊔-p : ∀ p → ∣ p ∣ ≡ p ⊔ - p
∣p∣≡p⊔-p p = ≤-antisym
  (∣p∣≤e-intro (p≤p⊔q p (- p)) (p≤q⊔p p (- p)))
  (⊔-lub (p≤∣p∣ p) (-p≤∣p∣ p))

-- The numerator of ∣ p ∣ has the absolute value of the numerator of p.
∣↥∣p∣∣≡∣↥p∣ : ∀ p → ℤ.∣ ↥ ∣ p ∣ ∣ ≡ ℤ.∣ ↥ p ∣
∣↥∣p∣∣≡∣↥p∣ (mkℚ (+ _)      _ _) = refl
∣↥∣p∣∣≡∣↥p∣ (mkℚ ℤ.-[1+ _ ] _ _) = refl

------------------------------------------------------------------------
-- Moving terms across an inequality

p-q≤e⇒p≤q+e : p - q ≤ e → p ≤ q + e
p-q≤e⇒p≤q+e {p} {q} {e} h = begin
  p             ≡⟨ solve 2 (λ p q → p := q :+ (p :- q)) refl p q ⟩
  q + (p - q)   ≤⟨ +-monoʳ-≤ q h ⟩
  q + e         ∎

p≤q+e⇒p-q≤e : p ≤ q + e → p - q ≤ e
p≤q+e⇒p-q≤e {p} {q} {e} h = begin
  p - q         ≤⟨ +-monoˡ-≤ (- q) h ⟩
  q + e - q     ≡⟨ solve 2 (λ q e → q :+ e :- q := e) refl q e ⟩
  e             ∎

p≤q+e⇒p-e≤q : p ≤ q + e → p - e ≤ q
p≤q+e⇒p-e≤q {p} {q} {e} h = begin
  p - e         ≤⟨ +-monoˡ-≤ (- e) h ⟩
  q + e - e     ≡⟨ solve 2 (λ q e → q :+ e :- e := q) refl q e ⟩
  q             ∎

p-e≤q⇒p≤q+e : p - e ≤ q → p ≤ q + e
p-e≤q⇒p≤q+e {p} {e} {q} h = begin
  p             ≡⟨ solve 2 (λ p e → p := p :- e :+ e) refl p e ⟩
  p - e + e     ≤⟨ +-monoˡ-≤ e h ⟩
  q + e         ∎

------------------------------------------------------------------------
-- Closeness: estimates for ∣ p - q ∣

∣p-p∣≡0 : ∀ p → ∣ p - p ∣ ≡ 0ℚ
∣p-p∣≡0 p = cong ∣_∣ (+-inverseʳ p)

∣p-q∣≡∣q-p∣ : ∀ p q → ∣ p - q ∣ ≡ ∣ q - p ∣
∣p-q∣≡∣q-p∣ p q = trans
  (sym (∣-p∣≡∣p∣ (p - q)))
  (cong ∣_∣ (solve 2 (λ p q → :- (p :- q) := q :- p) refl p q))

∣p-q∣≤e-sym : ∣ p - q ∣ ≤ e → ∣ q - p ∣ ≤ e
∣p-q∣≤e-sym {p} {q} = subst (_≤ _) (∣p-q∣≡∣q-p∣ p q)

∣p-q∣≤e⇒p≤q+e : ∣ p - q ∣ ≤ e → p ≤ q + e
∣p-q∣≤e⇒p≤q+e {p} {q} {e} h = p-q≤e⇒p≤q+e {p} {q} {e} (≤-trans (p≤∣p∣ (p - q)) h)

∣p-q∣≤e⇒p-e≤q : ∣ p - q ∣ ≤ e → p - e ≤ q
∣p-q∣≤e⇒p-e≤q {p} {q} {e} h = p≤q+e⇒p-e≤q {p} {q} {e} (∣p-q∣≤e⇒p≤q+e h)

∣p-q∣≤e-intro : p ≤ q + e → q ≤ p + e → ∣ p - q ∣ ≤ e
∣p-q∣≤e-intro {p} {q} {e} p≤q+e q≤p+e = ∣p∣≤e-intro
  (p≤q+e⇒p-q≤e p≤q+e)
  (subst (_≤ e) (solve 2 (λ p q → q :- p := :- (p :- q)) refl p q)
    (p≤q+e⇒p-q≤e q≤p+e))

∣p∣≤∣q∣+∣p-q∣ : ∀ p q → ∣ p ∣ ≤ ∣ q ∣ + ∣ p - q ∣
∣p∣≤∣q∣+∣p-q∣ p q = begin
  ∣ p ∣               ≡⟨ cong ∣_∣ (solve 2 (λ p q → p := q :+ (p :- q)) refl p q) ⟩
  ∣ q + (p - q) ∣     ≤⟨ ∣p+q∣≤∣p∣+∣q∣ q (p - q) ⟩
  ∣ q ∣ + ∣ p - q ∣   ∎

-- Triangle inequality
∣p-r∣≤∣p-q∣+∣q-r∣ : ∀ p q r → ∣ p - r ∣ ≤ ∣ p - q ∣ + ∣ q - r ∣
∣p-r∣≤∣p-q∣+∣q-r∣ p q r = begin
  ∣ p - r ∣                 ≡⟨ cong ∣_∣ (solve 3 (λ p q r → p :- r := (p :- q) :+ (q :- r)) refl p q r) ⟩
  ∣ (p - q) + (q - r) ∣     ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (p - q) (q - r) ⟩
  ∣ p - q ∣ + ∣ q - r ∣     ∎

∣-p--q∣≡∣p-q∣ : ∀ p q → ∣ - p - - q ∣ ≡ ∣ p - q ∣
∣-p--q∣≡∣p-q∣ p q = trans
  (cong ∣_∣ (solve 2 (λ p q → :- p :- :- q := :- (p :- q)) refl p q))
  (∣-p∣≡∣p∣ (p - q))

∣∣p∣-∣q∣∣≤∣p-q∣ : ∀ p q → ∣ ∣ p ∣ - ∣ q ∣ ∣ ≤ ∣ p - q ∣
∣∣p∣-∣q∣∣≤∣p-q∣ p q = ∣p-q∣≤e-intro
  (∣p∣≤∣q∣+∣p-q∣ p q)
  (subst (λ e → ∣ q ∣ ≤ ∣ p ∣ + e) (∣p-q∣≡∣q-p∣ q p) (∣p∣≤∣q∣+∣p-q∣ q p))

∣[p+q]-[r+s]∣≤ : ∀ p q r s → ∣ (p + q) - (r + s) ∣ ≤ ∣ p - r ∣ + ∣ q - s ∣
∣[p+q]-[r+s]∣≤ p q r s = begin
  ∣ (p + q) - (r + s) ∣     ≡⟨ cong ∣_∣ (solve 4 (λ p q r s →
                                 (p :+ q) :- (r :+ s) := (p :- r) :+ (q :- s)) refl p q r s) ⟩
  ∣ (p - r) + (q - s) ∣     ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (p - r) (q - s) ⟩
  ∣ p - r ∣ + ∣ q - s ∣     ∎

∣pq-rs∣≤ : ∀ p q r s → ∣ p * q - r * s ∣ ≤ ∣ p ∣ * ∣ q - s ∣ + ∣ s ∣ * ∣ p - r ∣
∣pq-rs∣≤ p q r s = begin
  ∣ p * q - r * s ∣                       ≡⟨ cong ∣_∣ (solve 4 (λ p q r s →
                                               p :* q :- r :* s := p :* (q :- s) :+ s :* (p :- r))
                                               refl p q r s) ⟩
  ∣ p * (q - s) + s * (p - r) ∣           ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (p * (q - s)) (s * (p - r)) ⟩
  ∣ p * (q - s) ∣ + ∣ s * (p - r) ∣       ≡⟨ cong₂ _+_ (∣p*q∣≡∣p∣*∣q∣ p (q - s)) (∣p*q∣≡∣p∣*∣q∣ s (p - r)) ⟩
  ∣ p ∣ * ∣ q - s ∣ + ∣ s ∣ * ∣ p - r ∣   ∎

∣p⊔q-r⊔s∣≤e : ∣ p - r ∣ ≤ e → ∣ q - s ∣ ≤ e → ∣ (p ⊔ q) - (r ⊔ s) ∣ ≤ e
∣p⊔q-r⊔s∣≤e {p} {r} {e} {q} {s} h₁ h₂ = ∣p-q∣≤e-intro
  (bound {p} {q} {r} {s} h₁ h₂)
  (bound {r} {s} {p} {q} (∣p-q∣≤e-sym {p} {r} h₁) (∣p-q∣≤e-sym {q} {s} h₂))
  where
  bound : ∀ {p q r s} → ∣ p - r ∣ ≤ e → ∣ q - s ∣ ≤ e → p ⊔ q ≤ r ⊔ s + e
  bound {p} {q} {r} {s} h₁ h₂ = ⊔-lub
    (≤-trans (∣p-q∣≤e⇒p≤q+e {p} {r} h₁) (+-monoˡ-≤ e (p≤p⊔q r s)))
    (≤-trans (∣p-q∣≤e⇒p≤q+e {q} {s} h₂) (+-monoˡ-≤ e (p≤q⊔p r s)))

∣p⊓q-r⊓s∣≤e : ∣ p - r ∣ ≤ e → ∣ q - s ∣ ≤ e → ∣ (p ⊓ q) - (r ⊓ s) ∣ ≤ e
∣p⊓q-r⊓s∣≤e {p} {r} {e} {q} {s} h₁ h₂ = ∣p-q∣≤e-intro
  (bound {p} {q} {r} {s} h₁ h₂)
  (bound {r} {s} {p} {q} (∣p-q∣≤e-sym {p} {r} h₁) (∣p-q∣≤e-sym {q} {s} h₂))
  where
  bound : ∀ {p q r s} → ∣ p - r ∣ ≤ e → ∣ q - s ∣ ≤ e → p ⊓ q ≤ r ⊓ s + e
  bound {p} {q} {r} {s} h₁ h₂ = p-e≤q⇒p≤q+e {p ⊓ q} {e} {r ⊓ s} (⊓-glb
    (≤-trans (+-monoˡ-≤ (- e) (p⊓q≤p p q)) (∣p-q∣≤e⇒p-e≤q {p} {r} h₁))
    (≤-trans (+-monoˡ-≤ (- e) (p⊓q≤q p q)) (∣p-q∣≤e⇒p-e≤q {q} {s} h₂)))

------------------------------------------------------------------------
-- Sums

-- The arithmetic behind regularity of sums (subsequence x_{2n}):
--   (1/(2m) + 1/(2n)) + (1/(2m) + 1/(2n)) = 1/m + 1/n.
+-regular-arith : ∀ m n →
  let ε = 1/[1+ 1 ·⁺ m ] + 1/[1+ 1 ·⁺ n ] in ε + ε ≡ 1/[1+ m ] + 1/[1+ n ]
+-regular-arith m n = begin-equality
  (hm + hn) + (hm + hn)   ≡⟨ solve 2 (λ hm hn → (hm :+ hn) :+ (hm :+ hn) := (hm :+ hm) :+ (hn :+ hn)) refl hm hn ⟩
  (hm + hm) + (hn + hn)   ≡⟨ cong₂ _+_ (1/[1+1·⁺]-half m) (1/[1+1·⁺]-half n) ⟩
  1/[1+ m ] + 1/[1+ n ]   ∎
  where hm = 1/[1+ 1 ·⁺ m ]; hn = 1/[1+ 1 ·⁺ n ]

------------------------------------------------------------------------
-- Products

*-mono-≤-nonNeg : 0ℚ ≤ p → 0ℚ ≤ r → p ≤ q → r ≤ s → p * r ≤ q * s
*-mono-≤-nonNeg {p} {r} {q} {s} 0≤p 0≤r p≤q r≤s = ≤-trans
  (*-monoʳ-≤-nonNeg r {{nonNegative 0≤r}} p≤q)
  (*-monoˡ-≤-nonNeg q {{nonNegative (≤-trans 0≤p p≤q)}} r≤s)

opaque
  unfolding ℕ→ℚ
  0≤ℕ→ℚ : ∀ n → 0ℚ ≤ ℕ→ℚ n
  0≤ℕ→ℚ n = ℕ→ℚ-mono-≤ {0} {n} z≤n

-- The arithmetic behind regularity of products (Bishop–Bridges'
-- choice of the subsequence x_{2kn}): with K = k+1,
--   K (1/(2Km) + 1/(2Kn)) + K (1/(2Km) + 1/(2Kn)) = 1/m + 1/n.
*-regular-arith : ∀ k m n →
  let K = ℕ→ℚ (suc k)
      e = 1/[1+ k ·⁺ (1 ·⁺ m) ] + 1/[1+ k ·⁺ (1 ·⁺ n) ]
  in K * e + K * e ≡ 1/[1+ m ] + 1/[1+ n ]
*-regular-arith k m n = begin-equality
  K * ε + K * ε
    ≡⟨ cong (λ ε → K * ε + K * ε) (cong₂ _+_ (1/[1+]-·⁺ k (1 ·⁺ m)) (1/[1+]-·⁺ k (1 ·⁺ n))) ⟩
  K * (c * hm + c * hn) + K * (c * hm + c * hn)
    ≡⟨ solve 4 (λ K c hm hn → K :* (c :* hm :+ c :* hn) :+ K :* (c :* hm :+ c :* hn)
                          := (K :* c) :* ((hm :+ hm) :+ (hn :+ hn))) refl K c hm hn ⟩
  (K * c) * ((hm + hm) + (hn + hn))
    ≡⟨ cong₂ _*_ (ℕ→ℚ[1+m]*1/[1+m] k) (cong₂ _+_ (1/[1+1·⁺]-half m) (1/[1+1·⁺]-half n)) ⟩
  1ℚ * (1/[1+ m ] + 1/[1+ n ])
    ≡⟨ *-identityˡ _ ⟩
  1/[1+ m ] + 1/[1+ n ] ∎
  where
  K = ℕ→ℚ (suc k)
  ε = 1/[1+ k ·⁺ (1 ·⁺ m) ] + 1/[1+ k ·⁺ (1 ·⁺ n) ]
  c = 1/[1+ k ]
  hm = 1/[1+ 1 ·⁺ m ]
  hn = 1/[1+ 1 ·⁺ n ]

------------------------------------------------------------------------
-- Bounds away from zero, and reciprocals

p<q⇒0<q-p : p < q → 0ℚ < q - p
p<q⇒0<q-p {p} {q} p<q = begin-strict
  0ℚ      ≡⟨ sym (+-inverseʳ p) ⟩
  p - p   <⟨ +-monoˡ-< (- p) p<q ⟩
  q - p   ∎

-- Every positive rational exceeds some 1/(N+1).
opaque
  unfolding 1/[1+_]
  ∃1/[1+]≤ : ∀ {p} → 0ℚ < p → Σ ℕ (λ N → 1/[1+ N ] ≤ p)
  ∃1/[1+]≤ {mkℚ ℤ.+[1+ k ] d _} _ = d , toℚᵘ-cancel-≤
    (ℚᵘ.≤-respˡ-≃ (ℚᵘ.≃-sym (toℚᵘ-/ (+ 1) d))
    (*≤* (ℤ.*-monoʳ-≤-nonNeg (+ suc d) {+ 1} {ℤ.+[1+ k ]} (ℤ.+≤+ (s≤s z≤n)))))
  ∃1/[1+]≤ {mkℚ (+ 0)      _ _} (*<* h) = ⊥-elim (ℤ.<-irrefl refl h)
  ∃1/[1+]≤ {mkℚ ℤ.-[1+ n ] _ _} (*<* h) = ⊥-elim (0≮neg (subst (+ 0 ℤ.<_) (ℤ.*-identityʳ ℤ.-[1+ n ]) h))
    where 0≮neg : ∀ {n} → ¬ (+ 0 ℤ.< ℤ.-[1+ n ])
          0≮neg ()

-- Every positive rational exceeds some 2/(N+1).
∃2/[1+]≤ : ∀ {p} → 0ℚ < p → Σ ℕ (λ N → 2/[1+ N ] ≤ p)
∃2/[1+]≤ {p} 0<p with ∃1/[1+]≤ 0<p
... | M , 1/M≤p = 1 ·⁺ M , subst (_≤ p) (sym (1/[1+1·⁺]-half M)) 1/M≤p

1/[1+]≤∣p∣⇒nonZero : ∀ {N} p → 1/[1+ N ] ≤ ∣ p ∣ → NonZero p
1/[1+]≤∣p∣⇒nonZero {N} p h = ≢-nonZero {p} λ p≡0 →
  <-irrefl {0ℚ} refl (<-≤-trans (1/[1+]-pos N) (≤-trans h (≤-reflexive (cong ∣_∣ p≡0))))

-- If ∣p∣ ≥ 1/(N+1) and p q = 1 then ∣q∣ ≤ N+1.
recip-bound : ∀ N p q → 1/[1+ N ] ≤ ∣ p ∣ → p * q ≡ 1ℚ → ∣ q ∣ ≤ ℕ→ℚ (suc N)
recip-bound N p q h pq≡1 = begin
  ∣ q ∣                     ≡⟨ sym (trans (cong (_* ∣ q ∣) (ℕ→ℚ[1+m]*1/[1+m] N)) (*-identityˡ ∣ q ∣)) ⟩
  (K * c) * ∣ q ∣           ≡⟨ *-assoc K c ∣ q ∣ ⟩
  K * (c * ∣ q ∣)           ≤⟨ *-monoˡ-≤-nonNeg K {{nonNegative (0≤ℕ→ℚ (suc N))}}
                                 (*-monoʳ-≤-nonNeg ∣ q ∣ {{∣-∣-nonNeg q}} h) ⟩
  K * (∣ p ∣ * ∣ q ∣)       ≡⟨ cong (K *_) (trans (sym (∣p*q∣≡∣p∣*∣q∣ p q)) (cong ∣_∣ pq≡1)) ⟩
  K * 1ℚ                    ≡⟨ *-identityʳ K ⟩
  K                         ∎
  where K = ℕ→ℚ (suc N); c = 1/[1+ N ]

-- 1/p - 1/q = (q - p) · (1/p · 1/q), stated for any inverses ip, iq.
recip-diff : ∀ p q ip iq → p * ip ≡ 1ℚ → q * iq ≡ 1ℚ → ip - iq ≡ (q - p) * (ip * iq)
recip-diff p q ip iq p·ip≡1 q·iq≡1 = sym (begin-equality
  (q - p) * (ip * iq)              ≡⟨ solve 4 (λ p q ip iq → (q :- p) :* (ip :* iq)
                                        := (q :* iq) :* ip :- (p :* ip) :* iq) refl p q ip iq ⟩
  (q * iq) * ip - (p * ip) * iq    ≡⟨ cong₂ (λ u v → u * ip - v * iq) q·iq≡1 p·ip≡1 ⟩
  1ℚ * ip - 1ℚ * iq                ≡⟨ cong₂ (λ u v → u - v) (*-identityˡ ip) (*-identityˡ iq) ⟩
  ip - iq                          ∎)

-- The arithmetic behind regularity of inverses (Bishop–Bridges'
-- subsequence x_{n N²}): with K = N+1, 1/(K² m) · K² = 1/m.
inv-regular-arith : ∀ N m → 1/[1+ (N ·⁺ N) ·⁺ m ] * ((ℕ→ℚ (suc N)) * (ℕ→ℚ (suc N))) ≡ 1/[1+ m ]
inv-regular-arith N m = begin-equality
  1/[1+ (N ·⁺ N) ·⁺ m ] * (K * K)  ≡⟨ cong (_* (K * K)) (trans (1/[1+]-·⁺ (N ·⁺ N) m) (cong (_* u) (1/[1+]-·⁺ N N))) ⟩
  (c * c * u) * (K * K)            ≡⟨ solve 3 (λ K c u → (c :* c :* u) :* (K :* K) := (K :* c) :* (K :* c) :* u) refl K c u ⟩
  (K * c) * (K * c) * u            ≡⟨ cong (λ w → w * w * u) (ℕ→ℚ[1+m]*1/[1+m] N) ⟩
  1ℚ * 1ℚ * u                      ≡⟨ *-identityˡ u ⟩
  u                                ∎
  where K = ℕ→ℚ (suc N); c = 1/[1+ N ]; u = 1/[1+ m ]

------------------------------------------------------------------------
-- Approximation arguments (equality of reals, Bishop–Bridges 2.3)

-- 1/(2i) < 1/i
1/[1+1·⁺]<1/[1+] : ∀ i → 1/[1+ 1 ·⁺ i ] < 1/[1+ i ]
1/[1+1·⁺]<1/[1+] i = begin-strict
  h           ≡⟨ sym (+-identityʳ h) ⟩
  h + 0ℚ      <⟨ +-monoʳ-< h {0ℚ} {h} (1/[1+]-pos (1 ·⁺ i)) ⟩
  h + h       ≡⟨ 1/[1+1·⁺]-half i ⟩
  1/[1+ i ]   ∎
  where h = 1/[1+ 1 ·⁺ i ]

-- If p ≤ q + 1/j for every j, then p ≤ q.
≤-from-1/[1+] : (∀ j → p ≤ q + 1/[1+ j ]) → p ≤ q
≤-from-1/[1+] {p} {q} h = ≮⇒≥ {q} {p} λ q<p → contradiction (∃1/[1+]≤ (p<q⇒0<q-p q<p))
  where
  contradiction : Σ ℕ (λ N → 1/[1+ N ] ≤ p - q) → ⊥
  contradiction (N , 1/N≤) = <-irrefl {p} refl (begin-strict
    p                       ≤⟨ h (1 ·⁺ N) ⟩
    q + 1/[1+ 1 ·⁺ N ]      <⟨ +-monoʳ-< q (1/[1+1·⁺]<1/[1+] N) ⟩
    q + 1/[1+ N ]           ≤⟨ +-monoʳ-≤ q 1/N≤ ⟩
    q + (p - q)             ≡⟨ solve 2 (λ p q → q :+ (p :- q) := p) refl p q ⟩
    p                       ∎)

-- With ε = 1/(4j): if b ≤ ε and c ≤ ε then
--   (a + b) + (c + (b + a)) ≤ 2a + 1/j.
close-arith : ∀ {a b c} j → let ε = 1/[1+ 1 ·⁺ (1 ·⁺ j) ] in
  b ≤ ε → c ≤ ε → (a + b) + (c + (b + a)) ≤ (a + a) + 1/[1+ j ]
close-arith {a} {b} {c} j b≤ε c≤ε = begin
  (a + b) + (c + (b + a))
    ≡⟨ solve 3 (λ a b c → (a :+ b) :+ (c :+ (b :+ a)) := (a :+ a) :+ ((b :+ b) :+ c)) refl a b c ⟩
  (a + a) + ((b + b) + c)
    ≤⟨ +-monoʳ-≤ (a + a) (+-mono-≤ (+-mono-≤ b≤ε b≤ε) c≤2ε) ⟩
  (a + a) + ((ε + ε) + (ε + ε))
    ≡⟨ cong (λ t → (a + a) + t) (trans (cong₂ _+_ (1/[1+1·⁺]-half (1 ·⁺ j)) (1/[1+1·⁺]-half (1 ·⁺ j)))
                                (1/[1+1·⁺]-half j)) ⟩
  (a + a) + 1/[1+ j ] ∎
  where
  ε : ℚ
  ε = 1/[1+ 1 ·⁺ (1 ·⁺ j) ]
  c≤2ε : c ≤ ε + ε
  c≤2ε = ≤-trans c≤ε (≤-trans (≤-reflexive (sym (+-identityʳ ε)))
                              (+-monoʳ-≤ ε (1/[1+]-nonNeg (1 ·⁺ (1 ·⁺ j)))))

------------------------------------------------------------------------
-- Estimates of the form c · (1/n) (ring laws for reals)

-- Every rational lies below some natural number.
≤ℕ→ℚ : ∀ p → p ≤ ℕ→ℚ (suc ℤ.∣ ↥ p ∣)
≤ℕ→ℚ p = ≤-trans (p≤∣p∣ p) (≤-trans (∣p∣≤∣↥p∣ p) (ℕ→ℚ-mono-≤ (ℕ.n≤1+n _)))

scale-arith : ∀ C j → ℕ→ℚ (suc C) * 1/[1+ C ·⁺ j ] ≡ 1/[1+ j ]
scale-arith C j = begin-equality
  K * 1/[1+ C ·⁺ j ]              ≡⟨ cong (K *_) (1/[1+]-·⁺ C j) ⟩
  K * (1/[1+ C ] * 1/[1+ j ])     ≡⟨ sym (*-assoc K 1/[1+ C ] 1/[1+ j ]) ⟩
  (K * 1/[1+ C ]) * 1/[1+ j ]     ≡⟨ cong (_* 1/[1+ j ]) (ℕ→ℚ[1+m]*1/[1+m] C) ⟩
  1ℚ * 1/[1+ j ]                  ≡⟨ *-identityˡ 1/[1+ j ] ⟩
  1/[1+ j ]                       ∎
  where
  K : ℚ
  K = ℕ→ℚ (suc C)

-- c/n ≤ 1/j once n ≥ (C+1)j, where c ≤ C+1.
scale-bound : ∀ {c} {C} {j} {n} → c ≤ ℕ→ℚ (suc C) → C ·⁺ j ℕ.≤ n → c * 1/[1+ n ] ≤ 1/[1+ j ]
scale-bound {c} {C} {j} {n} c≤ N≤n = begin
  c * 1/[1+ n ]                  ≤⟨ *-monoʳ-≤-nonNeg 1/[1+ n ] {{nonNegative (1/[1+]-nonNeg n)}} c≤ ⟩
  ℕ→ℚ (suc C) * 1/[1+ n ]        ≤⟨ *-monoˡ-≤-nonNeg (ℕ→ℚ (suc C)) {{nonNegative (0≤ℕ→ℚ (suc C))}}
                                      (1/[1+]-antimono N≤n) ⟩
  ℕ→ℚ (suc C) * 1/[1+ C ·⁺ j ]   ≡⟨ scale-arith C j ⟩
  1/[1+ j ]                      ∎

-- ∣ pq - rs ∣ ≤ K e + L f, given ∣p∣ ≤ K, ∣s∣ ≤ L, ∣q - s∣ ≤ e, ∣p - r∣ ≤ f.
∣pq-rs∣≤-bounded : ∀ {p q r s K L e f} → ∣ p ∣ ≤ K → ∣ s ∣ ≤ L →
                   ∣ q - s ∣ ≤ e → ∣ p - r ∣ ≤ f → ∣ p * q - r * s ∣ ≤ K * e + L * f
∣pq-rs∣≤-bounded {p} {q} {r} {s} ∣p∣≤K ∣s∣≤L ∣q-s∣≤e ∣p-r∣≤f = ≤-trans (∣pq-rs∣≤ p q r s)
  (+-mono-≤ (*-mono-≤-nonNeg (0≤∣p∣ p) (0≤∣p∣ (q - s)) ∣p∣≤K ∣q-s∣≤e)
            (*-mono-≤-nonNeg (0≤∣p∣ s) (0≤∣p∣ (p - r)) ∣s∣≤L ∣p-r∣≤f))

-- ∣ pq ∣ ≤ K L, given ∣p∣ ≤ K and ∣q∣ ≤ L.
∣pq∣≤ : ∀ {p q K L} → ∣ p ∣ ≤ K → ∣ q ∣ ≤ L → ∣ p * q ∣ ≤ K * L
∣pq∣≤ {p} {q} ∣p∣≤K ∣q∣≤L = subst (_≤ _) (sym (∣p*q∣≡∣p∣*∣q∣ p q))
  (*-mono-≤-nonNeg (0≤∣p∣ p) (0≤∣p∣ q) ∣p∣≤K ∣q∣≤L)

------------------------------------------------------------------------
-- Estimates for the order on reals (Bishop–Bridges 2.8–2.11)

-- Negating a difference.
neg-sub-≤ : - e ≤ q - p → p - q ≤ e
neg-sub-≤ {e} {q} {p} h = begin
  p - q       ≡⟨ solve 2 (λ p q → p :- q := :- (q :- p)) refl p q ⟩
  - (q - p)   ≤⟨ neg-antimono-≤ h ⟩
  - - e       ≡⟨ solve 1 (λ e → :- (:- e) := e) refl e ⟩
  e           ∎

neg-sub-< : q - p < - e → e < p - q
neg-sub-< {q} {p} {e} h = begin-strict
  e           ≡⟨ solve 1 (λ e → e := :- (:- e)) refl e ⟩
  - - e       <⟨ neg-antimono-< h ⟩
  - (q - p)   ≡⟨ solve 2 (λ p q → :- (q :- p) := p :- q) refl p q ⟩
  p - q       ∎

-- Both differences bounded below by -e: p and q are e-close.
∣p-q∣≤-from : - e ≤ q - p → - e ≤ p - q → ∣ p - q ∣ ≤ e
∣p-q∣≤-from {e} {q} {p} h₁ h₂ = ∣p∣≤e-intro (neg-sub-≤ {e} {q} {p} h₁)
  (≤-trans (≤-reflexive (solve 2 (λ p q → :- (p :- q) := q :- p) refl p q))
           (neg-sub-≤ {e} {p} {q} h₂))

-- Eventual positivity (Bishop–Bridges 2.11, for a regular sequence z):
-- if 2/N ≤ z_i - 1/i and z_m is within 1/i + 1/m of z_i, with m ≥ N,
-- then z_m ≥ 1/N.
pos-bound : ∀ {a b} i m N → N ℕ.≤ m →
            2/[1+ N ] ≤ a - 1/[1+ i ] →
            ∣ a - b ∣ ≤ 1/[1+ i ] + 1/[1+ m ] →
            1/[1+ N ] ≤ b
pos-bound {a} {b} i m N N≤m h ∣a-b∣≤ = begin
  1/[1+ N ]                      ≡⟨ solve 1 (λ u → u := (u :+ u) :- u) refl 1/[1+ N ] ⟩
  2/[1+ N ] - 1/[1+ N ]          ≤⟨ +-monoˡ-≤ (- 1/[1+ N ]) h ⟩
  a - 1/[1+ i ] - 1/[1+ N ]      ≤⟨ +-monoʳ-≤ (a - 1/[1+ i ]) (neg-antimono-≤ (1/[1+]-antimono N≤m)) ⟩
  a - 1/[1+ i ] - 1/[1+ m ]      ≡⟨ solve 3 (λ a u v → a :- u :- v := a :- (u :+ v)) refl a 1/[1+ i ] 1/[1+ m ] ⟩
  a - (1/[1+ i ] + 1/[1+ m ])    ≤⟨ p≤q+e⇒p-e≤q {a} {b} (∣p-q∣≤e⇒p≤q+e {a} {b} ∣a-b∣≤) ⟩
  b                              ∎

-- If a is more than 2/N + 1/i away from 0 and b is within 1/i + 1/m of a,
-- with m ≥ N, then b is at least 1/N away from 0: pos-bound for ∣a∣, ∣b∣.
away-bound : ∀ {a b} i m N → N ℕ.≤ m →
             2/[1+ N ] ≤ ∣ a ∣ - 1/[1+ i ] →
             ∣ a - b ∣ ≤ 1/[1+ i ] + 1/[1+ m ] →
             1/[1+ N ] ≤ ∣ b ∣
away-bound {a} {b} i m N N≤m h ∣a-b∣≤ =
  pos-bound {∣ a ∣} {∣ b ∣} i m N N≤m h (≤-trans (∣∣p∣-∣q∣∣≤∣p-q∣ a b) ∣a-b∣≤)

-- Two gaps of at least 1/n add up to more than 1/n.
sum-pos : ∀ {a b c} n → 1/[1+ n ] ≤ c - b → 1/[1+ n ] ≤ b - a → 1/[1+ n ] < c - a
sum-pos {a} {b} {c} n h₁ h₂ = begin-strict
  u                   ≡⟨ sym (+-identityʳ u) ⟩
  u + 0ℚ              <⟨ +-monoʳ-< u {0ℚ} {u} (1/[1+]-pos n) ⟩
  u + u               ≤⟨ +-mono-≤ h₁ h₂ ⟩
  (c - b) + (b - a)   ≡⟨ solve 3 (λ a b c → (c :- b) :+ (b :- a) := c :- a) refl a b c ⟩
  c - a               ∎
  where u = 1/[1+ n ]

-- Moving one end of a difference by at most e.
sub-closeˡ : ∀ {a b b′ e} → ∣ b - b′ ∣ ≤ e → b - a ≤ (b′ - a) + e
sub-closeˡ {a} {b} {b′} {e} h = begin
  b - a           ≤⟨ +-monoˡ-≤ (- a) (∣p-q∣≤e⇒p≤q+e {b} {b′} {e} h) ⟩
  (b′ + e) - a    ≡⟨ solve 3 (λ a b e → (b :+ e) :- a := (b :- a) :+ e) refl a b′ e ⟩
  (b′ - a) + e    ∎

sub-closeʳ : ∀ {a a′ b e} → ∣ a - a′ ∣ ≤ e → b - a ≤ (b - a′) + e
sub-closeʳ {a} {a′} {b} {e} h = begin
  b - a           ≤⟨ +-monoʳ-≤ b (neg-antimono-≤ (∣p-q∣≤e⇒p-e≤q {a′} {a} {e} (∣p-q∣≤e-sym {a} {a′} {e} h))) ⟩
  b - (a′ - e)    ≡⟨ solve 3 (λ a b e → b :- (a :- e) := (b :- a) :+ e) refl a′ b e ⟩
  (b - a′) + e    ∎

-- A gap of 1/N survives moving by 1/(4N), as a gap of 1/(4N).
close-pos : ∀ {d d′} N → let h = 1/[1+ 1 ·⁺ (1 ·⁺ N) ] in
            1/[1+ N ] ≤ d → d ≤ d′ + h → h < d′
close-pos {d} {d′} N 1/N≤d d≤ = begin-strict
  h                   ≡⟨ solve 1 (λ h → h := (h :+ h) :- h) refl h ⟩
  (h + h) - h         ≡⟨ cong (_- h) (1/[1+1·⁺]-half (1 ·⁺ N)) ⟩
  1/[1+ 1 ·⁺ N ] - h  <⟨ +-monoˡ-< (- h) (<-≤-trans (1/[1+1·⁺]<1/[1+] N) (≤-trans 1/N≤d d≤)) ⟩
  (d′ + h) - h        ≡⟨ solve 2 (λ d h → (d :+ h) :- h := d) refl d′ h ⟩
  d′                  ∎
  where
  h : ℚ
  h = 1/[1+ 1 ·⁺ (1 ·⁺ N) ]

-- Cotransitivity: if c - a ≥ 1/N and b - a < 1/(2N) then c - b > 1/(2N).
cotrans-arith : ∀ {a b c} N → 1/[1+ N ] ≤ c - a → b - a < 1/[1+ 1 ·⁺ N ] →
                1/[1+ 1 ·⁺ N ] < c - b
cotrans-arith {a} {b} {c} N h₁ h₂ = begin-strict
  h                   ≡⟨ solve 1 (λ h → h := (h :+ h) :- h) refl h ⟩
  (h + h) - h         ≡⟨ cong (_- h) (1/[1+1·⁺]-half N) ⟩
  1/[1+ N ] - h       <⟨ +-mono-≤-< h₁ (neg-antimono-< h₂) ⟩
  (c - a) - (b - a)   ≡⟨ solve 3 (λ a b c → (c :- a) :- (b :- a) := c :- b) refl a b c ⟩
  c - b               ∎
  where
  h : ℚ
  h = 1/[1+ 1 ·⁺ N ]

------------------------------------------------------------------------
-- Field facts

½<1 : 1/[1+ 1 ] < 1ℚ
½<1 = begin-strict
  h          ≡⟨ sym (+-identityʳ h) ⟩
  h + 0ℚ     <⟨ +-monoʳ-< h {0ℚ} {h} (1/[1+]-pos 1) ⟩
  h + h      ≡⟨ ½+½≡1 ⟩
  1ℚ         ∎
  where h = 1/[1+ 1 ]

-- p · (1/q) - 1 = (p - q) · (1/q), stated for any inverse iq of q.
recip-close : ∀ p {q} {iq} → q * iq ≡ 1ℚ → p * iq - 1ℚ ≡ (p - q) * iq
recip-close p {q} {iq} q·iq≡1 = begin-equality
  p * iq - 1ℚ          ≡⟨ cong (λ t → p * iq - t) (sym q·iq≡1) ⟩
  p * iq - q * iq      ≡⟨ solve 3 (λ p q iq → p :* iq :- q :* iq := (p :- q) :* iq) refl p q iq ⟩
  (p - q) * iq         ∎

------------------------------------------------------------------------
-- The embedding of ℚ, approximation, Archimedes, density
-- (Bishop–Bridges 2.15–2.18)

0<q-p⇒p<q : 0ℚ < q - p → p < q
0<q-p⇒p<q {q} {p} h = begin-strict
  p              ≡⟨ sym (+-identityʳ p) ⟩
  p + 0ℚ         <⟨ +-monoʳ-< p h ⟩
  p + (q - p)    ≡⟨ solve 2 (λ p q → p :+ (q :- p) := q) refl p q ⟩
  q              ∎

-- Every positive rational strictly exceeds some 1/(N+1).
∃1/[1+]< : ∀ {p} → 0ℚ < p → Σ ℕ (λ N → 1/[1+ N ] < p)
∃1/[1+]< {p} 0<p with ∃1/[1+]≤ 0<p
... | M , 1/M≤p = 1 ·⁺ M , <-≤-trans (1/[1+1·⁺]<1/[1+] M) 1/M≤p

-- p ≤ q gives the defining estimate of p ≤ q on constant sequences.
≤⇒neg-1/[1+]≤ : p ≤ q → ∀ n → - 1/[1+ n ] ≤ q - p
≤⇒neg-1/[1+]≤ {p} {q} p≤q n = begin
  - 1/[1+ n ]    ≤⟨ neg-antimono-≤ (1/[1+]-nonNeg n) ⟩
  - 0ℚ           ≡⟨ refl ⟩
  0ℚ             ≡⟨ sym (+-inverseʳ p) ⟩
  p - p          ≤⟨ +-monoˡ-≤ (- p) p≤q ⟩
  q - p          ∎

neg-1/[1+]≤⇒≤ : (∀ n → - 1/[1+ n ] ≤ q - p) → p ≤ q
neg-1/[1+]≤⇒≤ {q} {p} h = ≤-from-1/[1+] λ j →
  p-q≤e⇒p≤q+e {p} {q} {1/[1+ j ]} (neg-sub-≤ {1/[1+ j ]} {q} {p} (h j))

-- If ∣ a - b ∣ ≤ 1/k + 1/n with m ≤ k, then 1/n - ∣ a - b ∣ ≥ -1/m.
approx-arith : ∀ {a b} k n m → m ℕ.≤ k → ∣ a - b ∣ ≤ 1/[1+ k ] + 1/[1+ n ] →
               - 1/[1+ m ] ≤ 1/[1+ n ] - ∣ a - b ∣
approx-arith {a} {b} k n m m≤k h = begin
  - 1/[1+ m ]                          ≤⟨ neg-antimono-≤ (1/[1+]-antimono m≤k) ⟩
  - 1/[1+ k ]                          ≡⟨ solve 2 (λ u v → :- u := v :- (u :+ v)) refl 1/[1+ k ] 1/[1+ n ] ⟩
  1/[1+ n ] - (1/[1+ k ] + 1/[1+ n ])  ≤⟨ +-monoʳ-≤ 1/[1+ n ] (neg-antimono-≤ h) ⟩
  1/[1+ n ] - ∣ a - b ∣                ∎

-- If ∣ a ∣ ≤ K then 1 < (K + 2) - a.
arch-arith : ∀ {a} {K} → ∣ a ∣ ≤ ℕ→ℚ K → 1/[1+ 0 ] < ℕ→ℚ (2 ℕ.+ K) - a
arch-arith {a} {K} h = begin-strict
  1/[1+ 0 ]                    ≤⟨ 1/[1+]≤1 0 ⟩
  1ℚ                           ≡⟨ sym (+-identityʳ 1ℚ) ⟩
  1ℚ + 0ℚ                      <⟨ +-monoʳ-< 1ℚ (<-≤-trans (1/[1+]-pos 0) (1/[1+]≤1 0)) ⟩
  1ℚ + 1ℚ                      ≡⟨ solve 2 (λ t k → t := (t :+ k) :- k) refl (1ℚ + 1ℚ) (ℕ→ℚ K) ⟩
  (1ℚ + 1ℚ + ℕ→ℚ K) - ℕ→ℚ K    ≤⟨ +-monoʳ-≤ (1ℚ + 1ℚ + ℕ→ℚ K) (neg-antimono-≤ (≤-trans (p≤∣p∣ a) h)) ⟩
  (1ℚ + 1ℚ + ℕ→ℚ K) - a        ≡⟨ cong (λ t → (t + ℕ→ℚ K) - a) (sym ℕ→ℚ2≡1+1) ⟩
  (ℕ→ℚ 2 + ℕ→ℚ K) - a          ≡⟨ cong (_- a) (ℕ→ℚ-homo-+ 2 K) ⟩
  ℕ→ℚ (2 ℕ.+ K) - a            ∎

-- Density (Bishop–Bridges 2.18), with q = a + h/2 where h ≤ b - a:
-- writing hᵢ = 1/[1+ …] for h/2, h/4, h/8, both q - a′ and b′ - q
-- are at least h/4 when a′, b′ are within h/8 + h/8 of a, b.
module _ (N : ℕ) where
  private
    h h₂ h₄ h₈ : ℚ
    h  = 1/[1+ N ]
    h₂ = 1/[1+ 1 ·⁺ N ]
    h₄ = 1/[1+ 1 ·⁺ (1 ·⁺ N) ]
    h₈ = 1/[1+ 1 ·⁺ (1 ·⁺ (1 ·⁺ N)) ]

    h₄≡h₂-2h₈ : h₄ ≡ h₂ - (h₈ + h₈)
    h₄≡h₂-2h₈ = begin-equality
      h₄                  ≡⟨ solve 1 (λ t → t := (t :+ t) :- t) refl h₄ ⟩
      (h₄ + h₄) - h₄      ≡⟨ cong₂ _-_ (1/[1+1·⁺]-half (1 ·⁺ N)) (sym (1/[1+1·⁺]-half (1 ·⁺ (1 ·⁺ N)))) ⟩
      h₂ - (h₈ + h₈)      ∎

    h₂≡h-h₂ : h₂ ≡ h - h₂
    h₂≡h-h₂ = begin-equality
      h₂                  ≡⟨ solve 1 (λ t → t := (t :+ t) :- t) refl h₂ ⟩
      (h₂ + h₂) - h₂      ≡⟨ cong (_- h₂) (1/[1+1·⁺]-half N) ⟩
      h - h₂              ∎

  dense-left : ∀ {a a′ u v} → u ≤ h₈ → v ≤ h₈ → ∣ a - a′ ∣ ≤ u + v → h₄ ≤ (a + h₂) - a′
  dense-left {a} {a′} {u} {v} u≤ v≤ close = begin
    h₄                          ≡⟨ h₄≡h₂-2h₈ ⟩
    h₂ - (h₈ + h₈)              ≤⟨ +-monoʳ-≤ h₂ (neg-antimono-≤ (+-mono-≤ u≤ v≤)) ⟩
    h₂ - (u + v)                ≡⟨ solve 3 (λ a t e → t :- e := (a :+ t) :- (a :+ e)) refl a h₂ (u + v) ⟩
    (a + h₂) - (a + (u + v))    ≤⟨ +-monoʳ-≤ (a + h₂) (neg-antimono-≤
                                     (∣p-q∣≤e⇒p≤q+e {a′} {a} {u + v} (∣p-q∣≤e-sym {a} {a′} {u + v} close))) ⟩
    (a + h₂) - a′               ∎

  dense-right : ∀ {a b b′ u v} → u ≤ h₈ → v ≤ h₈ → ∣ b - b′ ∣ ≤ u + v → h ≤ b - a →
                h₄ ≤ b′ - (a + h₂)
  dense-right {a} {b} {b′} {u} {v} u≤ v≤ close gap = begin
    h₄                          ≡⟨ h₄≡h₂-2h₈ ⟩
    h₂ - (h₈ + h₈)              ≡⟨ cong (_- (h₈ + h₈)) h₂≡h-h₂ ⟩
    (h - h₂) - (h₈ + h₈)        ≤⟨ +-monoʳ-≤ (h - h₂) (neg-antimono-≤ (+-mono-≤ u≤ v≤)) ⟩
    (h - h₂) - (u + v)          ≤⟨ +-monoˡ-≤ (- (u + v)) (+-monoˡ-≤ (- h₂) gap) ⟩
    ((b - a) - h₂) - (u + v)    ≡⟨ solve 4 (λ a b t e → ((b :- a) :- t) :- e := (b :- e) :- (a :+ t))
                                     refl a b h₂ (u + v) ⟩
    (b - (u + v)) - (a + h₂)    ≤⟨ +-monoˡ-≤ (- (a + h₂)) (∣p-q∣≤e⇒p-e≤q {b} {b′} {u + v} close) ⟩
    b′ - (a + h₂)               ∎

------------------------------------------------------------------------
-- Distance bounds and limits (Bishop–Bridges 2.5–2.7)

-- The form p ≤ q + e takes in the definition of _≤_ on reals.
≤+⇒neg≤- : p ≤ q + e → - e ≤ q - p
≤+⇒neg≤- {p} {q} {e} h = begin
  - e               ≡⟨ solve 2 (λ p e → :- e := (p :- e) :- p) refl p e ⟩
  (p - e) - p       ≤⟨ +-monoˡ-≤ (- p) (p≤q+e⇒p-e≤q {p} {q} {e} h) ⟩
  q - p             ∎

≤-+1/[1+] : ∀ i → p ≤ p + 1/[1+ i ]
≤-+1/[1+] {p} i = ≤-trans (≤-reflexive (sym (+-identityʳ p))) (+-monoʳ-≤ p (1/[1+]-nonNeg i))

-- Four quarters: with ε = 1/(4j), (ε + ε) + (ε + ε) = 1/j.
1/[1+]-quarter : ∀ j → let ε = 1/[1+ 1 ·⁺ (1 ·⁺ j) ] in (ε + ε) + (ε + ε) ≡ 1/[1+ j ]
1/[1+]-quarter j = trans (cong₂ _+_ (1/[1+1·⁺]-half (1 ·⁺ j)) (1/[1+1·⁺]-half (1 ·⁺ j)))
                         (1/[1+1·⁺]-half j)

-- 1/min(m, n) ≤ 1/m + 1/n
1/[1+]-⊓ : ∀ m n → 1/[1+ m ℕ.⊓ n ] ≤ 1/[1+ m ] + 1/[1+ n ]
1/[1+]-⊓ m n = [ (λ eq → subst (λ t → 1/[1+ t ] ≤ 1/[1+ m ] + 1/[1+ n ]) (sym eq)
                           (≤-+1/[1+] {1/[1+ m ]} n))
               , (λ eq → subst (λ t → 1/[1+ t ] ≤ 1/[1+ m ] + 1/[1+ n ]) (sym eq)
                           (≤-trans (≤-+1/[1+] {1/[1+ n ]} m) (≤-reflexive (+-comm 1/[1+ n ] 1/[1+ m ]))))
               ]′ (ℕ.⊓-sel m n)

-- Through an intermediate index: ∣ a - f ∣ ≤ ∣ a - b ∣ + ∣ b - d ∣ + ∣ d - f ∣,
-- where the three error terms u, v, w are each at most 1/(4m).
dist-arith : ∀ {a b d f c I J u v w} m → let ε = 1/[1+ 1 ·⁺ (1 ·⁺ m) ] in
  u ≤ ε → v ≤ ε → w ≤ ε →
  ∣ a - b ∣ ≤ I + u → - v ≤ c - ∣ b - d ∣ → ∣ d - f ∣ ≤ w + J →
  ∣ a - f ∣ ≤ ((c + I) + J) + 1/[1+ m ]
dist-arith {a} {b} {d} {f} {c} {I} {J} {u} {v} {w} m u≤ v≤ w≤ ab bd df = begin
  ∣ a - f ∣
    ≤⟨ ∣p-r∣≤∣p-q∣+∣q-r∣ a b f ⟩
  ∣ a - b ∣ + ∣ b - f ∣
    ≤⟨ +-monoʳ-≤ ∣ a - b ∣ (∣p-r∣≤∣p-q∣+∣q-r∣ b d f) ⟩
  ∣ a - b ∣ + (∣ b - d ∣ + ∣ d - f ∣)
    ≤⟨ +-mono-≤ ab (+-mono-≤ bd′ df) ⟩
  (I + u) + ((c + v) + (w + J))
    ≡⟨ solve 6 (λ c I J u v w → (I :+ u) :+ ((c :+ v) :+ (w :+ J))
                              := ((c :+ I) :+ J) :+ ((u :+ v) :+ w)) refl c I J u v w ⟩
  ((c + I) + J) + ((u + v) + w)
    ≤⟨ +-monoʳ-≤ ((c + I) + J)
         (+-mono-≤ (+-mono-≤ u≤ v≤) (≤-trans w≤ (≤-+1/[1+] {ε} (1 ·⁺ (1 ·⁺ m))))) ⟩
  ((c + I) + J) + ((ε + ε) + (ε + ε))
    ≡⟨ cong (λ t → ((c + I) + J) + t) (1/[1+]-quarter m) ⟩
  ((c + I) + J) + 1/[1+ m ] ∎
  where
  ε : ℚ
  ε = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]
  bd′ : ∣ b - d ∣ ≤ c + v
  bd′ = p-q≤e⇒p≤q+e {∣ b - d ∣} {c} {v} (neg-sub-≤ {v} {c} {∣ b - d ∣} bd)

-- With K = 1/(4m): (c + K) + K ≤ c + 1/m.
sym-arith : ∀ c m → let K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ] in (c + K) + K ≤ c + 1/[1+ m ]
sym-arith c m = begin
  (c + K) + K          ≡⟨ +-assoc c K K ⟩
  c + (K + K)          ≡⟨ cong (λ t → c + t) (1/[1+1·⁺]-half (1 ·⁺ m)) ⟩
  c + 1/[1+ 1 ·⁺ m ]   ≤⟨ +-monoʳ-≤ c (<⇒≤ (1/[1+1·⁺]<1/[1+] m)) ⟩
  c + 1/[1+ m ]        ∎
  where
  K : ℚ
  K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]

-- The triangle inequality through an arbitrary index l, with K = 1/(4m)
-- and L = 1/(2l).
trans-arith : ∀ {p r s c d} m l → let K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]; L = 1/[1+ 1 ·⁺ l ] in
  ∣ p - r ∣ ≤ (c + K) + L → ∣ r - s ∣ ≤ (d + L) + K →
  ∣ p - s ∣ ≤ ((c + d) + 1/[1+ m ]) + 1/[1+ l ]
trans-arith {p} {r} {s} {c} {d} m l pr rs = begin
  ∣ p - s ∣
    ≤⟨ ∣p-r∣≤∣p-q∣+∣q-r∣ p r s ⟩
  ∣ p - r ∣ + ∣ r - s ∣
    ≤⟨ +-mono-≤ pr rs ⟩
  ((c + K) + L) + ((d + L) + K)
    ≡⟨ solve 4 (λ c d K L → ((c :+ K) :+ L) :+ ((d :+ L) :+ K)
                          := ((c :+ d) :+ (K :+ K)) :+ (L :+ L)) refl c d K L ⟩
  ((c + d) + (K + K)) + (L + L)
    ≡⟨ cong₂ (λ t t′ → ((c + d) + t) + t′) (1/[1+1·⁺]-half (1 ·⁺ m)) (1/[1+1·⁺]-half l) ⟩
  ((c + d) + 1/[1+ 1 ·⁺ m ]) + 1/[1+ l ]
    ≤⟨ +-monoˡ-≤ 1/[1+ l ] (+-monoʳ-≤ (c + d) (<⇒≤ (1/[1+1·⁺]<1/[1+] m))) ⟩
  ((c + d) + 1/[1+ m ]) + 1/[1+ l ] ∎
  where
  K L : ℚ
  K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]
  L = 1/[1+ 1 ·⁺ l ]

dist-zero-arith : ∀ e n → (e + 1/[1+ n ]) + 1/[1+ n ] ≡ 2/[1+ n ] + e
dist-zero-arith e n = solve 2 (λ e h → (e :+ h) :+ h := (h :+ h) :+ e) refl e 1/[1+ n ]

-- With a = 1/(2m) and b = 1/(2n): ((a + b) + a) + b = 1/m + 1/n.
limit-arith : ∀ m n → let a = 1/[1+ 1 ·⁺ m ]; b = 1/[1+ 1 ·⁺ n ] in
  ((a + b) + a) + b ≡ 1/[1+ m ] + 1/[1+ n ]
limit-arith m n = trans (solve 2 (λ a b → ((a :+ b) :+ a) :+ b := (a :+ a) :+ (b :+ b)) refl a b)
                        (cong₂ _+_ (1/[1+1·⁺]-half m) (1/[1+1·⁺]-half n))
  where
  a b : ℚ
  a = 1/[1+ 1 ·⁺ m ]
  b = 1/[1+ 1 ·⁺ n ]

-- With K = 1/(4m) and A = 1/(8m): ((e + A) + K) + A ≤ e + 1/m.
bound-arith : ∀ e m → let K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]; A = 1/[1+ 1 ·⁺ (1 ·⁺ (1 ·⁺ m)) ] in
  ((e + A) + K) + A ≤ e + 1/[1+ m ]
bound-arith e m = begin
  ((e + A) + K) + A   ≡⟨ solve 3 (λ e A K → ((e :+ A) :+ K) :+ A := (e :+ K) :+ (A :+ A)) refl e A K ⟩
  (e + K) + (A + A)   ≡⟨ cong (λ t → (e + K) + t) (1/[1+1·⁺]-half (1 ·⁺ (1 ·⁺ m))) ⟩
  (e + K) + K         ≤⟨ sym-arith e m ⟩
  e + 1/[1+ m ]       ∎
  where
  K A : ℚ
  K = 1/[1+ 1 ·⁺ (1 ·⁺ m) ]
  A = 1/[1+ 1 ·⁺ (1 ·⁺ (1 ·⁺ m)) ]

-- For m, n ≥ 2k: 1/m + 1/n ≤ 1/k.
cauchy-arith : ∀ {k} {m} {n} → 1 ·⁺ k ℕ.≤ m → 1 ·⁺ k ℕ.≤ n → 1/[1+ m ] + 1/[1+ n ] ≤ 1/[1+ k ]
cauchy-arith {k} {m} {n} km kn = ≤-trans (+-mono-≤ (1/[1+]-antimono km) (1/[1+]-antimono kn))
                                   (≤-reflexive (1/[1+1·⁺]-half k))

-- With ε = 1/(8m): ((c + ε) + ε) + ((d + ε) + ε) ≤ (c + d) + 1/m.
plus-arith : ∀ c d m → let ε = 1/[1+ 1 ·⁺ (1 ·⁺ (1 ·⁺ m)) ] in
  ((c + ε) + ε) + ((d + ε) + ε) ≤ (c + d) + 1/[1+ m ]
plus-arith c d m = begin
  ((c + ε) + ε) + ((d + ε) + ε)  ≡⟨ solve 3 (λ c d e → ((c :+ e) :+ e) :+ ((d :+ e) :+ e)
                                       := (c :+ d) :+ ((e :+ e) :+ (e :+ e))) refl c d ε ⟩
  (c + d) + ((ε + ε) + (ε + ε))  ≡⟨ cong (λ t → (c + d) + t) (1/[1+]-quarter (1 ·⁺ m)) ⟩
  (c + d) + 1/[1+ 1 ·⁺ m ]       ≤⟨ +-monoʳ-≤ (c + d) (<⇒≤ (1/[1+1·⁺]<1/[1+] m)) ⟩
  (c + d) + 1/[1+ m ]            ∎
  where
  ε : ℚ
  ε = 1/[1+ 1 ·⁺ (1 ·⁺ (1 ·⁺ m)) ]

-- The defining estimate of 0 ≤ x at index 2m, spread to index n
-- through regularity: with h + h = e,
--   - h ≤ a - 0, ∣ b - a ∣ ≤ u + h′, h′ ≤ h  give  - u ≤ b + e.
nonNeg-arith : ∀ {a b u h h′ e} → - h ≤ a - 0ℚ → ∣ b - a ∣ ≤ u + h′ → h′ ≤ h →
               h + h ≡ e → - u ≤ b + e
nonNeg-arith {a} {b} {u} {h} {h′} {e} -h≤a ∣b-a∣≤ h′≤h hh≡e = begin
  - u                          ≡⟨ solve 2 (λ u h → :- u := ((:- h) :- (u :+ h)) :+ (h :+ h)) refl u h ⟩
  ((- h) - (u + h)) + (h + h)  ≤⟨ +-monoˡ-≤ (h + h) (+-monoˡ-≤ (- (u + h)) -h≤a) ⟩
  ((a - 0ℚ) - (u + h)) + (h + h) ≤⟨ +-monoˡ-≤ (h + h) (p≤q+e⇒p-e≤q {a - 0ℚ} {b} {u + h} a≤) ⟩
  b + (h + h)                  ≡⟨ cong (λ t → b + t) hh≡e ⟩
  b + e                        ∎
  where
  a≤ : a - 0ℚ ≤ b + (u + h)
  a≤ = ≤-trans (≤-reflexive (+-identityʳ a))
         (≤-trans (∣p-q∣≤e⇒p≤q+e {a} {b} (∣p-q∣≤e-sym {b} {a} ∣b-a∣≤))
                  (+-monoʳ-≤ b (+-monoʳ-≤ u h′≤h)))
