{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cauchy completeness of an ordered Heyting field, with no ℚ: Bishop's
-- regular sequences, with the moduli 1/(n+1) taken as the inverses
-- 1/[1+ n ] of the positive elements fromℕ (suc n) of the field
-- (Bishop–Bridges, Constructive Analysis, Ch. 2; HoTT book, §11.3).
--
--   Within ε a b      a - b ≤ ε and b - a ≤ ε  (∣ a - b ∣ ≤ ε)
--   IsRegular x       ∣ xₘ - xₙ ∣ ≤ 1/(m+1) + 1/(n+1)
--   IsLimit x l       ∣ xₙ - l ∣ ≤ 1/(n+1)
--   IsCauchyComplete  every regular sequence has a limit
--
-- These are the external forms of the same-named predicates of
-- Categories.Object.Reals.Specification (indices shifted as in
-- Data.Real.Bishop.Base).  As in Data.Real.Abstract.Archimedean the
-- field is a module parameter, so that IsRegular, IsLimit and
-- IsCauchyComplete take it as their first argument.
--
-- In an Archimedean field limits are unique up to ≈ (limit-unique),
-- the fact that lets internal limits, which exist only locally, descend.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Abstract.Complete
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary.Negation using (¬_)
import Relation.Binary.Reasoning.Setoid as Reasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F
  using (fromℕ; fromℕ-suc; 0<fromℕ-suc; IsArchimedean)

infix 9 1/[1+_]

------------------------------------------------------------------------
-- The moduli 1/(n+1)

1/[1+_] : ℕ → A
1/[1+ n ] = fromℕ (suc n) ⁻¹[ 0<⇒#0 (0<fromℕ-suc n) ]

1/[1+]-inverse : ∀ n → (fromℕ (suc n) * 1/[1+ n ]) ≈ 1#
1/[1+]-inverse n = ⁻¹-inverse (0<⇒#0 (0<fromℕ-suc n))

0<1/[1+] : ∀ n → 0# < 1/[1+ n ]
0<1/[1+] n = 0<⇒0<⁻¹ (0<fromℕ-suc n) (0<⇒#0 (0<fromℕ-suc n))

------------------------------------------------------------------------
-- Regular sequences and their limits

-- ∣ a - b ∣ ≤ ε, as two inequalities (Categories.Object.OrderedField.Properties.Within).
record Within (ε a b : A) : Set ℓ₃ where
  constructor mkWithin
  field
    upper : (a - b) ≤ ε
    lower : (b - a) ≤ ε

-- Within respects ≈ in all three arguments.
Within-resp-≈ : ∀ {ε ε′ a a′ b b′} → ε ≈ ε′ → a ≈ a′ → b ≈ b′ →
                Within ε a b → Within ε′ a′ b′
Within-resp-≈ ε≈ε′ a≈a′ b≈b′ w = record
  { upper = ≤-respʳ-≈ ε≈ε′ (≤-respˡ-≈ (+-cong a≈a′ (-‿cong b≈b′)) (Within.upper w))
  ; lower = ≤-respʳ-≈ ε≈ε′ (≤-respˡ-≈ (+-cong b≈b′ (-‿cong a≈a′)) (Within.lower w))
  }

IsRegular : (ℕ → A) → Set ℓ₃
IsRegular x = ∀ m n → Within (1/[1+ m ] + 1/[1+ n ]) (x m) (x n)

IsLimit : (ℕ → A) → A → Set ℓ₃
IsLimit x l = ∀ n → Within 1/[1+ n ] (x n) l

record IsCauchyComplete : Set (a ⊔ ℓ₃) where
  field
    limit : ∀ x → IsRegular x → Σ[ l ∈ A ] IsLimit x l

------------------------------------------------------------------------
-- Uniqueness of limits in an Archimedean field

-- In an Archimedean field, 0 < d gives n with 1/(n+1) + 1/(n+1) < d.
small-modulus : IsArchimedean → ∀ {d} → 0# < d → Σ[ n ∈ ℕ ] (1/[1+ n ] + 1/[1+ n ]) < d
small-modulus arch {d} 0<d =
  N , <-respˡ-≈ c-ed (<-respʳ-≈ M-cd step)
  where
  open Reasoning setoid
  open IsArchimedean arch

  d#0 : d # 0#
  d#0 = 0<⇒#0 0<d

  e : A
  e = d ⁻¹[ d#0 ]

  0<e : 0# < e
  0<e = 0<⇒0<⁻¹ 0<d d#0

  N : ℕ
  N = proj₁ (archimedean (e + e))

  lt : (e + e) < fromℕ N
  lt = proj₂ (archimedean (e + e))

  c M : A
  c = 1/[1+ N ]
  M = fromℕ (suc N)

  0<c : 0# < c
  0<c = 0<1/[1+] N

  -- e + e < 1 + N
  lt′ : (e + e) < M
  lt′ = <-trans lt (<-respˡ-≈ (+-identityˡ (fromℕ N)) (+-mono-< (fromℕ N) 0<1))

  step : ((e + e) * (c * d)) < (M * (c * d))
  step = *-mono-<-pos (*-pos 0<c 0<d) lt′

  e-cd : (e * (c * d)) ≈ c
  e-cd = begin
    e * (c * d)   ≈⟨ *-cong refl (*-comm c d) ⟩
    e * (d * c)   ≈⟨ sym (*-assoc e d c) ⟩
    (e * d) * c   ≈⟨ *-cong (⁻¹-inverseˡ d#0) refl ⟩
    1# * c        ≈⟨ *-identityˡ c ⟩
    c             ∎

  c-ed : ((e + e) * (c * d)) ≈ (c + c)
  c-ed = begin
    (e + e) * (c * d)                 ≈⟨ proj₂ distrib (c * d) e e ⟩
    (e * (c * d)) + (e * (c * d))     ≈⟨ +-cong e-cd e-cd ⟩
    c + c                             ∎

  M-cd : (M * (c * d)) ≈ d
  M-cd = begin
    M * (c * d)   ≈⟨ sym (*-assoc M c d) ⟩
    (M * c) * d   ≈⟨ *-cong (1/[1+]-inverse N) refl ⟩
    1# * d        ≈⟨ *-identityˡ d ⟩
    d             ∎

-- l′ - l ≤ 1/(n+1) + 1/(n+1), for two limits of the same sequence.
limit-dist : ∀ {x l l′} → IsLimit x l → IsLimit x l′ → ∀ n →
             (l′ - l) ≤ (1/[1+ n ] + 1/[1+ n ])
limit-dist {x} {l} {l′} lim lim′ n = ≤-respˡ-≈ (sym e) (+-mono-≤-≤ (Within.lower (lim′ n)) (Within.upper (lim n)))
  where
  open Reasoning setoid
  e : (l′ - l) ≈ ((l′ - x n) + (x n - l))
  e = begin
    l′ - l                                 ≈⟨ +-cong refl (sym (+-identityˡ (- l))) ⟩
    l′ + (0# + (- l))                      ≈⟨ +-cong refl (+-cong (sym (-‿inverseˡ (x n))) refl) ⟩
    l′ + (((- x n) + x n) + (- l))         ≈⟨ +-cong refl (+-assoc (- x n) (x n) (- l)) ⟩
    l′ + ((- x n) + (x n - l))             ≈⟨ sym (+-assoc l′ (- x n) (x n - l)) ⟩
    (l′ - x n) + (x n - l)                 ∎

limit-unique : IsArchimedean → ∀ {x l l′} → IsLimit x l → IsLimit x l′ → l ≈ l′
limit-unique arch {x} {l} {l′} lim lim′ = ≤-antisym l′≮l l≮l′
  where
  l′≮l : ¬ (l′ < l)
  l′≮l l′<l = limit-dist lim′ lim (proj₁ m) (proj₂ m)
    where m = small-modulus arch (Equivalence.to x<y⇔0<y-x l′<l)
  l≮l′ : ¬ (l < l′)
  l≮l′ l<l′ = limit-dist lim lim′ (proj₁ m) (proj₂ m)
    where m = small-modulus arch (Equivalence.to x<y⇔0<y-x l<l′)
