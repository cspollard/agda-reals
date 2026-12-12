{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A complete ring solver for any commutative ring, with integer
-- coefficients.
--
-- stdlib's solvers over a ring's own elements as coefficients need a
-- zero test on those elements (without it, x − x is not normalised to
-- 0). Using ℤ as the coefficient ring, mapped in by n ↦ n × 1, the zero
-- test is ℤ's decidable equality, so `solve` proves every commutative
-- ring identity.
--
-- Usage: open Data.Real.Abstract.Solver.Ring R; then
--   solve 3 (λ x y z → (x :+ y) :* z := x :* z :+ y :* z) refl
-- Constants are `con (+ n)`; con (+ 1) is 1# and con (+ 2) is 1# + 1#.
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeRing)

module Data.Real.Abstract.Solver.Ring {c ℓ} (CR : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_; _◃_; sign; ∣_∣)
import Data.Integer.Properties as ℤP
open import Data.Sign.Base as Sign using (Sign)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (fromCommutativeRing; _-Raw-AlmostCommutative⟶_)

open CommutativeRing CR
open import Algebra.Definitions.RawMonoid +-rawMonoid using (_×_)
open import Algebra.Properties.Monoid.Mult +-monoid using (×-homo-+)
open import Algebra.Properties.Semiring.Mult semiring using (×1-homo-*)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿distribʳ-*)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-involutive; ε⁻¹≈ε; ⁻¹-∙-comm)
open import Relation.Binary.Reasoning.Setoid setoid

private
  n1 : ℕ → Carrier
  n1 n = n × 1#

  ⟦_⟧ : ℤ → Carrier
  ⟦ + n ⟧      = n1 n
  ⟦ -[1+ n ] ⟧ = - n1 (suc n)

  ⟦⟧-≡ : ∀ {i j} → i ≡.≡ j → ⟦ i ⟧ ≈ ⟦ j ⟧
  ⟦⟧-≡ ≡.refl = refl

  ⊖-homo : ∀ m n → ⟦ m ⊖ n ⟧ ≈ n1 m - n1 n
  ⊖-homo zero    zero    = sym (-‿inverseʳ 0#)
  ⊖-homo (suc m) zero    = sym (trans (+-congˡ ε⁻¹≈ε) (+-identityʳ _))
  ⊖-homo zero    (suc n) = sym (+-identityˡ _)
  ⊖-homo (suc m) (suc n) = begin
    ⟦ suc m ⊖ suc n ⟧          ≈⟨ ⟦⟧-≡ (ℤP.[1+m]⊖[1+n]≡m⊖n m n) ⟩
    ⟦ m ⊖ n ⟧                  ≈⟨ ⊖-homo m n ⟩
    n1 m - n1 n                ≈⟨ shift ⟩
    (1# + n1 m) - (1# + n1 n)  ∎
    where
    -- a − b ≈ (1 + a) − (1 + b)
    shift : n1 m - n1 n ≈ (1# + n1 m) - (1# + n1 n)
    shift = begin
      n1 m - n1 n                               ≈⟨ +-identityˡ _ ⟨
      0# + (n1 m - n1 n)                        ≈⟨ +-congʳ (-‿inverseʳ 1#) ⟨
      (1# + - 1#) + (n1 m - n1 n)               ≈⟨ +-assoc 1# (- 1#) _ ⟩
      1# + (- 1# + (n1 m - n1 n))               ≈⟨ +-congˡ (+-assoc (- 1#) (n1 m) (- n1 n)) ⟨
      1# + ((- 1# + n1 m) - n1 n)               ≈⟨ +-congˡ (+-congʳ (+-comm (- 1#) (n1 m))) ⟩
      1# + ((n1 m + - 1#) - n1 n)               ≈⟨ +-congˡ (+-assoc (n1 m) (- 1#) (- n1 n)) ⟩
      1# + (n1 m + (- 1# - n1 n))               ≈⟨ +-assoc 1# (n1 m) _ ⟨
      (1# + n1 m) + (- 1# - n1 n)               ≈⟨ +-congˡ (⁻¹-∙-comm 1# (n1 n)) ⟩
      (1# + n1 m) - (1# + n1 n)                 ∎

  +-homo : ∀ i j → ⟦ i ℤ.+ j ⟧ ≈ ⟦ i ⟧ + ⟦ j ⟧
  +-homo (+ m)      (+ n)      = ×-homo-+ 1# m n
  +-homo (+ m)      -[1+ n ]   = ⊖-homo m (suc n)
  +-homo -[1+ m ]   (+ n)      = trans (⊖-homo n (suc m)) (+-comm _ _)
  +-homo -[1+ m ]   -[1+ n ]   = begin
    - n1 (suc (suc (m ℕ.+ n)))      ≈⟨ -‿cong (⟦⟧-≡ (≡.cong (λ k → + suc k) (≡.sym (ℕP.+-suc m n)))) ⟩
    - n1 (suc m ℕ.+ suc n)          ≈⟨ -‿cong (×-homo-+ 1# (suc m) (suc n)) ⟩
    - (n1 (suc m) + n1 (suc n))     ≈⟨ ⁻¹-∙-comm _ _ ⟨
    - n1 (suc m) + - n1 (suc n)     ∎

  -‿homo : ∀ i → ⟦ ℤ.- i ⟧ ≈ - ⟦ i ⟧
  -‿homo (+ zero)    = sym ε⁻¹≈ε
  -‿homo (+ suc n)   = refl
  -‿homo -[1+ n ]    = sym (⁻¹-involutive _)

  σ : Sign → Carrier → Carrier
  σ Sign.+ x = x
  σ Sign.- x = - x

  ◃-homo : ∀ s n → ⟦ s ◃ n ⟧ ≈ σ s (n1 n)
  ◃-homo Sign.+ zero    = refl
  ◃-homo Sign.+ (suc n) = refl
  ◃-homo Sign.- zero    = sym ε⁻¹≈ε
  ◃-homo Sign.- (suc n) = refl

  sign-homo : ∀ i → ⟦ i ⟧ ≈ σ (sign i) (n1 ∣ i ∣)
  sign-homo i = trans (⟦⟧-≡ (≡.sym (ℤP.◃-inverse i))) (◃-homo (sign i) ∣ i ∣)

  σ-* : ∀ s t (x y : Carrier) → σ (s Sign.* t) (x * y) ≈ σ s x * σ t y
  σ-* Sign.+ Sign.+ x y = refl
  σ-* Sign.+ Sign.- x y = -‿distribʳ-* x y
  σ-* Sign.- Sign.+ x y = -‿distribˡ-* x y
  σ-* Sign.- Sign.- x y = begin
    x * y          ≈⟨ ⁻¹-involutive _ ⟨
    - - (x * y)    ≈⟨ -‿cong (-‿distribˡ-* x y) ⟩
    - (- x * y)    ≈⟨ -‿distribʳ-* (- x) y ⟩
    - x * - y      ∎

  *-homo : ∀ i j → ⟦ i ℤ.* j ⟧ ≈ ⟦ i ⟧ * ⟦ j ⟧
  *-homo i j = begin
    ⟦ (sign i Sign.* sign j) ◃ (∣ i ∣ ℕ.* ∣ j ∣) ⟧          ≈⟨ ◃-homo (sign i Sign.* sign j) (∣ i ∣ ℕ.* ∣ j ∣) ⟩
    σ (sign i Sign.* sign j) (n1 (∣ i ∣ ℕ.* ∣ j ∣))          ≈⟨ σ-cong (sign i Sign.* sign j) (×1-homo-* ∣ i ∣ ∣ j ∣) ⟩
    σ (sign i Sign.* sign j) (n1 ∣ i ∣ * n1 ∣ j ∣)          ≈⟨ σ-* (sign i) (sign j) _ _ ⟩
    σ (sign i) (n1 ∣ i ∣) * σ (sign j) (n1 ∣ j ∣)           ≈⟨ *-cong (sign-homo i) (sign-homo j) ⟨
    ⟦ i ⟧ * ⟦ j ⟧                                           ∎
    where
    σ-cong : ∀ s {x y} → x ≈ y → σ s x ≈ σ s y
    σ-cong Sign.+ p = p
    σ-cong Sign.- p = -‿cong p

  -- The interpretation used by the solver: 1 is 1# and 2 is 1# + 1#
  -- on the nose, so constants in solved identities read naturally.
  c1 : ℕ → Carrier
  c1 zero          = 0#
  c1 (suc zero)    = 1#
  c1 (suc (suc n)) = c1 (suc n) + 1#

  c1-× : ∀ n → c1 n ≈ n1 n
  c1-× zero          = refl
  c1-× (suc zero)    = sym (+-identityʳ 1#)
  c1-× (suc (suc n)) = trans (+-congʳ (c1-× (suc n))) (+-comm _ 1#)

  ⟦_⟧′ : ℤ → Carrier
  ⟦ + n ⟧′      = c1 n
  ⟦ -[1+ n ] ⟧′ = - c1 (suc n)

  conv : ∀ i → ⟦ i ⟧′ ≈ ⟦ i ⟧
  conv (+ n)      = c1-× n
  conv -[1+ n ]   = -‿cong (c1-× (suc n))

  morphism : ℤ.+-*-rawRing -Raw-AlmostCommutative⟶ fromCommutativeRing CR
  morphism = record
    { ⟦_⟧    = ⟦_⟧′
    ; +-homo = λ i j → trans (conv (i ℤ.+ j)) (trans (+-homo i j) (sym (+-cong (conv i) (conv j))))
    ; *-homo = λ i j → trans (conv (i ℤ.* j)) (trans (*-homo i j) (sym (*-cong (conv i) (conv j))))
    ; -‿homo = λ i → trans (conv (ℤ.- i)) (trans (-‿homo i) (sym (-‿cong (conv i))))
    ; 0-homo = refl
    ; 1-homo = refl
    }

  dec : ∀ i j → Maybe (⟦ i ⟧′ ≈ ⟦ j ⟧′)
  dec i j with i ℤP.≟ j
  ... | yes ≡.refl = just refl
  ... | no _       = nothing

open import Algebra.Solver.Ring ℤ.+-*-rawRing (fromCommutativeRing CR) morphism dec public
