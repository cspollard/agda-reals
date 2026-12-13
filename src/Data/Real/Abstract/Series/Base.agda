{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Finite sums (partial sums of series) over an ordered Heyting field with
-- a pseudo-ordered lattice (PLAN.md M17a):
--
--   Σ[< n ] f      f 0 + … + f (n - 1), by  Σ[< suc n ] f = Σ[< n ] f + f n
--
-- and their algebra: congruence, sums, scalar multiples, order, splitting
-- at an index, telescoping, and the triangle inequality for sums
-- (∣ Σ f ∣ ≤ Σ ∣ f ∣, in the tail form used by the convergence tests).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Series.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Field.Abs F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Data.Integer.Base using (+_)
open import Relation.Binary.Reasoning.PartialOrder poset

infix 5 Σ[<_]_

Σ[<_]_ : ℕ → (ℕ → A) → A
Σ[< zero ] f  = 0#
Σ[< suc n ] f = (Σ[< n ] f) + f n

-- the sequence of absolute values
abs : (ℕ → A) → ℕ → A
abs f i = ∣ f i ∣

Σ-zero : ∀ n → (Σ[< n ] (λ _ → 0#)) ≈ 0#
Σ-zero zero    = refl
Σ-zero (suc n) = trans (+-cong (Σ-zero n) refl) (+-identityˡ 0#)

Σ-cong< : ∀ {f g} n → (∀ i → i ℕ.< n → f i ≈ g i) → (Σ[< n ] f) ≈ (Σ[< n ] g)
Σ-cong< zero    h = refl
Σ-cong< (suc n) h = +-cong (Σ-cong< n (λ i i<n → h i (ℕP.m<n⇒m<1+n i<n))) (h n (ℕP.n<1+n n))

Σ-cong : ∀ {f g} n → (∀ i → f i ≈ g i) → (Σ[< n ] f) ≈ (Σ[< n ] g)
Σ-cong n h = Σ-cong< n (λ i _ → h i)

Σ-≡ : ∀ {m n} f → m ≡ n → (Σ[< m ] f) ≈ (Σ[< n ] f)
Σ-≡ f ≡.refl = refl

Σ-+ : ∀ f g n → (Σ[< n ] (λ i → f i + g i)) ≈ ((Σ[< n ] f) + (Σ[< n ] g))
Σ-+ f g zero    = sym (+-identityˡ 0#)
Σ-+ f g (suc n) = trans (+-cong (Σ-+ f g n) refl)
  (solve 4 (λ x y u v → (x :+ y) :+ (u :+ v) := (x :+ u) :+ (y :+ v)) refl
     (Σ[< n ] f) (Σ[< n ] g) (f n) (g n))

Σ-neg : ∀ f n → (Σ[< n ] (λ i → - f i)) ≈ (- (Σ[< n ] f))
Σ-neg f zero    = sym -0≈0
Σ-neg f (suc n) = trans (+-cong (Σ-neg f n) refl)
  (solve 2 (λ x u → :- x :+ :- u := :- (x :+ u)) refl (Σ[< n ] f) (f n))

Σ-- : ∀ f g n → (Σ[< n ] (λ i → f i - g i)) ≈ ((Σ[< n ] f) - (Σ[< n ] g))
Σ-- f g zero    = sym (solve 0 (con (+ 0) :- con (+ 0) := con (+ 0)) refl)
Σ-- f g (suc n) = trans (+-cong (Σ-- f g n) refl)
  (solve 4 (λ x y u v → (x :- y) :+ (u :- v) := (x :+ u) :- (y :+ v)) refl
     (Σ[< n ] f) (Σ[< n ] g) (f n) (g n))

Σ-*ˡ : ∀ c f n → (Σ[< n ] (λ i → c * f i)) ≈ (c * (Σ[< n ] f))
Σ-*ˡ c f zero    = sym (zeroʳ c)
Σ-*ˡ c f (suc n) = trans (+-cong (Σ-*ˡ c f n) refl)
  (solve 3 (λ c x u → c :* x :+ c :* u := c :* (x :+ u)) refl c (Σ[< n ] f) (f n))

Σ-*ʳ : ∀ c f n → (Σ[< n ] (λ i → f i * c)) ≈ ((Σ[< n ] f) * c)
Σ-*ʳ c f zero    = sym (zeroˡ c)
Σ-*ʳ c f (suc n) = trans (+-cong (Σ-*ʳ c f n) refl)
  (solve 3 (λ c x u → x :* c :+ u :* c := (x :+ u) :* c) refl c (Σ[< n ] f) (f n))

Σ-mono< : ∀ {f g} n → (∀ i → i ℕ.< n → f i ≤ g i) → (Σ[< n ] f) ≤ (Σ[< n ] g)
Σ-mono< zero    h = ≤-refl
Σ-mono< (suc n) h = +-mono-≤-≤ (Σ-mono< n (λ i i<n → h i (ℕP.m<n⇒m<1+n i<n))) (h n (ℕP.n<1+n n))

Σ-nonneg : ∀ {f} n → (∀ i → 0# ≤ f i) → 0# ≤ (Σ[< n ] f)
Σ-nonneg {f} n h = ≤-respˡ-≈ (Σ-zero n) (Σ-mono< {λ _ → 0#} {f} n (λ i _ → h i))

-- splitting at an index
Σ-split : ∀ f m n → (Σ[< m ℕ.+ n ] f) ≈ ((Σ[< m ] f) + (Σ[< n ] (λ i → f (m ℕ.+ i))))
Σ-split f m zero    = trans (Σ-≡ f (ℕP.+-identityʳ m)) (sym (+-identityʳ (Σ[< m ] f)))
Σ-split f m (suc n) =
  trans (Σ-≡ f (ℕP.+-suc m n))
    (trans (+-cong (Σ-split f m n) refl) (+-assoc (Σ[< m ] f) (Σ[< n ] (λ i → f (m ℕ.+ i))) (f (m ℕ.+ n))))

Σ-telescope : ∀ (f : ℕ → A) n → (Σ[< n ] (λ i → f (suc i) - f i)) ≈ (f n - f ℕ.zero)
Σ-telescope f zero    = sym (solve 1 (λ x → x :- x := con (+ 0)) refl (f ℕ.zero))
Σ-telescope f (suc n) = trans (+-cong {Σ[< n ] (λ i → f (suc i) - f i)} {f n - f ℕ.zero} {f (suc n) - f n} {f (suc n) - f n} (Σ-telescope f n) refl)
  (solve 3 (λ x y z → (y :- x) :+ (z :- y) := z :- x) refl (f ℕ.zero) (f n) (f (suc n)))

-- triangle inequality
Σ-∣∣≤ : ∀ f n → ∣ Σ[< n ] f ∣ ≤ (Σ[< n ] abs f)
Σ-∣∣≤ f zero    = ∣∣≤-intro ≤-refl (≤-respˡ-≈ (sym -0≈0) ≤-refl)
Σ-∣∣≤ f (suc n) = ∣+∣≤ (Σ-∣∣≤ f n) (≤-refl {∣ f n ∣})

0≤Σ-abs : ∀ f n → 0# ≤ (Σ[< n ] abs f)
0≤Σ-abs f n = Σ-nonneg {abs f} n (λ i → 0≤∣x∣ (f i))

private
  abs-step : ∀ f p → (Σ[< p ] abs f) ≤ (Σ[< suc p ] abs f)
  abs-step f p = ≤-respˡ-≈ (+-identityʳ (Σ[< p ] abs f)) (+-mono-≤ˡ (Σ[< p ] abs f) (0≤∣x∣ (f p)))

  abs-mono′ : ∀ f {m p} → m ℕ.≤′ p → (Σ[< m ] abs f) ≤ (Σ[< p ] abs f)
  abs-mono′ f ℕ.≤′-refl       = ≤-refl
  abs-mono′ f {m} {suc p} (ℕ.≤′-step h) = ≤-trans {Σ[< m ] abs f} {Σ[< p ] abs f} {Σ[< suc p ] abs f} (abs-mono′ f h) (abs-step f p)

  x-x : ∀ x → (x - x) ≈ 0#
  x-x x = solve 1 (λ x → x :- x := con (+ 0)) refl x

  tail′ : ∀ f {m p} → m ℕ.≤′ p →
          ∣ (Σ[< p ] f) - (Σ[< m ] f) ∣ ≤ ((Σ[< p ] abs f) - (Σ[< m ] abs f))
  tail′ f {m} ℕ.≤′-refl = ∣∣≤-intro
    (≤-respˡ-≈ (sym (x-x (Σ[< m ] f))) (≤-respʳ-≈ (sym (x-x (Σ[< m ] abs f))) ≤-refl))
    (≤-respˡ-≈ (sym (trans (-‿cong (x-x (Σ[< m ] f))) -0≈0)) (≤-respʳ-≈ (sym (x-x (Σ[< m ] abs f))) ≤-refl))
  tail′ f {m} {suc p} (ℕ.≤′-step h) =
    ≤-respʳ-≈ (solve 3 (λ U Um u → (U :- Um) :+ u := (U :+ u) :- Um) refl (Σ[< p ] abs f) (Σ[< m ] abs f) ∣ f p ∣)
      (∣∣≤-resp-≈ (sym (solve 3 (λ S Sm x → (S :+ x) :- Sm := (S :- Sm) :+ x) refl (Σ[< p ] f) (Σ[< m ] f) (f p)))
        (∣+∣≤ (tail′ f h) (≤-refl {∣ f p ∣})))

Σ-abs-mono : ∀ f {m p} → m ℕ.≤ p → (Σ[< m ] abs f) ≤ (Σ[< p ] abs f)
Σ-abs-mono f m≤p = abs-mono′ f (ℕP.≤⇒≤′ m≤p)

-- ∣ Σ[m ≤ i < p] f i ∣ ≤ Σ[m ≤ i < p] ∣ f i ∣
Σ-tail-∣∣≤ : ∀ f {m p} → m ℕ.≤ p →
             ∣ (Σ[< p ] f) - (Σ[< m ] f) ∣ ≤ ((Σ[< p ] abs f) - (Σ[< m ] abs f))
Σ-tail-∣∣≤ f m≤p = tail′ f (ℕP.≤⇒≤′ m≤p)
