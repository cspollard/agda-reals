{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Shifting series (PLAN.md M18b): dropping the first term, prepending a
-- term, and the convergence of a series whose tail from index k converges.
--
--   summable-drop    IsAbsSummable f  →  IsAbsSummable (f ∘ suc)
--   summable-cons a  IsAbsSummable f  →  IsAbsSummable (cons a f)
--   Converges-pre k  Converges (f (k + ·)) l  →  Converges f (l + Σ[< k ] f)
--
-- These index shifts are what termwise differentiation and integration of
-- a power series need (Entire, Derivative).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.PowerSeries.Shift
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; abs; Σ-split; Σ-≡)
open import Data.Real.Abstract.Series.Convergence F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

cons : A → (ℕ → A) → ℕ → A
cons x f zero    = x
cons x f (suc n) = f n

-- Σ over the dropped series, and over the consed one, from the original
drop-sum : ∀ f n → (Σ[< suc n ] abs f) ≈ (∣ f 0 ∣ + (Σ[< n ] abs (λ i → f (suc i))))
drop-sum f n = trans (Σ-split (abs f) 1 n) (+-cong (+-identityˡ ∣ f 0 ∣) refl)

summable-drop : ∀ {f} → IsAbsSummable f → IsAbsSummable (λ i → f (suc i))
summable-drop {f} S = record
  { M = M ; T = λ m → T (suc m) ; N = N ; M≤N = M≤N
  ; tail = λ {m} {p} M≤m m≤p → ≤-respˡ-≈ (e m p) (tail (ℕP.m≤n⇒m≤1+n M≤m) (s≤s m≤p))
  ; T-anti = λ M≤m m≤n → T-anti (ℕP.m≤n⇒m≤1+n M≤m) (s≤s m≤n)
  ; T-small = λ k → ≤-trans {T (suc (N k))} {T (N k)} {_} (T-anti (M≤N k) (ℕP.n≤1+n _)) (T-small k)
  }
  where
  open IsAbsSummable S
  e : ∀ m p → ((Σ[< suc p ] abs f) - (Σ[< suc m ] abs f))
              ≈ ((Σ[< p ] abs (λ i → f (suc i))) - (Σ[< m ] abs (λ i → f (suc i))))
  e m p = trans (+-cong (drop-sum f p) (-‿cong (drop-sum f m)))
    (solve 3 (λ z u v → (z :+ u) :- (z :+ v) := u :- v) refl ∣ f 0 ∣ (Σ[< p ] abs (λ i → f (suc i))) (Σ[< m ] abs (λ i → f (suc i))))

cons-sum : ∀ x f n → (Σ[< suc n ] abs (cons x f)) ≈ (∣ x ∣ + (Σ[< n ] abs f))
cons-sum x f n = trans (Σ-split (abs (cons x f)) 1 n) (+-cong (+-identityˡ ∣ x ∣) refl)

summable-cons : ∀ {f} (x : A) → IsAbsSummable f → IsAbsSummable (cons x f)
summable-cons {f} x S = record
  { M = suc M ; T = λ m → T (ℕ.pred m) ; N = λ k → suc (N k) ; M≤N = λ k → s≤s (M≤N k)
  ; tail = tail′ ; T-anti = anti ; T-small = T-small
  }
  where
  open IsAbsSummable S
  tail′ : ∀ {m p} → suc M ℕ.≤ m → m ℕ.≤ p →
          ((Σ[< p ] abs (cons x f)) - (Σ[< m ] abs (cons x f))) ≤ T (ℕ.pred m)
  tail′ {zero} ()
  tail′ {suc m} {zero} _ ()
  tail′ {suc m} {suc p} (s≤s M≤m) (s≤s m≤p) =
    ≤-respˡ-≈ (sym (trans (+-cong (cons-sum x f p) (-‿cong (cons-sum x f m)))
      (solve 3 (λ z u v → (z :+ u) :- (z :+ v) := u :- v) refl ∣ x ∣ (Σ[< p ] abs f) (Σ[< m ] abs f))))
      (tail M≤m m≤p)
  anti : ∀ {m n} → suc M ℕ.≤ m → m ℕ.≤ n → T (ℕ.pred n) ≤ T (ℕ.pred m)
  anti {zero} ()
  anti {suc m} {zero} _ ()
  anti {suc m} {suc n} (s≤s M≤m) (s≤s m≤n) = T-anti M≤m m≤n

-- a series whose tail from k converges
Converges-pre : ∀ k {f l} → Converges (λ i → f (k ℕ.+ i)) l → Converges f (l + (Σ[< k ] f))
Converges-pre k {f} {l} C j = (k ℕ.+ proj₁ (C j)) , λ n k+K≤n →
  ∣∣≤-resp-≈ (e n (ℕP.≤-trans (ℕP.m≤m+n k _) k+K≤n)) (proj₂ (C j) (n ℕ.∸ k) (K≤ n k+K≤n))
  where
  K≤ : ∀ n → (k ℕ.+ proj₁ (C j)) ℕ.≤ n → proj₁ (C j) ℕ.≤ (n ℕ.∸ k)
  K≤ n h = ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (ℕP.m+n∸m≡n k (proj₁ (C j))))) (ℕP.∸-monoˡ-≤ k h)

  e : ∀ n → k ℕ.≤ n →
      ((Σ[< n ℕ.∸ k ] (λ i → f (k ℕ.+ i))) - l) ≈ ((Σ[< n ] f) - (l + (Σ[< k ] f)))
  e n k≤n = sym (trans
    (+-cong (trans (Σ-≡ f (≡.sym (ℕP.m+[n∸m]≡n k≤n))) (Σ-split f k (n ℕ.∸ k))) refl)
    (solve 3 (λ z u l → (z :+ u) :- (l :+ z) := u :- l) refl (Σ[< k ] f) (Σ[< n ℕ.∸ k ] (λ i → f (k ℕ.+ i))) l))
