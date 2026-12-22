{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's reals are Dedekind complete: every cut of ℚ
-- (Data.Real.Specification.Cut) has a value, so Bishop's reals are an
-- external DedekindReals (PLAN.md M24).
--
-- Locatedness is data here (⊎), so a cut can be searched: walk up a
-- grid of mesh h from a point of L until the next-but-one point is in
-- U.  This brackets the cut within h + h.  At h = 1/(2n+2) the lower
-- ends of the brackets form a regular sequence, which is the value.
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Dedekind where

open import Level using (0ℓ)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using ()
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Function.Bundles using (mk⇔; module Equivalence)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Unary using (Pred)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality using (≃-refl; ≃-sym)
open import Data.Real.Bishop.Properties.Order using (<-respˡ-≃; <-respʳ-≃)
open import Data.Real.Bishop.Instances.Field using (isOrderedHeytingField; orderedHeytingField)
open import Data.Real.Bishop.Instances.Complete using (isArchimedean; ⌜⌝≃fromℚ)
import Data.Real.Rational as Q
import Data.Real.Specification as Specification
open import Data.Real.Specification.Cut using (IsCut)
open import Data.Real.Specification.Bundles using (DedekindReals)

private
  module S = Specification isOrderedHeytingField

private
  0<1/ : ∀ n → ℚ.0ℚ ℚ.< 1/[1+ n ]
  0<1/ = Q.1/[1+]-pos

  +-cancelʳ-< : ∀ e {a b} → a ℚ.+ e ℚ.< b ℚ.+ e → a ℚ.< b
  +-cancelʳ-< e h = ℚ.≰⇒> λ b≤a → ℚ.<-irrefl refl (ℚ.<-≤-trans h (ℚ.+-monoˡ-≤ e b≤a))

  p+[q-p]≡q : ∀ p q → p ℚ.+ (q ℚ.- p) ≡ q
  p+[q-p]≡q p q = trans (ℚ.+-comm p (q ℚ.- p))
    (trans (ℚ.+-assoc q (ℚ.- p) p)
      (trans (cong (q ℚ.+_) (ℚ.+-inverseˡ p)) (ℚ.+-identityʳ q)))

------------------------------------------------------------------------
-- Approximating a cut

private
  module Search {L U : Pred ℚ 0ℓ} (cut : IsCut L U) where
    open IsCut cut
    open Equivalence using (from; to)

    L-down : ∀ {q r} → q ℚ.< r → L r → L q
    L-down {q} {r} q<r l = from (roundedL q) (r , q<r , l)

    U-up : ∀ {q r} → q ℚ.≤ r → U q → U r
    U-up {q} {r} q≤r u with ℚ.<-cmp q r
    ... | tri< q<r _ _ = from (roundedU r) (q , q<r , u)
    ... | tri≈ _ q≡r _ = subst U q≡r u
    ... | tri> _ _ r<q = ⊥-elim (ℚ.<-irrefl refl (ℚ.<-≤-trans r<q q≤r))

    L<U : ∀ {q r} → L q → U r → q ℚ.< r
    L<U {q} {r} l u with ℚ.<-cmp q r
    ... | tri< q<r _ _ = q<r
    ... | tri≈ _ q≡r _ = ⊥-elim (disjoint r (subst L q≡r l) u)
    ... | tri> _ _ r<q = ⊥-elim (disjoint r (L-down r<q l) u)

    -- A lower point whose translate by h + h is upper.
    Bracket : ℚ → Set
    Bracket h = Σ[ a ∈ ℚ ] (L a × U (a ℚ.+ (h ℚ.+ h)))

    private
      shift : ∀ a h k → a ℚ.+ Q.ℕ→ℚ (suc k) ℚ.* h ≡ (a ℚ.+ h) ℚ.+ Q.ℕ→ℚ k ℚ.* h
      shift a h k = trans (cong (a ℚ.+_)
          (trans (cong (ℚ._* h) (Q.ℕ→ℚ-suc k))
            (trans (ℚ.*-distribʳ-+ h ℚ.1ℚ (Q.ℕ→ℚ k))
                   (cong (ℚ._+ Q.ℕ→ℚ k ℚ.* h) (ℚ.*-identityˡ h)))))
        (sym (ℚ.+-assoc a h (Q.ℕ→ℚ k ℚ.* h)))

    -- Walk at most `fuel` steps of size h up from a ∈ L.
    walk : ∀ h → ℚ.0ℚ ℚ.< h → ∀ fuel a → L a → U (a ℚ.+ Q.ℕ→ℚ fuel ℚ.* h) → Bracket h
    walk h 0<h zero a l u = ⊥-elim (disjoint a l (subst U
      (trans (cong (a ℚ.+_) (trans (cong (ℚ._* h) Q.ℕ→ℚ-zero) (ℚ.*-zeroˡ h))) (ℚ.+-identityʳ a)) u))
    walk h 0<h (suc k) a l u with located {a ℚ.+ h} {a ℚ.+ (h ℚ.+ h)} a+h<a+2h
      where
      a+h<a+2h : a ℚ.+ h ℚ.< a ℚ.+ (h ℚ.+ h)
      a+h<a+2h = ℚ.+-monoʳ-< a
        (subst (ℚ._< h ℚ.+ h) (ℚ.+-identityʳ h) (ℚ.+-monoʳ-< h 0<h))
    ... | inj₁ l′ = walk h 0<h k (a ℚ.+ h) l′ (subst U (shift a h k) u)
    ... | inj₂ u′ = a , l , u′

    -- m * (j+1) steps of size 1/(j+1) cover a distance m.
    steps : ∀ j m → Q.ℕ→ℚ (m ℕ.* suc j) ℚ.* 1/[1+ j ] ≡ Q.ℕ→ℚ m
    steps j zero    = trans (cong (ℚ._* 1/[1+ j ]) Q.ℕ→ℚ-zero)
                        (trans (ℚ.*-zeroˡ 1/[1+ j ]) (sym Q.ℕ→ℚ-zero))
    steps j (suc m) = trans (cong (ℚ._* 1/[1+ j ]) (sym (Q.ℕ→ℚ-homo-+ (suc j) (m ℕ.* suc j))))
      (trans (ℚ.*-distribʳ-+ 1/[1+ j ] (Q.ℕ→ℚ (suc j)) (Q.ℕ→ℚ (m ℕ.* suc j)))
        (trans (cong₂ ℚ._+_ (Q.ℕ→ℚ[1+m]*1/[1+m] j) (steps j m)) (sym (Q.ℕ→ℚ-suc m))))

    bracket : ∀ j → Bracket 1/[1+ j ]
    bracket j = walk h (0<1/ j) fuel a la (U-up b≤ ub)
      where
      h a b : ℚ
      h = 1/[1+ j ]
      a = proj₁ inhabitedL
      b = proj₁ inhabitedU
      la : L a
      la = proj₂ inhabitedL
      ub : U b
      ub = proj₂ inhabitedU
      m fuel : ℕ
      m = suc ℤ.∣ ℚ.↥ (b ℚ.- a) ∣
      fuel = m ℕ.* suc j
      b≤ : b ℚ.≤ a ℚ.+ Q.ℕ→ℚ fuel ℚ.* h
      b≤ = subst (ℚ._≤ a ℚ.+ Q.ℕ→ℚ fuel ℚ.* h) (p+[q-p]≡q a b)
        (ℚ.+-monoʳ-≤ a (subst (b ℚ.- a ℚ.≤_) (sym (steps j m)) (Q.≤ℕ→ℚ (b ℚ.- a))))

    --------------------------------------------------------------------
    -- The value

    lo : ℕ → ℚ
    lo n = proj₁ (bracket (1 ·⁺ n))

    lo∈L : ∀ n → L (lo n)
    lo∈L n = proj₁ (proj₂ (bracket (1 ·⁺ n)))

    hi∈U : ∀ n → U (lo n ℚ.+ 1/[1+ n ])
    hi∈U n = subst (λ w → U (lo n ℚ.+ w)) (Q.1/[1+1·⁺]-half n) (proj₂ (proj₂ (bracket (1 ·⁺ n))))

    lo-regular : IsRegular lo
    lo-regular m n = Q.∣p-q∣≤e-intro (step m n) (subst (λ e → lo n ℚ.≤ lo m ℚ.+ e)
                                          (ℚ.+-comm 1/[1+ n ] 1/[1+ m ]) (step n m))
      where
      step : ∀ m n → lo m ℚ.≤ lo n ℚ.+ (1/[1+ m ] ℚ.+ 1/[1+ n ])
      step m n = ℚ.≤-trans (ℚ.<⇒≤ (L<U (lo∈L m) (hi∈U n)))
        (ℚ.+-monoʳ-≤ (lo n) (subst (ℚ._≤ 1/[1+ m ] ℚ.+ 1/[1+ n ]) (ℚ.+-identityˡ 1/[1+ n ])
          (ℚ.+-monoˡ-≤ 1/[1+ n ] (Q.1/[1+]-nonNeg m))))

    value : ℝ
    value = mkℝ lo lo-regular

    --------------------------------------------------------------------
    -- L = {q | q < value}, U = {q | value < q}

    private
      -- a + e < b  ⇔  e < b - a
      to-diff : ∀ {a e b} → a ℚ.+ e ℚ.< b → e ℚ.< b ℚ.- a
      to-diff {a} {e} {b} h = subst (ℚ._< b ℚ.- a)
        (trans (cong (ℚ._- a) (ℚ.+-comm a e))
          (trans (ℚ.+-assoc e a (ℚ.- a))
            (trans (cong (e ℚ.+_) (ℚ.+-inverseʳ a)) (ℚ.+-identityʳ e))))
        (ℚ.+-monoˡ-< (ℚ.- a) h)

      from-diff : ∀ {a e b} → e ℚ.< b ℚ.- a → a ℚ.+ e ℚ.< b
      from-diff {a} {e} {b} h = subst (a ℚ.+ e ℚ.<_) (p+[q-p]≡q a b) (ℚ.+-monoʳ-< a h)

      -- Between q < r there is room for twice 1/(N+1).
      room : ∀ {q r} → q ℚ.< r → Σ[ N ∈ ℕ ] q ℚ.+ Q.2/[1+ N ] ℚ.≤ r
      room {q} {r} q<r with Q.∃2/[1+]≤ (Q.p<q⇒0<q-p {q} {r} q<r)
      ... | N , le = N , subst (q ℚ.+ Q.2/[1+ N ] ℚ.≤_) (p+[q-p]≡q q r) (ℚ.+-monoʳ-≤ q le)

      past : ∀ a N → a ℚ.+ 1/[1+ N ] ℚ.< a ℚ.+ Q.2/[1+ N ]
      past a N = ℚ.+-monoʳ-< a
        (subst (ℚ._< Q.2/[1+ N ]) (ℚ.+-identityʳ 1/[1+ N ]) (ℚ.+-monoʳ-< 1/[1+ N ] (0<1/ N)))

    below : ∀ q → L q → fromℚ q < value
    below q l = go (Equivalence.to (roundedL q) l)
      where
      go : Σ[ r ∈ ℚ ] (q ℚ.< r × L r) → fromℚ q < value
      go (r , q<r , lr) = mk< N (to-diff {q} (+-cancelʳ-< 1/[1+ N ] {q ℚ.+ 1/[1+ N ]} {lo (1 ·⁺ N)} chain))
        where
        N : ℕ
        N = proj₁ (room q<r)
        open ℚ.≤-Reasoning
        chain : (q ℚ.+ 1/[1+ N ]) ℚ.+ 1/[1+ N ] ℚ.< lo (1 ·⁺ N) ℚ.+ 1/[1+ N ]
        chain = begin-strict
          (q ℚ.+ 1/[1+ N ]) ℚ.+ 1/[1+ N ]   ≡⟨ ℚ.+-assoc q 1/[1+ N ] 1/[1+ N ] ⟩
          q ℚ.+ Q.2/[1+ N ]                 ≤⟨ proj₂ (room q<r) ⟩
          r                                  <⟨ L<U lr (hi∈U (1 ·⁺ N)) ⟩
          lo (1 ·⁺ N) ℚ.+ 1/[1+ 1 ·⁺ N ]    ≤⟨ ℚ.+-monoʳ-≤ (lo (1 ·⁺ N)) (ℚ.<⇒≤ (Q.1/[1+1·⁺]<1/[1+] N)) ⟩
          lo (1 ·⁺ N) ℚ.+ 1/[1+ N ]         ∎

    below⁻ : ∀ q → fromℚ q < value → L q
    below⁻ q (mk< k p) = L-down
      (ℚ.≤-<-trans (subst (ℚ._≤ q ℚ.+ 1/[1+ k ]) (ℚ.+-identityʳ q) (ℚ.+-monoʳ-≤ q (Q.1/[1+]-nonNeg k)))
                   (from-diff {q} p))
      (lo∈L (1 ·⁺ k))

    above : ∀ q → U q → value < fromℚ q
    above q u = go (Equivalence.to (roundedU q) u)
      where
      go : Σ[ r ∈ ℚ ] (r ℚ.< q × U r) → value < fromℚ q
      go (r , r<q , ur) = mk< N (to-diff {lo (1 ·⁺ N)} chain)
        where
        N : ℕ
        N = proj₁ (room r<q)
        chain : lo (1 ·⁺ N) ℚ.+ 1/[1+ N ] ℚ.< q
        chain = ℚ.<-≤-trans
          (ℚ.<-trans (ℚ.+-monoˡ-< 1/[1+ N ] (L<U (lo∈L (1 ·⁺ N)) ur)) (past r N))
          (proj₂ (room r<q))

    above⁻ : ∀ q → value < fromℚ q → U q
    above⁻ q (mk< k p) = U-up
      (ℚ.<⇒≤ (ℚ.<-trans (ℚ.+-monoʳ-< (lo (1 ·⁺ k)) (Q.1/[1+1·⁺]<1/[1+] k))
                         (from-diff {lo (1 ·⁺ k)} p)))
      (hi∈U (1 ·⁺ k))

------------------------------------------------------------------------
-- Dedekind completeness

private
  cutValue : ∀ {L U} (cut : IsCut L U) → Σ[ x ∈ ℝ ] S.IsCutValue L U x
  cutValue cut = value , record
    { lower = λ q → mk⇔
        (λ l → <-respˡ-≃ {fromℚ q} {S.⌜ q ⌝} {value} (≃-sym {S.⌜ q ⌝} {fromℚ q} (⌜⌝≃fromℚ q)) (below q l))
        (λ p → below⁻ q (<-respˡ-≃ {S.⌜ q ⌝} {fromℚ q} {value} (⌜⌝≃fromℚ q) p))
    ; upper = λ q → mk⇔
        (λ u → <-respʳ-≃ {value} {fromℚ q} {S.⌜ q ⌝} (≃-sym {S.⌜ q ⌝} {fromℚ q} (⌜⌝≃fromℚ q)) (above q u))
        (λ p → above⁻ q (<-respʳ-≃ {value} {S.⌜ q ⌝} {fromℚ q} (⌜⌝≃fromℚ q) p))
    }
    where open Search cut

isDedekindComplete : S.IsDedekindComplete
isDedekindComplete = record { value = λ L U cut → cutValue cut }

dedekindReals : DedekindReals 0ℓ 0ℓ 0ℓ 0ℓ
dedekindReals = record
  { orderedHeytingField = orderedHeytingField
  ; isArchimedean       = isArchimedean
  ; isDedekindComplete  = isDedekindComplete
  }
