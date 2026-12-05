{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M6: Bishop's reals are Cauchy reals in Setoids.
--
-- Both properties are proved on the discrete cover of the stage Γ, where
-- a map need not respect the equality of Γ, so it may use the sequence
-- of a chosen representative:
--
-- * Cauchy completeness: a regular sequence x : Γ × N ⇒ ℝ gives, for
--   each γ, a regular sequence of Bishop reals, and its limit is M1's.
-- * Rational approximation: x γ is approximated by its own terms
--   (x γ)ₙ, each named inside the rationals object as
--   (a − b) · 1/(d+1) with a, b, d natural numbers (Represent).
--
-- The bridge is pointwise: internal Within, n ↦ n·1 and 1/(n+1) are
-- evaluated at an element and compared with M1's (fromℕ-pt, inv-pt,
-- within⇔).
------------------------------------------------------------------------

module Reals.Instance.Setoids.Cauchy where

open import Level using (0ℓ; Lift; lift; lower)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
import Data.Rational.Base as ℚ
import Data.Rational.Properties as ℚ
open import Reals.Rational using (ℕ→ℚ-homo-+)

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

import Reals.Bishop as B
open import Reals.Rational using (1/[1+_]; ℕ→ℚ; ℕ→ℚ[1+m]*1/[1+m]; ℕ→ℚ-zero; ℕ→ℚ-one)
open import Reals.Rational.Represent using (numPos; numNeg; den; represent)
open import Reals.Instance.Setoids.Ring 0ℓ using (negate-≈)
open import Reals.Instance.Setoids.NaturalNumbers 0ℓ using (ℕₛ; Setoids-PNNO)
open import Reals.Instance.Setoids.Rationals 0ℓ using (module SetoidsQ)
open import Reals.Instance.Setoids.OrderedField using (ℝᴿ; ℝₛ; orderedField; ≤⇔; +-pt; ·-pt)
open import Categories.Internal.Instance.Setoids 0ℓ
open import Categories.Internal.Logic (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)
open import Categories.Object.OrderedField (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)
open import Categories.Object.NumberObjects cartesian Setoids-PNNO
  using (fromℕᴿ; fromℕᴿ-zero; fromℕᴿ-suc; fromℕᴿ-natural; arr-+; arr-·; arr-neg; PositivesInvertible; PositivesInvertible-⇒; IsRationals)
open import Categories.Object.NaturalNumbers.Recursion cartesian Setoids-PNNO
  using (s) renaming (zero to zeroᴺ; suc to sucᴺ)
import Reals.Specification (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as S

open Category 𝒮 using (Obj; _⇒_; _∘_; id; _≈_)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; _⁂_) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)
open CommutativeRing ℝᴿ using (_+_; _·_; _-_; -_; 1#)
open CommutativeRing⇒ using (arr)
module Q = SetoidsQ

private
  variable
    Γ Δ : Obj

  -- 1/(n+1) in the ordered field, the one in the specification
  inv : Γ ⇒ ℕₛ → Γ ⇒ ℝₛ
  inv n = S.1/[1+_] orderedField n

------------------------------------------------------------------------
-- n ↦ n · 1 and 1/(n+1), pointwise

fromℚ-+ : ∀ p q → B.fromℚ p B.+ B.fromℚ q B.≃ B.fromℚ (p ℚ.+ q)
fromℚ-+ p q = B.pointwise-≃ {B.fromℚ p B.+ B.fromℚ q} {B.fromℚ (p ℚ.+ q)} λ _ → ≡.refl

fromℕ-pt : ∀ k → fromℕᴿ ℝᴿ ⟨$⟩ lift k B.≃ B.fromℚ (ℕ→ℚ k)
fromℕ-pt zero = B.≃-trans {fromℕᴿ ℝᴿ ⟨$⟩ lift zero} {B.0ℝ} {B.fromℚ (ℕ→ℚ zero)}
  (fromℕᴿ-zero {ℝᴿ} {⋆} {tt})
  (B.pointwise-≃ {B.0ℝ} {B.fromℚ (ℕ→ℚ zero)} λ _ → ≡.sym ℕ→ℚ-zero)
fromℕ-pt (suc k) =
  B.≃-trans {fromℕᴿ ℝᴿ ⟨$⟩ lift (suc k)} {(fromℕᴿ ℝᴿ ∘ pt ℕₛ (lift k) + 1#) ⟨$⟩ tt} {B.fromℚ (ℕ→ℚ (suc k))}
    (fromℕᴿ-suc {ℝᴿ} (pt ℕₛ (lift k)) {tt})
    (B.≃-trans {(fromℕᴿ ℝᴿ ∘ pt ℕₛ (lift k) + 1#) ⟨$⟩ tt}
               {((fromℕᴿ ℝᴿ ∘ pt ℕₛ (lift k)) ⟨$⟩ tt) B.+ (1# {⋆} ⟨$⟩ tt)}
               {B.fromℚ (ℕ→ℚ (suc k))}
      (+-pt (fromℕᴿ ℝᴿ ∘ pt ℕₛ (lift k)) 1# tt)
      (step k ((fromℕᴿ ℝᴿ ∘ pt ℕₛ (lift k)) ⟨$⟩ tt) (1# {⋆} ⟨$⟩ tt) (fromℕ-pt k) (B.≃-refl {B.1ℝ})))
  where
  -- (v and w are kept abstract: comparing two B.+ terms unfolds them)
  step : ∀ k v w → v B.≃ B.fromℚ (ℕ→ℚ k) → w B.≃ B.1ℝ → v B.+ w B.≃ B.fromℚ (ℕ→ℚ (suc k))
  step k v w e e′ =
    B.≃-trans {v B.+ w} {B.fromℚ (ℕ→ℚ k) B.+ B.fromℚ (ℕ→ℚ 1)} {B.fromℚ (ℕ→ℚ (suc k))}
      (B.+-cong {v} {B.fromℚ (ℕ→ℚ k)} {w} {B.fromℚ (ℕ→ℚ 1)} e
        (B.≃-trans {w} {B.1ℝ} {B.fromℚ (ℕ→ℚ 1)} e′
          (B.pointwise-≃ {B.1ℝ} {B.fromℚ (ℕ→ℚ 1)} λ _ → ≡.sym ℕ→ℚ-one)))
      (B.≃-trans {B.fromℚ (ℕ→ℚ k) B.+ B.fromℚ (ℕ→ℚ 1)} {B.fromℚ (ℕ→ℚ k ℚ.+ ℕ→ℚ 1)}
                 {B.fromℚ (ℕ→ℚ (suc k))}
        (fromℚ-+ (ℕ→ℚ k) (ℕ→ℚ 1))
        (B.pointwise-≃ {B.fromℚ (ℕ→ℚ k ℚ.+ ℕ→ℚ 1)} {B.fromℚ (ℕ→ℚ (suc k))} λ _ →
           ≡.trans (ℚ.+-comm (ℕ→ℚ k) (ℕ→ℚ 1)) (ℕ→ℚ-homo-+ 1 k)))

-- The inverse of n + 1 in M1 is the constant 1/(n+1).
inv-unique : ∀ k v → B.fromℚ (ℕ→ℚ (suc k)) B.* v B.≃ B.1ℝ → v B.≃ B.fromℚ 1/[1+ k ]
inv-unique k v e = begin
  v                  ≈⟨ B.≃-sym {B.1ℝ B.* v} {v} (B.*-identityˡ v) ⟩
  B.1ℝ B.* v         ≈⟨ B.*-cong {B.1ℝ} {u B.* K} {v} {v} (B.≃-sym {u B.* K} {B.1ℝ} uK) (B.≃-refl {v}) ⟩
  (u B.* K) B.* v    ≈⟨ B.*-assoc u K v ⟩
  u B.* (K B.* v)    ≈⟨ B.*-cong {u} {u} {K B.* v} {B.1ℝ} (B.≃-refl {u}) e ⟩
  u B.* B.1ℝ         ≈⟨ B.*-identityʳ u ⟩
  u                  ∎
  where
  open SetoidReasoning B.≃-setoid
  u K : B.ℝ
  u = B.fromℚ 1/[1+ k ]
  K = B.fromℚ (ℕ→ℚ (suc k))
  uK : u B.* K B.≃ B.1ℝ
  uK = B.≃-trans {u B.* K} {B.fromℚ (1/[1+ k ] ℚ.* ℕ→ℚ (suc k))} {B.1ℝ}
         (B.≃-sym {B.fromℚ (1/[1+ k ] ℚ.* ℕ→ℚ (suc k))} {u B.* K} (B.fromℚ-*-homo 1/[1+ k ] (ℕ→ℚ (suc k))))
         (B.pointwise-≃ {B.fromℚ (1/[1+ k ] ℚ.* ℕ→ℚ (suc k))} {B.1ℝ} λ _ →
            ≡.trans (ℚ.*-comm 1/[1+ k ] (ℕ→ℚ (suc k))) (ℕ→ℚ[1+m]*1/[1+m] k))

-- Any inverse of n ↦ n + 1 is pointwise 1/(n+1).
inv-pt : ∀ (r : ℕₛ ⇒ ℝₛ) → (fromℕᴿ ℝᴿ ∘ s) · r ≈ 1# → ∀ k → r ⟨$⟩ lift k B.≃ B.fromℚ 1/[1+ k ]
inv-pt r e k = inv-unique k rk (begin
  B.fromℚ (ℕ→ℚ (suc k)) B.* rk               ≈⟨ B.*-cong {B.fromℚ (ℕ→ℚ (suc k))} {fromℕᴿ ℝᴿ ⟨$⟩ lift (suc k)} {rk} {rk}
                                                  (B.≃-sym {fromℕᴿ ℝᴿ ⟨$⟩ lift (suc k)} {B.fromℚ (ℕ→ℚ (suc k))}
                                                     (fromℕ-pt (suc k)))
                                                  (B.≃-refl {rk}) ⟩
  (fromℕᴿ ℝᴿ ⟨$⟩ lift (suc k)) B.* rk          ≈⟨ B.≃-sym {((fromℕᴿ ℝᴿ ∘ s) · r) ⟨$⟩ lift k} {(fromℕᴿ ℝᴿ ⟨$⟩ lift (suc k)) B.* rk}
                                                  (·-pt (fromℕᴿ ℝᴿ ∘ s) r (lift k)) ⟩
  ((fromℕᴿ ℝᴿ ∘ s) · r) ⟨$⟩ lift k           ≈⟨ e {lift k} ⟩
  B.1ℝ                                       ∎)
  where
  open SetoidReasoning B.≃-setoid
  rk : B.ℝ
  rk = r ⟨$⟩ lift k

-- The specification's 1/(n+1), at an element.
inv-at : ∀ (n : Γ ⇒ ℕₛ) γ → inv n ⟨$⟩ γ B.≃ B.fromℚ 1/[1+ lower (n ⟨$⟩ γ) ]
inv-at n γ = inv-pt (proj₁ pi) (proj₂ pi) (lower (n ⟨$⟩ γ))
  where pi = S.positivesInvertible orderedField

inv+inv-at : ∀ (m n : Γ ⇒ ℕₛ) γ →
             (inv m + inv n) ⟨$⟩ γ B.≃ B.fromℚ (1/[1+ lower (m ⟨$⟩ γ) ] ℚ.+ 1/[1+ lower (n ⟨$⟩ γ) ])
inv+inv-at m n γ =
  B.≃-trans {(inv m + inv n) ⟨$⟩ γ} {(inv m ⟨$⟩ γ) B.+ (inv n ⟨$⟩ γ)}
            {B.fromℚ (1/[1+ lower (m ⟨$⟩ γ) ] ℚ.+ 1/[1+ lower (n ⟨$⟩ γ) ])}
  (+-pt (inv m) (inv n) γ)
  (B.≃-trans {(inv m ⟨$⟩ γ) B.+ (inv n ⟨$⟩ γ)}
             {B.fromℚ 1/[1+ lower (m ⟨$⟩ γ) ] B.+ B.fromℚ 1/[1+ lower (n ⟨$⟩ γ) ]}
             {B.fromℚ (1/[1+ lower (m ⟨$⟩ γ) ] ℚ.+ 1/[1+ lower (n ⟨$⟩ γ) ])}
    (B.+-cong {inv m ⟨$⟩ γ} {B.fromℚ 1/[1+ lower (m ⟨$⟩ γ) ]}
              {inv n ⟨$⟩ γ} {B.fromℚ 1/[1+ lower (n ⟨$⟩ γ) ]} (inv-at m γ) (inv-at n γ))
    (fromℚ-+ 1/[1+ lower (m ⟨$⟩ γ) ] 1/[1+ lower (n ⟨$⟩ γ) ]))

------------------------------------------------------------------------
-- Within, pointwise

-pt : ∀ (x z : Γ ⇒ ℝₛ) γ → (x - z) ⟨$⟩ γ B.≃ (x ⟨$⟩ γ) B.- (z ⟨$⟩ γ)
-pt x z γ = B.≃-trans {(x - z) ⟨$⟩ γ} {(x ⟨$⟩ γ) B.+ ((- z) ⟨$⟩ γ)} {(x ⟨$⟩ γ) B.- (z ⟨$⟩ γ)}
  (+-pt x (- z) γ)
  (B.+-cong {x ⟨$⟩ γ} {x ⟨$⟩ γ} {(- z) ⟨$⟩ γ} {B.- (z ⟨$⟩ γ)}
    (B.≃-refl {x ⟨$⟩ γ}) (negate-≈ B.+-*-commutativeRing (z ⟨$⟩ γ)))

-- Within is pointwise distance (both directions as separate lemmas: a
-- single ⇔ is slow to elaborate here).
within⇒ : ∀ {ε a b : Γ ⇒ ℝₛ} → S.Within orderedField ε a b →
          ∀ γ → B.∣ (a ⟨$⟩ γ) B.- (b ⟨$⟩ γ) ∣ B.≤ ε ⟨$⟩ γ
within⇒ {Γ} {ε} {a} {b} (S.mkWithin u l) γ = B.within⇒dist {a ⟨$⟩ γ} {b ⟨$⟩ γ} {ε ⟨$⟩ γ}
  (B.≤-respˡ-≃ {(a - b) ⟨$⟩ γ} {(a ⟨$⟩ γ) B.- (b ⟨$⟩ γ)} {ε ⟨$⟩ γ} (-pt a b γ) (to (≤⇔ {Γ} {a - b} {ε}) u γ))
  (B.≤-respˡ-≃ {(b - a) ⟨$⟩ γ} {(b ⟨$⟩ γ) B.- (a ⟨$⟩ γ)} {ε ⟨$⟩ γ} (-pt b a γ) (to (≤⇔ {Γ} {b - a} {ε}) l γ))

⇒≤ : ∀ {ε a b : Γ ⇒ ℝₛ} → (∀ γ → (a ⟨$⟩ γ) B.- (b ⟨$⟩ γ) B.≤ ε ⟨$⟩ γ) → OrderedField._≤_ orderedField (a - b) ε
⇒≤ {Γ} {ε} {a} {b} h = from (≤⇔ {Γ} {a - b} {ε}) λ γ →
     B.≤-respˡ-≃ {(a ⟨$⟩ γ) B.- (b ⟨$⟩ γ)} {(a - b) ⟨$⟩ γ} {ε ⟨$⟩ γ}
       (B.≃-sym {(a - b) ⟨$⟩ γ} {(a ⟨$⟩ γ) B.- (b ⟨$⟩ γ)} (-pt a b γ)) (h γ)


private
  -- (at variables: proj₁/proj₂ of dist⇒within at concrete reals is slow)
  dist⇒≤₁ : ∀ {x y e} → B.∣ x B.- y ∣ B.≤ e → x B.- y B.≤ e
  dist⇒≤₁ {x} {y} {e} h = proj₁ (B.dist⇒within {x} {y} {e} h)
  dist⇒≤₂ : ∀ {x y e} → B.∣ x B.- y ∣ B.≤ e → y B.- x B.≤ e
  dist⇒≤₂ {x} {y} {e} h = proj₂ (B.dist⇒within {x} {y} {e} h)

⇒within : ∀ {ε a b : Γ ⇒ ℝₛ} → (∀ γ → B.∣ (a ⟨$⟩ γ) B.- (b ⟨$⟩ γ) ∣ B.≤ ε ⟨$⟩ γ) →
          S.Within orderedField ε a b
⇒within {Γ} {ε} {a} {b} h = S.mkWithin
  (⇒≤ {Γ} {ε} {a} {b} λ γ → dist⇒≤₁ {a ⟨$⟩ γ} {b ⟨$⟩ γ} {ε ⟨$⟩ γ} (h γ))
  (⇒≤ {Γ} {ε} {b} {a} λ γ → dist⇒≤₂ {a ⟨$⟩ γ} {b ⟨$⟩ γ} {ε ⟨$⟩ γ} (h γ))

------------------------------------------------------------------------
-- Cauchy completeness

private
  -- (at variables, so the bound is never unfolded)
  ≤-≃ʳ : ∀ {d e e′} → e B.≃ e′ → d B.≤ e → d B.≤ e′
  ≤-≃ʳ {d} {e} {e′} = B.≤-respʳ-≃ {d} {e} {e′}

  -- Move a pointwise distance bound to equal points and an equal bound
  -- (at variables: comparing under ∣_∣ at concrete terms unfolds it).
  dist-at : ∀ {u u′ v v′ e e′} → u ≡.≡ u′ → v ≡.≡ v′ → e B.≃ e′ →
            B.∣ u B.- v ∣ B.≤ e → B.∣ u′ B.- v′ ∣ B.≤ e′
  dist-at {u} {.u} {v} {.v} {e} {e′} ≡.refl ≡.refl e≃ h = B.≤-respʳ-≃ {B.∣ u B.- v ∣} {e} {e′} e≃ h

  within-at : ∀ (ε a b : ⋆ ⇒ ℝₛ) → S.Within orderedField ε a b →
              B.∣ (a ⟨$⟩ tt) B.- (b ⟨$⟩ tt) ∣ B.≤ ε ⟨$⟩ tt
  within-at ε a b h = within⇒ {⋆} {ε} {a} {b} h tt

module Complete {Γ : Obj} (x : Γ ×ᶜ ℕₛ ⇒ ℝₛ) (r : S.IsRegular orderedField x) where
  open S.IsRegular r

  xs : Setoid.Carrier Γ → ℕ → B.ℝ
  xs γ k = x ⟨$⟩ (γ , lift k)

  reg : ∀ (γ : Setoid.Carrier Γ) → B.IsRegularSeq (xs γ)
  reg γ m k = dist-at {(x ∘ ⟨ pt Γ γ , pt ℕₛ (lift m) ⟩) ⟨$⟩ tt} {xs γ m}
                      {(x ∘ ⟨ pt Γ γ , pt ℕₛ (lift k) ⟩) ⟨$⟩ tt} {xs γ k}
                      {(inv (pt ℕₛ (lift m)) + inv (pt ℕₛ (lift k))) ⟨$⟩ tt}
                      {B.fromℚ (1/[1+ m ] ℚ.+ 1/[1+ k ])}
    ≡.refl ≡.refl (inv+inv-at (pt ℕₛ (lift m)) (pt ℕₛ (lift k)) tt)
    (within-at (inv (pt ℕₛ (lift m)) + inv (pt ℕₛ (lift k)))
               (x ∘ ⟨ pt Γ γ , pt ℕₛ (lift m) ⟩) (x ∘ ⟨ pt Γ γ , pt ℕₛ (lift k) ⟩)
               (modulus (pt Γ γ) (pt ℕₛ (lift m)) (pt ℕₛ (lift k))))

  lim : discrete Γ ⇒ ℝₛ
  lim = record { to = λ γ → B.limit (xs γ) (reg γ) ; cong = λ { ≡.refl → B.≃-refl {B.limit (xs _) (reg _)} } }

  converges : ∀ {Δ} (g : Δ ⇒ discrete Γ) (n : Δ ⇒ ℕₛ) →
              S.Within orderedField (inv n) ((x ∘ (Cover.cover (discreteCover Γ) ⁂ id)) ∘ ⟨ g , n ⟩) (lim ∘ g)
  converges {Δ} g n = ⇒within {Δ} {inv n} {(x ∘ (Cover.cover (discreteCover Γ) ⁂ id)) ∘ ⟨ g , n ⟩} {lim ∘ g} λ δ →
    dist-at {xs (g ⟨$⟩ δ) (lower (n ⟨$⟩ δ))} {((x ∘ (Cover.cover (discreteCover Γ) ⁂ id)) ∘ ⟨ g , n ⟩) ⟨$⟩ δ}
            {B.limit (xs (g ⟨$⟩ δ)) (reg (g ⟨$⟩ δ))} {(lim ∘ g) ⟨$⟩ δ}
            {B.fromℚ 1/[1+ lower (n ⟨$⟩ δ) ]} {inv n ⟨$⟩ δ}
      ≡.refl ≡.refl (B.≃-sym {inv n ⟨$⟩ δ} {B.fromℚ 1/[1+ lower (n ⟨$⟩ δ) ]} (inv-at n δ))
      (B.limit-bound (xs (g ⟨$⟩ δ)) (reg (g ⟨$⟩ δ)) (lower (n ⟨$⟩ δ)))

isCauchyComplete : S.IsCauchyComplete orderedField
isCauchyComplete = record { limit = λ {Γ} x r →
  discreteCover Γ ▸ (Complete.lim x r , record { converges = Complete.converges x r }) }

------------------------------------------------------------------------
-- Rational approximation

-- Bounds on distances between constants, at variables.
private
  dist-ℚ : ∀ a b → B.∣ B.fromℚ a B.- B.fromℚ b ∣ B.≃ B.fromℚ ℚ.∣ a ℚ.- b ∣
  dist-ℚ a b = B.pointwise-≃ {B.∣ B.fromℚ a B.- B.fromℚ b ∣} {B.fromℚ ℚ.∣ a ℚ.- b ∣} λ _ → ≡.refl

  -- u, v are within e when they are (equal to) terms of a regular
  -- sequence and e is (equal to) the modulus.
  dist-resp : ∀ {u u′ v v′ e e′} → u B.≃ u′ → v B.≃ v′ → e B.≃ e′ →
              B.∣ u′ B.- v′ ∣ B.≤ e′ → B.∣ u B.- v ∣ B.≤ e
  dist-resp {u} {u′} {v} {v′} {e} {e′} uu vv ee h =
    B.≤-respˡ-≃ {B.∣ u′ B.- v′ ∣} {B.∣ u B.- v ∣} {e}
      (B.∣-∣-cong {u′ B.- v′} {u B.- v}
        (B.+-cong {u′} {u} {B.- v′} {B.- v} (B.≃-sym {u} {u′} uu) (B.-‿cong {v′} {v} (B.≃-sym {v} {v′} vv))))
      (B.≤-respʳ-≃ {B.∣ u′ B.- v′ ∣} {e′} {e} (B.≃-sym {e} {e′} ee) h)

  reg-at : ∀ {u v e} (y : B.ℝ) m k → u B.≃ B.fromℚ (y B.[ m ]) → v B.≃ B.fromℚ (y B.[ k ]) →
           e B.≃ B.fromℚ (1/[1+ m ] ℚ.+ 1/[1+ k ]) → B.∣ u B.- v ∣ B.≤ e
  reg-at {u} {v} {e} y m k uu vv ee =
    dist-resp {u} {B.fromℚ (y B.[ m ])} {v} {B.fromℚ (y B.[ k ])} {e} {B.fromℚ (1/[1+ m ] ℚ.+ 1/[1+ k ])} uu vv ee
      (B.≤-respˡ-≃ {B.fromℚ ℚ.∣ y B.[ m ] ℚ.- y B.[ k ] ∣} {B.∣ B.fromℚ (y B.[ m ]) B.- B.fromℚ (y B.[ k ]) ∣}
                   {B.fromℚ (1/[1+ m ] ℚ.+ 1/[1+ k ])}
        (B.≃-sym {B.∣ B.fromℚ (y B.[ m ]) B.- B.fromℚ (y B.[ k ]) ∣} {B.fromℚ ℚ.∣ y B.[ m ] ℚ.- y B.[ k ] ∣}
          (dist-ℚ (y B.[ m ]) (y B.[ k ])))
        (B.fromℚ-mono-≤ (B.regular y m k)))

  lim-at : ∀ {u e} (y : B.ℝ) k → u B.≃ B.fromℚ (y B.[ k ]) → e B.≃ B.fromℚ 1/[1+ k ] → B.∣ u B.- y ∣ B.≤ e
  lim-at {u} {e} y k uu ee =
    dist-resp {u} {B.fromℚ (y B.[ k ])} {y} {y} {e} {B.fromℚ 1/[1+ k ]} uu (B.≃-refl {y}) ee
      (B.dist-sym {y} {B.fromℚ (y B.[ k ])} {1/[1+ k ]} (B.approx y k))

  -- (A − B)·C for rational constants, by a ℚ equation.
  combine : ∀ A B′ C p → (A ℚ.- B′) ℚ.* C ≡.≡ p →
            (B.fromℚ A B.- B.fromℚ B′) B.* B.fromℚ C B.≃ B.fromℚ p
  combine A B′ C p eq = begin
    (B.fromℚ A B.- B.fromℚ B′) B.* B.fromℚ C
                                       ≈⟨ B.*-cong {B.fromℚ A B.- B.fromℚ B′} {B.fromℚ (A ℚ.- B′)} {B.fromℚ C} {B.fromℚ C}
                                            (B.pointwise-≃ {B.fromℚ A B.- B.fromℚ B′} {B.fromℚ (A ℚ.- B′)} λ _ → ≡.refl)
                                            (B.≃-refl {B.fromℚ C}) ⟩
    B.fromℚ (A ℚ.- B′) B.* B.fromℚ C   ≈⟨ B.≃-sym {B.fromℚ ((A ℚ.- B′) ℚ.* C)} {B.fromℚ (A ℚ.- B′) B.* B.fromℚ C}
                                            (B.fromℚ-*-homo (A ℚ.- B′) C) ⟩
    B.fromℚ ((A ℚ.- B′) ℚ.* C)         ≈⟨ B.pointwise-≃ {B.fromℚ ((A ℚ.- B′) ℚ.* C)} {B.fromℚ p} (λ _ → eq) ⟩
    B.fromℚ p                          ∎
    where open SetoidReasoning B.≃-setoid

-- A ring map f : R ⇒ ℝ, at an element. Generic in R, its inverses and
-- f: at the rationals object, conversion would unfold their
-- constructions (reduced fractions) and exhaust the heap. The inverses
-- come from an IsRationals record, not a PositivesInvertible: that is a
-- definition, and comparing this module's copy of it with the one in
-- Rationals unfolds both to the concrete ring operations (heap).
module Eval (R : CommutativeRing) (isR : IsRationals R) (f : CommutativeRing⇒ R ℝᴿ) where
  module R = CommutativeRing R

  pi : PositivesInvertible R
  pi = IsRationals.invertible isR

  E : R.Carrier ⇒ ℝₛ
  E = arr f

  nat-pt : ∀ {Δ} (n : Δ ⇒ ℕₛ) δ → (E ∘ (fromℕᴿ R ∘ n)) ⟨$⟩ δ B.≃ B.fromℚ (ℕ→ℚ (lower (n ⟨$⟩ δ)))
  nat-pt n δ = B.≃-trans {(E ∘ (fromℕᴿ R ∘ n)) ⟨$⟩ δ} {fromℕᴿ ℝᴿ ⟨$⟩ (n ⟨$⟩ δ)}
                         {B.fromℚ (ℕ→ℚ (lower (n ⟨$⟩ δ)))}
    (fromℕᴿ-natural f {n ⟨$⟩ δ}) (fromℕ-pt (lower (n ⟨$⟩ δ)))

  recip-pt : ∀ {Δ} (n : Δ ⇒ ℕₛ) δ → (E ∘ (proj₁ pi ∘ n)) ⟨$⟩ δ B.≃ B.fromℚ 1/[1+ lower (n ⟨$⟩ δ) ]
  recip-pt n δ = inv-pt (proj₁ P) (proj₂ P) (lower (n ⟨$⟩ δ))
    where P = PositivesInvertible-⇒ f pi

  -- The remaining lemmas take the values in ℝ as variables u, v: with
  -- (E ∘ a) ⟨$⟩ δ in their place, checking a use of them under B.+ / B.-
  -- unfolds those (R.- b elaborates differently as an argument).
  tr : ∀ {Δ} (x y : Δ ⇒ R.Carrier) → x ≡.≡ y → ∀ δ w → (E ∘ y) ⟨$⟩ δ B.≃ w → (E ∘ x) ⟨$⟩ δ B.≃ w
  tr x .x ≡.refl δ w h = h

  neg-pt : ∀ {Δ} (b : Δ ⇒ R.Carrier) δ v → (E ∘ b) ⟨$⟩ δ B.≃ v → (E ∘ (R.- b)) ⟨$⟩ δ B.≃ B.- v
  neg-pt b δ v bv =
    B.≃-trans {(E ∘ (R.- b)) ⟨$⟩ δ} {(- (E ∘ b)) ⟨$⟩ δ} {B.- v} (arr-neg f b {δ})
      (B.≃-trans {(- (E ∘ b)) ⟨$⟩ δ} {B.- ((E ∘ b) ⟨$⟩ δ)} {B.- v}
        (negate-≈ B.+-*-commutativeRing ((E ∘ b) ⟨$⟩ δ)) (B.-‿cong {(E ∘ b) ⟨$⟩ δ} {v} bv))

  add-pt : ∀ {Δ} (a c : Δ ⇒ R.Carrier) δ u w → (E ∘ a) ⟨$⟩ δ B.≃ u → (E ∘ c) ⟨$⟩ δ B.≃ w →
           (E ∘ (a R.+ c)) ⟨$⟩ δ B.≃ u B.+ w
  add-pt a c δ u w au cw =
    B.≃-trans {(E ∘ (a R.+ c)) ⟨$⟩ δ} {(E ∘ a + E ∘ c) ⟨$⟩ δ} {u B.+ w} (arr-+ f a c {δ})
      (B.≃-trans {(E ∘ a + E ∘ c) ⟨$⟩ δ} {((E ∘ a) ⟨$⟩ δ) B.+ ((E ∘ c) ⟨$⟩ δ)} {u B.+ w}
        (+-pt (E ∘ a) (E ∘ c) δ) (B.+-cong {(E ∘ a) ⟨$⟩ δ} {u} {(E ∘ c) ⟨$⟩ δ} {w} au cw))

  sub-pt : ∀ {Δ} (a b : Δ ⇒ R.Carrier) δ u v → (E ∘ a) ⟨$⟩ δ B.≃ u → (E ∘ b) ⟨$⟩ δ B.≃ v →
           (E ∘ (a R.- b)) ⟨$⟩ δ B.≃ u B.- v
  sub-pt a b δ u v au bv = tr (a R.- b) (a R.+ (R.- b)) ≡.refl δ (u B.- v)
    (add-pt a (R.- b) δ u (B.- v) au (neg-pt b δ v bv))

  mul-pt : ∀ {Δ} (a b : Δ ⇒ R.Carrier) δ u v → (E ∘ a) ⟨$⟩ δ B.≃ u → (E ∘ b) ⟨$⟩ δ B.≃ v →
           (E ∘ (a R.· b)) ⟨$⟩ δ B.≃ u B.* v
  mul-pt a b δ u v au bv =
    B.≃-trans {(E ∘ (a R.· b)) ⟨$⟩ δ} {(E ∘ a · E ∘ b) ⟨$⟩ δ} {u B.* v} (arr-· f a b {δ})
      (B.≃-trans {(E ∘ a · E ∘ b) ⟨$⟩ δ} {((E ∘ a) ⟨$⟩ δ) B.* ((E ∘ b) ⟨$⟩ δ)} {u B.* v}
        (·-pt (E ∘ a) (E ∘ b) δ) (B.*-cong {(E ∘ a) ⟨$⟩ δ} {u} {(E ∘ b) ⟨$⟩ δ} {v} au bv))

  ----------------------------------------------------------------------
  -- x is the limit of its own terms, named in R.

  module Approx {Γ : Obj} (x : Γ ⇒ ℝₛ) where
    -- a natural number computed from the term (x γ)ₙ
    natₛ : (ℚ.ℚ → ℕ) → discrete Γ ×ᶜ ℕₛ ⇒ ℕₛ
    natₛ h = record
      { to   = λ p → lift (h ((x ⟨$⟩ proj₁ p) B.[ lower (proj₂ p) ]))
      ; cong = λ { (≡.refl , ≡.refl) → ≡.refl } }

    posN negN rec q : discrete Γ ×ᶜ ℕₛ ⇒ R.Carrier
    posN = fromℕᴿ R ∘ natₛ numPos
    negN = fromℕᴿ R ∘ natₛ numNeg
    rec  = proj₁ pi ∘ natₛ den
    q    = (posN R.- negN) R.· rec

    E-pt : ∀ p → (E ∘ q) ⟨$⟩ p B.≃ B.fromℚ ((x ⟨$⟩ proj₁ p) B.[ lower (proj₂ p) ])
    E-pt p =
      B.≃-trans {(E ∘ q) ⟨$⟩ p} {(B.fromℚ A B.- B.fromℚ B′) B.* B.fromℚ C} {B.fromℚ r}
        (tr q ((posN R.- negN) R.· rec) ≡.refl p ((B.fromℚ A B.- B.fromℚ B′) B.* B.fromℚ C)
          (mul-pt (posN R.- negN) rec p (B.fromℚ A B.- B.fromℚ B′) (B.fromℚ C)
            (sub-pt posN negN p (B.fromℚ A) (B.fromℚ B′) (nat-pt (natₛ numPos) p) (nat-pt (natₛ numNeg) p))
            (recip-pt (natₛ den) p)))
        (combine A B′ C r (represent r))
      where
      r : ℚ.ℚ
      r = (x ⟨$⟩ proj₁ p) B.[ lower (proj₂ p) ]
      A B′ C : ℚ.ℚ
      A  = ℕ→ℚ (numPos r)
      B′ = ℕ→ℚ (numNeg r)
      C  = 1/[1+ den r ]

    isRegular : S.IsRegular orderedField (E ∘ q)
    isRegular = record { modulus = λ {Δ} g m k →
      ⇒within {Δ} {inv m + inv k} {(E ∘ q) ∘ ⟨ g , m ⟩} {(E ∘ q) ∘ ⟨ g , k ⟩} λ δ →
        reg-at {((E ∘ q) ∘ ⟨ g , m ⟩) ⟨$⟩ δ} {((E ∘ q) ∘ ⟨ g , k ⟩) ⟨$⟩ δ} {(inv m + inv k) ⟨$⟩ δ}
          (x ⟨$⟩ (g ⟨$⟩ δ)) (lower (m ⟨$⟩ δ)) (lower (k ⟨$⟩ δ))
          (E-pt (g ⟨$⟩ δ , m ⟨$⟩ δ)) (E-pt (g ⟨$⟩ δ , k ⟨$⟩ δ)) (inv+inv-at m k δ) }

    isLimit : S.IsLimit orderedField (E ∘ q) (x ∘ Cover.cover (discreteCover Γ))
    isLimit = record { converges = λ {Δ} g n →
      ⇒within {Δ} {inv n} {(E ∘ q) ∘ ⟨ g , n ⟩} {(x ∘ Cover.cover (discreteCover Γ)) ∘ g} λ δ →
        lim-at {((E ∘ q) ∘ ⟨ g , n ⟩) ⟨$⟩ δ} {inv n ⟨$⟩ δ}
          (((x ∘ Cover.cover (discreteCover Γ)) ∘ g) ⟨$⟩ δ) (lower (n ⟨$⟩ δ))
          (E-pt (g ⟨$⟩ δ , n ⟨$⟩ δ)) (inv-at n δ) }

------------------------------------------------------------------------
-- The bundle

private
  module EQ = Eval Q.ℚ-ring Q.isRationals (S.embed Q.isRationals orderedField)


isRationallyApproximable : S.IsRationallyApproximable Q.isRationals orderedField
isRationallyApproximable = record { approximate = λ {Γ} x →
  discreteCover Γ ▸ (EQ.Approx.q x , EQ.Approx.isRegular x , EQ.Approx.isLimit x) }

cauchyReals : S.CauchyReals Q.isRationals
cauchyReals = record
  { orderedField             = orderedField
  ; isCauchyComplete         = isCauchyComplete
  ; isRationallyApproximable = isRationallyApproximable
  }
