{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product, quotient and chain rules of Data.Real.Abstract.Derivative.Rules
-- without bound hypotheses.  On [ l , u ] with l < u in an Archimedean
-- field every bound that those rules ask for is derived from the
-- differentiability of the functions involved
-- (Data.Real.Abstract.Derivative.Theorems):
--
--   derivative-*′   (f * g)′ = f′ * g + f * g′     bounds of f, g, f′, g′
--   derivative-/′   h = f / g by specification,    bounds of h, h′, g′;
--                   only  1/[1+ K ] ≤ ∣ g ∣  (g bounded away from 0) is assumed
--   derivative-∘′   (g ∘ f)′ = (g′ ∘ f) * f′       bounds of f′ and g′; needs c < d
--
-- The bound of h follows from  h g = f  and  1/[1+ K ] ≤ ∣ g ∣ ,  that of h′ from
-- h′ g² = f′ g - f g′  (the lemma  div-bound  of Theorems, twice).
-- The statements with explicit bounds stay in Rules: they are cheaper when the
-- bounds are at hand.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Derivative.BoundFree
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Rules F L
open import Data.Real.Abstract.Derivative.Theorems F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

module _ (arch : IsArchimedean) {l u : A} (l<u : l < u) where

  derivative-*′ : ∀ {f f′ g g′} → IsDerivative l u f f′ → IsDerivative l u g g′ →
                  IsDerivative l u (λ x → f x * g x) (λ x → (f′ x * g x) + (f x * g′ x))
  derivative-*′ Df Dg =
    derivative-* (proj₁ bf) (proj₁ bg) (proj₁ bf′) (proj₁ bg′)
      (proj₂ bf) (proj₂ bg) (proj₂ bf′) (proj₂ bg′) Df Dg
    where
    bf  = derivative⇒bounded-f arch l<u Df
    bg  = derivative⇒bounded-f arch l<u Dg
    bf′ = derivative⇒bounded arch l<u Df
    bg′ = derivative⇒bounded arch l<u Dg

  derivative-/′ : ∀ {f f′ g g′ h h′} K →
                  (∀ x → x ∈[ l , u ] → 1/[1+ K ] ≤ ∣ g x ∣) →
                  (∀ x → x ∈[ l , u ] → (h x * g x) ≈ f x) →
                  (∀ x → x ∈[ l , u ] → (h′ x * (g x * g x)) ≈ ((f′ x * g x) - (f x * g′ x))) →
                  IsDerivative l u f f′ → IsDerivative l u g g′ → IsDerivative l u h h′
  derivative-/′ {f} {f′} {g} {g′} {h} {h′} K lb hspec h′spec Df Dg =
    derivative-/ K Kh Kh′ (proj₁ bg′) lb bh bh′ (proj₂ bg′) hspec h′spec Df Dg
    where
    bf  = derivative⇒bounded-f arch l<u Df
    bg  = derivative⇒bounded-f arch l<u Dg
    bf′ = derivative⇒bounded arch l<u Df
    bg′ = derivative⇒bounded arch l<u Dg

    Kf Kg Kf′ Kg′ : ℕ
    Kf  = proj₁ bf
    Kg  = proj₁ bg
    Kf′ = proj₁ bf′
    Kg′ = proj₁ bg′

    -- ∣ h ∣ ∣ g ∣ = ∣ f ∣ ≤ Kf
    hb : ∀ {x} → x ∈[ l , u ] → ∣ h x ∣ ≤ (fromℕ (suc K) * fromℕ Kf)
    hb {x} x∈ = div-bound {∣ h x ∣} {∣ g x ∣} {fromℕ Kf} {K} (0≤∣x∣ (h x)) (lb x x∈)
                (≤-trans {∣ h x ∣ * ∣ g x ∣} {∣ f x ∣} {fromℕ Kf}
                   (≤-reflexive (trans (sym (∣x*y∣≈∣x∣*∣y∣ (h x) (g x))) (∣∣-cong (hspec x x∈))))
                   (proj₂ bf x x∈))

    Kh : ℕ
    Kh = suc K ℕ.* Kf

    bh : ∀ x → x ∈[ l , u ] → ∣ h x ∣ ≤ fromℕ Kh
    bh x x∈ = ≤-respʳ-≈ (sym (fromℕ-* (suc K) Kf)) (hb x∈)

    -- ∣ f′ g - f g′ ∣ ≤ Kf′ Kg + Kf Kg′
    B : ℕ
    B = (Kf′ ℕ.* Kg) ℕ.+ (Kf ℕ.* Kg′)

    num : ∀ {x} → x ∈[ l , u ] → ∣ (f′ x * g x) - (f x * g′ x) ∣ ≤ fromℕ B
    num {x} x∈ = ≤-respʳ-≈ (sym (trans (fromℕ-+ (Kf′ ℕ.* Kg) (Kf ℕ.* Kg′))
                                     (+-cong (fromℕ-* Kf′ Kg) (fromℕ-* Kf Kg′))))
                 (∣-∣≤ (∣*∣≤ (proj₂ bf′ x x∈) (proj₂ bg x x∈)) (∣*∣≤ (proj₂ bf x x∈) (proj₂ bg′ x x∈)))

    -- (∣ h′ ∣ ∣ g ∣) ∣ g ∣ ≤ B
    h2 : ∀ {x} → x ∈[ l , u ] → ((∣ h′ x ∣ * ∣ g x ∣) * ∣ g x ∣) ≤ fromℕ B
    h2 {x} x∈ = ≤-trans {(∣ h′ x ∣ * ∣ g x ∣) * ∣ g x ∣} {∣ (f′ x * g x) - (f x * g′ x) ∣} {fromℕ B}
                (≤-reflexive e) (num x∈)
      where
      e : ((∣ h′ x ∣ * ∣ g x ∣) * ∣ g x ∣) ≈ ∣ (f′ x * g x) - (f x * g′ x) ∣
      e = trans (*-assoc (∣ h′ x ∣) (∣ g x ∣) (∣ g x ∣))
            (trans (sym (trans (∣x*y∣≈∣x∣*∣y∣ (h′ x) (g x * g x)) (*-cong refl (∣x*y∣≈∣x∣*∣y∣ (g x) (g x)))))
                   (∣∣-cong (h′spec x x∈)))

    h1 : ∀ {x} → x ∈[ l , u ] → (∣ h′ x ∣ * ∣ g x ∣) ≤ (fromℕ (suc K) * fromℕ B)
    h1 {x} x∈ = div-bound {∣ h′ x ∣ * ∣ g x ∣} {∣ g x ∣} {fromℕ B} {K} (0≤*0≤ (0≤∣x∣ (h′ x)) (0≤∣x∣ (g x))) (lb x x∈) (h2 x∈)

    h0 : ∀ {x} → x ∈[ l , u ] → ∣ h′ x ∣ ≤ (fromℕ (suc K) * (fromℕ (suc K) * fromℕ B))
    h0 {x} x∈ = div-bound {∣ h′ x ∣} {∣ g x ∣} {fromℕ (suc K) * fromℕ B} {K} (0≤∣x∣ (h′ x)) (lb x x∈) (h1 x∈)

    Kh′ : ℕ
    Kh′ = suc K ℕ.* (suc K ℕ.* B)

    bh′ : ∀ x → x ∈[ l , u ] → ∣ h′ x ∣ ≤ fromℕ Kh′
    bh′ x x∈ = ≤-respʳ-≈ (sym (trans (fromℕ-* (suc K) (suc K ℕ.* B)) (*-cong refl (fromℕ-* (suc K) B)))) (h0 x∈)

module _ (arch : IsArchimedean) {l u c d : A} (l<u : l < u) (c<d : c < d) where

  derivative-∘′ : ∀ {f f′ g g′} → (∀ x → x ∈[ l , u ] → f x ∈[ c , d ]) →
                  IsDerivative l u f f′ → IsDerivative c d g g′ →
                  IsDerivative l u (λ x → g (f x)) (λ x → g′ (f x) * f′ x)
  derivative-∘′ maps Df Dg =
    derivative-∘ (proj₁ (derivative⇒bounded arch l<u Df)) (proj₁ (derivative⇒bounded arch c<d Dg))
      maps (proj₂ (derivative⇒bounded arch l<u Df)) (proj₂ (derivative⇒bounded arch c<d Dg)) Df Dg
