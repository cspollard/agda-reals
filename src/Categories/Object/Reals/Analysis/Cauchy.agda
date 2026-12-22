{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cauchy sequences with a modulus (Bishop–Bridges, Constructive
-- Analysis 2.2; Troelstra–van Dalen 5.4.2).
--
-- The modulus μ : Γ × N ⇒ N is a morphism, so it is a given rate, not a
-- chosen one (no countable choice):
--
--   CauchyModulus x μ  :=  ∀ k i j. |x (μ k + i) − x (μ k + j)| ≤ 1/(k+1)
--
-- The subsequence k ↦ x (μ k) is regular (compare both with
-- x (μ m + μ n)), so in a Cauchy-complete field it has a limit l, and
-- then x converges to l with the rate
--
--   LimitRate x l μ    :=  ∀ k i. |x (μ k + i) − l| ≤ 2/(k+1).
--
-- In an Archimedean field a rate gives ε–N convergence (rate⇒converges).
-- Together: a Cauchy sequence converges locally (cauchy-converges).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Analysis.Cauchy
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-<-<; <+1; ·-monoʳ-<; pos-cancel; 0<-⇒<; <⇒0<-; 0<1′)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-suc)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsRegular; IsLimit; IsCauchyComplete; IsArchimedean; fromℕ-suc-pos; positivesInvertible)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ E : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F

  ⁂-pt : ∀ {A B C} (k : A ⇒ B) (g : C ⇒ A) (n : C ⇒ N) → (k ⁂ id) ∘ ⟨ g , n ⟩ ≈ ⟨ k ∘ g , n ⟩
  ⁂-pt k g n = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

------------------------------------------------------------------------
-- Definitions

record CauchyModulus {Γ} (x : Γ ×ᶜ N ⇒ Carrier) (μ : Γ ×ᶜ N ⇒ N) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkCauchy
  field
    cauchy : ∀ {Δ} (g : Δ ⇒ Γ) (k i j : Δ ⇒ N) →
             W 1/[1+ k ] (x ∘ ⟨ g , μ ∘ ⟨ g , k ⟩ ℕ.+ i ⟩) (x ∘ ⟨ g , μ ∘ ⟨ g , k ⟩ ℕ.+ j ⟩)

record LimitRate {Γ} (x : Γ ×ᶜ N ⇒ Carrier) (l : Γ ⇒ Carrier) (μ : Γ ×ᶜ N ⇒ N) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkRate
  field
    rate : ∀ {Δ} (g : Δ ⇒ Γ) (k i : Δ ⇒ N) → W 2/[1+ k ] (x ∘ ⟨ g , μ ∘ ⟨ g , k ⟩ ℕ.+ i ⟩) (l ∘ g)

open CauchyModulus public
open LimitRate public

------------------------------------------------------------------------
-- The subsequence x ∘ μ is regular

subsequence : ∀ (x : Γ ×ᶜ N ⇒ Carrier) (μ : Γ ×ᶜ N ⇒ N) → Γ ×ᶜ N ⇒ Carrier
subsequence x μ = x ∘ ⟨ π₁ , μ ⟩

private
  sub-at : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
           subsequence x μ ∘ ⟨ g , n ⟩ ≈ x ∘ ⟨ g , μ ∘ ⟨ g , n ⟩ ℕ.+ ℕ.zero ⟩
  sub-at g n = assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (⟺ (ℕ.+-zeroʳ _))))

subsequence-regular : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} →
                      CauchyModulus x μ → IsRegular F (subsequence x μ)
subsequence-regular {x = x} {μ} c = record { modulus = λ g m n →
  within-resp refl (⟺ (sub-at g m)) (⟺ (sub-at g n))
    (within-trans (cauchy c g m ℕ.zero (μ ∘ ⟨ g , n ⟩))
      (within-sym (within-resp refl refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-comm _ _))
        (cauchy c g n ℕ.zero (μ ∘ ⟨ g , m ⟩))))) }

------------------------------------------------------------------------
-- In a Cauchy-complete field, x converges with the rate 2/(k+1)

cauchy-limit : IsCauchyComplete F → ∀ {x : Γ ×ᶜ N ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} →
               CauchyModulus x μ →
               Locally (λ k → Σ[ l ∈ _ ⇒ Carrier ] LimitRate (x ∘ (k ⁂ id)) l (μ ∘ (k ⁂ id)))
cauchy-limit {Γ} cc {x} {μ} c =
  mapᴸ (λ k (l , L) → l , mkRate λ g n i →
         within-resp refl (⟺ (at k g)) refl
           (within-trans (cauchy c (k ∘ g) n i ℕ.zero)
             (within-resp refl (assoc ○ (refl⟩∘⟨ ⁂-pt k g n) ○ sub-at (k ∘ g) n) refl
               (IsLimit.converges L g n))))
       (IsCauchyComplete.limit cc (subsequence x μ) (subsequence-regular c))
  where
  at : ∀ {A C} (k : A ⇒ Γ) (g : C ⇒ A) {n i : C ⇒ N} →
       (x ∘ (k ⁂ id)) ∘ ⟨ g , (μ ∘ (k ⁂ id)) ∘ ⟨ g , n ⟩ ℕ.+ i ⟩ ≈ x ∘ ⟨ k ∘ g , μ ∘ ⟨ k ∘ g , n ⟩ ℕ.+ i ⟩
  at k g = assoc ○ (refl⟩∘⟨ (⁂-pt k g _ ○ ⟨⟩-cong₂ refl (ℕ.+-cong (assoc ○ (refl⟩∘⟨ ⁂-pt k g _)) refl)))

------------------------------------------------------------------------
-- In an Archimedean field, 2/(n+1) is eventually below every ε > 0

small : IsArchimedean F → ∀ {ε : Γ ⇒ Carrier} → 0# < ε →
        Locally (λ k → Σ[ n ∈ _ ⇒ N ] 2/[1+ n ] ≤ ε ∘ k)
small {Γ} arch {ε} p =
  mapᴸ (λ k (n , t<n) → n , go k n t<n) (IsArchimedean.archimedean arch t)
  where
  inv = inverse (#-inr p)
  ρ = proj₁ inv
  t : Γ ⇒ Carrier
  t = (1# + 1#) · ρ
  go : ∀ {D} (k : D ⇒ Γ) (n : D ⇒ N) → t ∘ k < Spec.⌜_⌝ℕ F n → 2/[1+ n ] ≤ ε ∘ k
  go {D} k n t<n = <⇒≤ (0<-⇒< F (pos-cancel F 0<sn (<-resp-≈ refl eq lt)))
    where
    open RS D
    ε′ = ε ∘ k
    h = 1/[1+ n ]
    sn = ι ∘ ℕ.suc n
    0<sn : 0# < sn
    0<sn = fromℕ-suc-pos F n
    hs : sn · h ≈ 1#
    hs = inv-at n
    eρ : ε′ · (ρ ∘ k) ≈ 1#
    eρ = ⟺ (∘-· ε ρ k) ○ (proj₂ inv ⟩∘⟨refl) ○ ∘-1 k
    t<sn : t ∘ k < sn
    t<sn = <-trans t<n (<-resp-≈ refl (⟺ (fromℕᴿ-suc {commutativeRing} n)) (<+1 F _))
    -- ε′ (t ∘ k) < ε′ sn
    lt : 0# < ε′ · sn - ε′ · (t ∘ k)
    lt = <⇒0<- F (<-resp-≈ (H.*-comm D _ _) (H.*-comm D _ _) (·-monoʳ-< F (<-resp-≈ (∘-0 k) refl (<-stable k p)) t<sn))
    tk : t ∘ k ≈ (1# + 1#) · (ρ ∘ k)
    tk = ∘-· _ ρ k ○ H.*-congʳ D (∘-+ _ _ k ○ H.+-cong D (∘-1 k) (∘-1 k))
    eq : ε′ · sn - ε′ · (t ∘ k) ≈ (ε′ - 2/[1+ n ]) · sn
    eq = H.+-congˡ D (H.-‿cong D (H.*-congˡ D tk))
       ○ solve 4 (λ ε′ s h ρ → ε′ :* s :- ε′ :* ((con (+ 1) :+ con (+ 1)) :* ρ)
                    := ((ε′ :- (h :+ h)) :* s :+ (s :* h :+ s :* h)) :- ((con (+ 1) :+ con (+ 1)) :* (ε′ :* ρ)))
                 refl ε′ sn h (ρ ∘ k)
       ○ H.+-congˡ D (H.-‿cong D (H.*-congˡ D eρ ○ H.*-identityʳ D _))
       ○ H.+-congʳ D (H.+-congˡ D (H.+-cong D hs hs))
       ○ solve 1 (λ z → (z :+ (con (+ 1) :+ con (+ 1))) :- (con (+ 1) :+ con (+ 1)) := z) refl _

------------------------------------------------------------------------
-- A rate gives ε–N convergence

rate⇒converges : IsArchimedean F → ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} →
                 LimitRate x l μ → Converges x l
rate⇒converges {Γ} arch {x = x} {l} {μ} L {Δ} g ε p =
  mapᴸ (λ k (n , sm) → μ ∘ ⟨ g ∘ k , n ⟩ , mkTail λ h j →
         within-mono (≤-resp-≈ F (∘-+ _ _ h ○ H.+-cong _ assoc assoc) refl (≤-stable h sm))
           (within-resp refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (idx k n h) refl)) refl
              (rate L ((g ∘ k) ∘ h) (n ∘ h) j)))
       (small arch p)
  where
  idx : ∀ {P Q} (k : P ⇒ Δ) (n : P ⇒ N) (h : Q ⇒ P) → μ ∘ ⟨ (g ∘ k) ∘ h , n ∘ h ⟩ ≈ (μ ∘ ⟨ g ∘ k , n ⟩) ∘ h
  idx k n h = (refl⟩∘⟨ ⟺ ⟨⟩∘) ○ sym-assoc

-- Hence, in an Archimedean Cauchy-complete field, a sequence with a
-- Cauchy modulus converges (locally in the stage: the limit is found
-- on a cover).
cauchy-converges : IsCauchyComplete F → IsArchimedean F → ∀ {x : Γ ×ᶜ N ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} →
                   CauchyModulus x μ →
                   Locally (λ k → Σ[ l ∈ _ ⇒ Carrier ] Converges (x ∘ (k ⁂ id)) l)
cauchy-converges cc arch c = mapᴸ (λ k (l , L) → l , rate⇒converges arch L) (cauchy-limit cc c)
