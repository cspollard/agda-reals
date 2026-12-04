{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Limits of sequences in an ordered field object, with an arbitrary
-- rate of convergence (Bishop–Bridges, Constructive Analysis ch. 2.2;
-- Troelstra–van Dalen 5.4).
--
-- A sequence at stage Γ is x : Γ × N ⇒ F. It converges to l : Γ ⇒ F
-- when for every ε > 0 there is, locally, an index M from which on
-- every term is within ε of l:
--
--   Converges x l  :=  ∀ g ε. 0 < ε → ∃ M. ∀ j. |x (M + j) − l| ≤ ε
--
-- read by Kripke–Joyal (∃ on a cover, ∀ at all later stages). "n ≥ M"
-- is written n = M + j, so no order on N is needed. M is a local
-- element, not a function of ε: rates are not chosen (no countable
-- choice). IsLimit (Specification) is the special case with the rate
-- 1/(n+1); see Reals.Analysis.Bridge for the comparison.
--
-- Here: tails and their laws, uniqueness of limits, constants,
-- restriction along stages, sums and negation. Products are in
-- Reals.Analysis.Products, inverses in Reals.Analysis.Inverses.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Reals.Analysis.Limits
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
open import Categories.Object.OrderedField.Properties regular extensive using (<⇒0<-; dense)
open import Reals.Specification regular extensive pnno using (Within)
open import Reals.Analysis.Within regular extensive pnno F
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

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

  -- ε split as d + (ε − d)
  split : ∀ (d ε : Δ ⇒ Carrier) → d + (ε - d) ≈ ε
  split {Δ} d ε = solve 2 (λ d ε → d :+ (ε :- d) := ε) refl d ε
    where open RS Δ

  split-∘ : ∀ (d ε : Δ ⇒ Carrier) (k : E ⇒ Δ) {D} (h : D ⇒ E) →
            (d ∘ k) ∘ h + ((ε - d) ∘ k) ∘ h ≈ (ε ∘ k) ∘ h
  split-∘ {E = E} d ε k {D} h =
    H.+-cong D assoc assoc ○ ⟺ (∘-+ d (ε - d) (k ∘ h)) ○ (split d ε ⟩∘⟨refl) ○ sym-assoc

  pos∘ : ∀ {x : Γ ⇒ Carrier} (k : Δ ⇒ Γ) → 0# < x → 0# < x ∘ k
  pos∘ k p = <-resp-≈ (∘-0 k) refl (<-stable k p)

------------------------------------------------------------------------
-- Tails

-- From the index M on, x (at stage g) is within ε of l.
record Tail {Γ E} (x : Γ ×ᶜ N ⇒ Carrier) (l : Γ ⇒ Carrier)
            (g : E ⇒ Γ) (ε : E ⇒ Carrier) (M : E ⇒ N) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkTail
  field
    tail : ∀ {D} (h : D ⇒ E) (j : D ⇒ N) →
           W (ε ∘ h) (x ∘ ⟨ g ∘ h , M ∘ h ℕ.+ j ⟩) (l ∘ g ∘ h)

open Tail public

module _ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} {g : E ⇒ Γ} {ε : E ⇒ Carrier} {M : E ⇒ N} where

  tail-at : Tail x l g ε M → (j : E ⇒ N) → W ε (x ∘ ⟨ g , M ℕ.+ j ⟩) (l ∘ g)
  tail-at t j = within-resp identityʳ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ (ℕ.+-cong identityʳ refl))
                  (refl⟩∘⟨ identityʳ) (tail t id j)

  tail-stable : Tail x l g ε M → ∀ {E′} (k : E′ ⇒ E) → Tail x l (g ∘ k) (ε ∘ k) (M ∘ k)
  tail-stable t k = mkTail λ h j →
    within-resp sym-assoc (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc (ℕ.+-cong sym-assoc refl)) (refl⟩∘⟨ sym-assoc)
      (tail t (k ∘ h) j)

  tail-shift : Tail x l g ε M → (i : E ⇒ N) → Tail x l g ε (M ℕ.+ i)
  tail-shift t i = mkTail λ h j →
    within-resp refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.+-assoc _ _ _) ○ ℕ.+-cong (⟺ (ℕ.∘-+ M i h)) refl)) refl
      (tail t h (i ∘ h ℕ.+ j))

  tail-resp : ∀ {g′ ε′ M′} → g ≈ g′ → ε ≈ ε′ → M ≈ M′ → Tail x l g ε M → Tail x l g′ ε′ M′
  tail-resp pg pε pM t = mkTail λ h j →
    within-resp (pε ⟩∘⟨refl) (refl⟩∘⟨ ⟨⟩-cong₂ (pg ⟩∘⟨refl) (ℕ.+-cong (pM ⟩∘⟨refl) refl))
      (refl⟩∘⟨ (pg ⟩∘⟨refl)) (tail t h j)

  tail-mono : ∀ {δ} → ε ≤ δ → Tail x l g ε M → Tail x l g δ M
  tail-mono p t = mkTail λ h j → within-mono (≤-stable h p) (tail t h j)

------------------------------------------------------------------------
-- Convergence

Converges : (x : Γ ×ᶜ N ⇒ Carrier) (l : Γ ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
Converges {Γ} x l = ∀ {Δ} (g : Δ ⇒ Γ) (ε : Δ ⇒ Carrier) → 0# < ε →
                    Locally (λ k → Σ[ M ∈ _ ⇒ N ] Tail x l (g ∘ k) (ε ∘ k) M)

-- Two convergent sequences, with a common index.
converges-pair : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} {l m : Γ ⇒ Carrier} → Converges x l → Converges y m →
                 (g : Δ ⇒ Γ) (ε δ : Δ ⇒ Carrier) → 0# < ε → 0# < δ →
                 Locally (λ k → Σ[ M ∈ _ ⇒ N ] (Tail x l (g ∘ k) (ε ∘ k) M × Tail y m (g ∘ k) (δ ∘ k) M))
converges-pair {x = x} {y} {l} {m} cx cy g ε δ p q = cx g ε p >>=ᴸ λ k₁ (M₁ , t₁) →
  mapᴸ (λ k₂ (M₂ , t₂) → M₁ ∘ k₂ ℕ.+ M₂
       , tail-resp assoc assoc refl (tail-shift (tail-stable t₁ k₂) M₂)
       , tail-resp assoc assoc (ℕ.+-comm _ _) (tail-shift t₂ (M₁ ∘ k₂)))
    (cy (g ∘ k₁) (δ ∘ k₁) (pos∘ k₁ q))

------------------------------------------------------------------------
-- Uniqueness

limit-unique : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l l′ : Γ ⇒ Carrier} → Converges x l → Converges x l′ → l ≈ l′
limit-unique {Γ} {x} {l} {l′} cl cl′ = within-all λ g ε p →
  let (d , 0<d , d<ε) = dense F p
  in mapᴸ (λ k (M , t , t′) → within-resp (⟺ (∘-+ d (ε - d) k) ○ (split d ε ⟩∘⟨refl)) refl refl
                                 (within-trans (within-sym (tail-at t ℕ.zero)) (tail-at t′ ℕ.zero)))
          (converges-pair cl cl′ g d (ε - d) 0<d (<⇒0<- F d<ε))

------------------------------------------------------------------------
-- Congruence, restriction, constants

limit-resp : ∀ {x x′ : Γ ×ᶜ N ⇒ Carrier} {l l′ : Γ ⇒ Carrier} → x ≈ x′ → l ≈ l′ →
             Converges x l → Converges x′ l′
limit-resp px pl cx g ε p = mapᴸ (λ k (M , t) → M , mkTail λ h j →
  within-resp refl (px ⟩∘⟨refl) (pl ⟩∘⟨refl) (tail t h j)) (cx g ε p)

limit-stable : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} (f : Δ ⇒ Γ) →
               Converges x l → Converges (x ∘ (f ⁂ id)) (l ∘ f)
limit-stable {x = x} {l} f cx g ε p = mapᴸ (λ k (M , t) → M , mkTail λ h j →
  within-resp refl (⟺ (assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ Eq identityˡ)))) (⟺ (assoc ○ (refl⟩∘⟨ Eq)))
    (tail t h j))
  (cx (f ∘ g) ε p)
  where
  Eq : ∀ {A B} {k : A ⇒ _} {h : B ⇒ A} → f ∘ ((g ∘ k) ∘ h) ≈ ((f ∘ g) ∘ k) ∘ h
  Eq = sym-assoc ○ (sym-assoc ⟩∘⟨refl)

-- A constant sequence converges to its value.
limit-const : ∀ (l : Γ ⇒ Carrier) → Converges (l ∘ π₁) l
limit-const l g ε p = pureᴸ (ℕ.zero , mkTail λ h j →
  within-resp refl (⟺ (assoc ○ (refl⟩∘⟨ project₁))) refl (within-refl (<⇒≤ (pos∘ h (pos∘ id p)))))

------------------------------------------------------------------------
-- Sums and negation

limit-neg : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} → Converges x l → Converges (- x) (- l)
limit-neg {x = x} {l} cx g ε p = mapᴸ (λ k (M , t) → M , mkTail λ h j →
  within-resp refl (⟺ (∘-- x _)) (⟺ (∘-- l _)) (within-neg (tail t h j))) (cx g ε p)

limit-+ : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} {l m : Γ ⇒ Carrier} → Converges x l → Converges y m →
          Converges (x + y) (l + m)
limit-+ {x = x} {y} {l} {m} cx cy g ε p =
  let (d , 0<d , d<ε) = dense F p
  in mapᴸ (λ k (M , t , u) → M , mkTail λ h j →
          within-resp (split-∘ d ε k h) (⟺ (∘-+ x y _)) (⟺ (∘-+ l m _))
            (within-+ (tail t h j) (tail u h j)))
        (converges-pair cx cy g d (ε - d) 0<d (<⇒0<- F d<ε))

limit-− : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} {l m : Γ ⇒ Carrier} → Converges x l → Converges y m →
          Converges (x - y) (l - m)
limit-− cx cy = limit-+ cx (limit-neg cy)
