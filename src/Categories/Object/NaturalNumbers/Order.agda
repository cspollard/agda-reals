{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Decidable equality and order on a PNNO in a regular extensive
-- category.
--
-- Tests are maps into 𝟚, defined by recursion: n is zero, m ≤ n iff
-- m ∸ n is zero, m = n iff (m ∸ n) + (n ∸ m) is zero. Their predicates
-- (pullbacks of trueₛ) are the relations, and are complemented: equality
-- of N is decidable internally. The equaliser of eq? and true is the
-- diagonal (≟-correct), so no quotient is needed for the normal forms of
-- Z and Q built on top.
--
-- Also: case analysis on zero / successor at the morphism level
-- (N-cases, by-cases₀), and basic order lemmas (<-resp-≈, <-asym,
-- 0<suc, n≤0⇒n≈0, +-cancelʳ-≤).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.NaturalNumbers.Order
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Function.Construct.Symmetry using (⇔-sym)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Distributive 𝒞 using (Distributive)
open import Categories.Category.Extensive.Properties.Distributive 𝒞
  using (Extensive×Cartesian⇒Distributive)
open import Categories.Morphism 𝒞 using (IsIso)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ; introʳ; elimʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive

cartesian : Cartesian
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno public
open import Categories.Object.Boolean regular extensive public

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; swap; _⁂_; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂;
         swap∘⟨⟩; η)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open Cocartesian (Extensive.cocartesian extensive)
  using (i₁; i₂; [_,_]; inject₁; inject₂; ∘[]; []-cong₂) renaming (_+_ to _⊕_)
open BinaryCover using (e₁; e₂)

open Induction (FinitelyComplete.equalizer (Regular.finitely-complete regular)) public

private
  variable
    Γ Δ A X : Obj

------------------------------------------------------------------------
-- Tests

isZero : N ⇒ 𝟚
isZero = rec {A = ⊤} true false ∘ ⟨ ! , id ⟩

le? lt? eq? : N ×ᶜ N ⇒ 𝟚
le? = isZero ∘ monus
lt? = le? ∘ (s ⁂ id)
eq? = isZero ∘ add ∘ ⟨ monus , monus ∘ swap ⟩

infix 5 _≤?_ _<?_ _≟_

_≤?_ _<?_ _≟_ : (x y : Γ ⇒ N) → Γ ⇒ 𝟚
x ≤? y = le? ∘ ⟨ x , y ⟩
x <? y = lt? ∘ ⟨ x , y ⟩
x ≟ y  = eq? ∘ ⟨ x , y ⟩

private
  isZero-elt : ∀ (n : Γ ⇒ N) → isZero ∘ n ≈ rec {A = ⊤} true false ∘ ⟨ ! , n ⟩
  isZero-elt n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ)

isZero-zero : isZero ∘ zero {Γ} ≈ true
isZero-zero = isZero-elt zero ○ rec-zero {f = true} {g = false} ! ○ ∘-true !

isZero-suc : ∀ (x : Γ ⇒ N) → isZero ∘ suc x ≈ false
isZero-suc x = isZero-elt (suc x) ○ rec-suc {f = true} {g = false} ! x ○ ∘-false _

------------------------------------------------------------------------
-- Relations

Leₛ Ltₛ : Sub (N ×ᶜ N)
Leₛ = le? ^* trueₛ
Ltₛ = lt? ^* trueₛ

infix 4 _≤_ _<_

_≤_ _<_ : (x y : Γ ⇒ N) → Set _
x ≤ y = ⟨ x , y ⟩ ⊩ Leₛ
x < y = ⟨ x , y ⟩ ⊩ Ltₛ

------------------------------------------------------------------------
-- Proof principles

-- Case analysis: an equation holds if it holds at zero and at every
-- successor (induction without using the hypothesis).
by-cases : ∀ (F G : ∀ {Δ} → Δ ⇒ A → Δ ⇒ N → Δ ⇒ X) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → F π₁ π₂ ∘ ⟨ a , n ⟩ ≈ F a n) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → G π₁ π₂ ∘ ⟨ a , n ⟩ ≈ G a n) →
  (∀ {Δ} (a : Δ ⇒ A) → F a zero ≈ G a zero) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → F a (suc n) ≈ G a (suc n)) →
  ∀ (a : Γ ⇒ A) (n : Γ ⇒ N) → F a n ≈ G a n
by-cases F G natF natG hz hs a n =
  ⟺ (natF a n)
  ○ (N-ind {u = F π₁ π₂} {v = G π₁ π₂}
       (λ b → natF b zero ○ hz b ○ ⟺ (natG b zero))
       (λ b m _ → natF b (suc m) ○ hs b m ○ ⟺ (natG b (suc m))) ⟩∘⟨refl)
  ○ natG a n

-- Case analysis for maps out of A × N: zero and successor suffice.
N-cases : ∀ {u v : A ×ᶜ N ⇒ X} →
  (∀ {Δ} (a : Δ ⇒ A) → u ∘ ⟨ a , zero ⟩ ≈ v ∘ ⟨ a , zero ⟩) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , suc n ⟩ ≈ v ∘ ⟨ a , suc n ⟩) → u ≈ v
N-cases hz hs = N-ind hz (λ a n _ → hs a n)

-- Without a parameter, for maps out of N.
by-cases₀ : ∀ {u v : N ⇒ X} →
  (∀ {Δ} → u ∘ zero {Δ} ≈ v ∘ zero) →
  (∀ {Δ} (n : Δ ⇒ N) → u ∘ suc n ≈ v ∘ suc n) → u ≈ v
by-cases₀ {u = u} {v} hz hs =
  introʳ (project₂ {h = !} {i = id}) ○ pullˡ uv ○ assoc ○ elimʳ project₂
  where
  uv : u ∘ π₂ ≈ v ∘ π₂
  uv = N-cases {A = ⊤} (λ a → pullʳ project₂ ○ hz ○ ⟺ (pullʳ project₂))
                       (λ a n → pullʳ project₂ ○ hs n ○ ⟺ (pullʳ project₂))

-- Diagonal induction. Every pair (x , y) is (d + n , n) or
-- (n , suc d + n): the map φ below has a section σ, defined by
-- recursion on y, which walks along the diagonal:
--   σ (x , 0)     = inl (0 , x)
--   σ (x , y + 1) = step (σ (x , y)), where
--   step (inl (n , 0))     = inr (n , 0)
--   step (inl (n , d + 1)) = inl (n + 1 , d)
--   step (inr (n , d))     = inr (n , d + 1).
-- So an equation between maps out of A × (N × N) holds if it holds on
-- both families.

private
  P : Obj
  P = N ×ᶜ N

  φ₁ φ₂ : P ⇒ P
  φ₁ = ⟨ π₂ + π₁ , π₁ ⟩
  φ₂ = ⟨ π₁ , suc π₂ + π₁ ⟩

  φ : P ⊕ P ⇒ P
  φ = [ φ₁ , φ₂ ]

  stepL : P ⇒ P ⊕ P
  stepL = if isZero ∘ π₂ then i₂ else (i₁ ∘ ⟨ suc π₁ , pred ∘ π₂ ⟩)

  step : P ⊕ P ⇒ P ⊕ P
  step = [ stepL , i₂ ∘ (id ⁂ s) ]

  σ : P ⇒ P ⊕ P
  σ = rec {A = N} (i₁ ∘ ⟨ zero , id ⟩) (step ∘ π₂)

  φ₁-elt : ∀ {n d : Γ ⇒ N} → φ₁ ∘ ⟨ n , d ⟩ ≈ ⟨ d + n , n ⟩
  φ₁-elt = ⟨⟩∘ ○ ⟨⟩-cong₂ (∘-+ _ _ _ ○ +-cong project₂ project₁) project₁

  φ₂-elt : ∀ {n d : Γ ⇒ N} → φ₂ ∘ ⟨ n , d ⟩ ≈ ⟨ n , suc d + n ⟩
  φ₂-elt = ⟨⟩∘ ○ ⟨⟩-cong₂ project₁
                   (∘-+ _ _ _ ○ +-cong (∘-suc _ _ ○ (refl⟩∘⟨ project₂)) project₁)

  id⁂s-elt : ∀ {p q : Γ ⇒ N} → (id ⁂ s) ∘ ⟨ p , q ⟩ ≈ ⟨ p , suc q ⟩
  id⁂s-elt = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ refl

  ext : ∀ {u v : P ⇒ X} → (∀ {Δ} (n d : Δ ⇒ N) → u ∘ ⟨ n , d ⟩ ≈ v ∘ ⟨ n , d ⟩) → u ≈ v
  ext h = introʳ η ○ h π₁ π₂ ○ elimʳ η

  stepL-elt : ∀ (g : Γ ⇒ P) →
    stepL ∘ g ≈ if (isZero ∘ π₂) ∘ g then i₂ ∘ g else ((i₁ ∘ ⟨ suc π₁ , pred ∘ π₂ ⟩) ∘ g)
  stepL-elt g = ∘-if _ _ _ g

  φ-stepL : φ ∘ stepL ≈ (id ⁂ s) ∘ φ₁
  φ-stepL = N-cases
    (λ n → begin
      (φ ∘ stepL) ∘ ⟨ n , zero ⟩
        ≈⟨ pullʳ (stepL-elt _) ⟩
      φ ∘ (if (isZero ∘ π₂) ∘ ⟨ n , zero ⟩ then i₂ ∘ ⟨ n , zero ⟩ else _)
        ≈⟨ refl⟩∘⟨ (if-cong (pullʳ project₂ ○ isZero-zero) refl refl ○ if-true _ _) ⟩
      φ ∘ i₂ ∘ ⟨ n , zero ⟩
        ≈⟨ pullˡ inject₂ ○ φ₂-elt ⟩
      ⟨ n , suc zero + n ⟩
        ≈⟨ ⟨⟩-cong₂ (⟺ (+-identityˡ n)) (+-sucˡ zero n ○ (refl⟩∘⟨ +-identityˡ n)) ⟩
      ⟨ zero + n , suc n ⟩
        ≈⟨ ⟺ (pullʳ φ₁-elt ○ id⁂s-elt) ⟩
      ((id ⁂ s) ∘ φ₁) ∘ ⟨ n , zero ⟩ ∎)
    (λ n d → begin
      (φ ∘ stepL) ∘ ⟨ n , suc d ⟩
        ≈⟨ pullʳ (stepL-elt _) ⟩
      φ ∘ (if (isZero ∘ π₂) ∘ ⟨ n , suc d ⟩ then _ else ((i₁ ∘ ⟨ suc π₁ , pred ∘ π₂ ⟩) ∘ ⟨ n , suc d ⟩))
        ≈⟨ refl⟩∘⟨ (if-cong (pullʳ project₂ ○ isZero-suc d) refl refl ○ if-false _ _) ⟩
      φ ∘ (i₁ ∘ ⟨ suc π₁ , pred ∘ π₂ ⟩) ∘ ⟨ n , suc d ⟩
        ≈⟨ refl⟩∘⟨ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (∘-suc _ _ ○ (refl⟩∘⟨ project₁)) (pullʳ project₂ ○ pred-suc d)) ⟩
      φ ∘ i₁ ∘ ⟨ suc n , d ⟩
        ≈⟨ pullˡ inject₁ ○ φ₁-elt ⟩
      ⟨ d + suc n , suc n ⟩
        ≈⟨ ⟨⟩-cong₂ (+-sucʳ d n ○ ⟺ (+-sucˡ d n)) refl ⟩
      ⟨ suc d + n , suc n ⟩
        ≈⟨ ⟺ (pullʳ φ₁-elt ○ id⁂s-elt) ⟩
      ((id ⁂ s) ∘ φ₁) ∘ ⟨ n , suc d ⟩ ∎)

  φ-stepR : φ ∘ i₂ ∘ (id ⁂ s) ≈ (id ⁂ s) ∘ φ₂
  φ-stepR = ext λ n d → begin
    (φ ∘ i₂ ∘ (id ⁂ s)) ∘ ⟨ n , d ⟩  ≈⟨ pullʳ (pullʳ id⁂s-elt) ⟩
    φ ∘ i₂ ∘ ⟨ n , suc d ⟩            ≈⟨ pullˡ inject₂ ○ φ₂-elt ⟩
    ⟨ n , suc (suc d) + n ⟩           ≈⟨ ⟨⟩-cong₂ refl (+-sucˡ (suc d) n) ⟩
    ⟨ n , suc (suc d + n) ⟩           ≈⟨ ⟺ (pullʳ φ₂-elt ○ id⁂s-elt) ⟩
    ((id ⁂ s) ∘ φ₂) ∘ ⟨ n , d ⟩       ∎

  φ-step : φ ∘ step ≈ (id ⁂ s) ∘ φ
  φ-step = ∘[] ○ []-cong₂ φ-stepL φ-stepR ○ ⟺ ∘[]

  φσ : φ ∘ σ ≈ id
  φσ = N-ind
    (λ x → begin
      (φ ∘ σ) ∘ ⟨ x , zero ⟩            ≈⟨ pullʳ (rec-zero x) ⟩
      φ ∘ (i₁ ∘ ⟨ zero , id ⟩) ∘ x       ≈⟨ refl⟩∘⟨ assoc ⟩
      φ ∘ i₁ ∘ ⟨ zero , id ⟩ ∘ x         ≈⟨ pullˡ inject₁ ⟩
      φ₁ ∘ ⟨ zero , id ⟩ ∘ x             ≈⟨ refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (∘-zero x) identityˡ) ⟩
      φ₁ ∘ ⟨ zero , x ⟩                  ≈⟨ φ₁-elt ⟩
      ⟨ x + zero , zero ⟩                ≈⟨ ⟨⟩-cong₂ (+-zeroʳ x) refl ⟩
      ⟨ x , zero ⟩                       ≈˘⟨ identityˡ ⟩
      id ∘ ⟨ x , zero ⟩                  ∎)
    (λ x y ih → begin
      (φ ∘ σ) ∘ ⟨ x , suc y ⟩            ≈⟨ pullʳ (rec-suc x y) ⟩
      φ ∘ (step ∘ π₂) ∘ ⟨ x , σ ∘ ⟨ x , y ⟩ ⟩ ≈⟨ refl⟩∘⟨ pullʳ project₂ ⟩
      φ ∘ step ∘ σ ∘ ⟨ x , y ⟩           ≈⟨ pullˡ φ-step ○ assoc ⟩
      (id ⁂ s) ∘ φ ∘ σ ∘ ⟨ x , y ⟩       ≈⟨ refl⟩∘⟨ (sym-assoc ○ ih ○ identityˡ) ⟩
      (id ⁂ s) ∘ ⟨ x , y ⟩               ≈⟨ id⁂s-elt ⟩
      ⟨ x , suc y ⟩                      ≈˘⟨ identityˡ ⟩
      id ∘ ⟨ x , suc y ⟩                 ∎)

  module Dist = Distributive (Extensive×Cartesian⇒Distributive extensive cartesian)
  module DI {A B C : Obj} = IsIso (Dist.isIsoˡ {A} {B} {C})

  by-diagᵐ : ∀ {u v : A ×ᶜ P ⇒ X} →
    (∀ {Δ} (a : Δ ⇒ A) (n d : Δ ⇒ N) → u ∘ ⟨ a , ⟨ d + n , n ⟩ ⟩ ≈ v ∘ ⟨ a , ⟨ d + n , n ⟩ ⟩) →
    (∀ {Δ} (a : Δ ⇒ A) (n d : Δ ⇒ N) →
       u ∘ ⟨ a , ⟨ n , suc d + n ⟩ ⟩ ≈ v ∘ ⟨ a , ⟨ n , suc d + n ⟩ ⟩) →
    u ≈ v
  by-diagᵐ {u = u} {v} h₁ h₂ =
    introʳ idφσ ○ pullˡ uφ ○ assoc ○ elimʳ idφσ
    where
    idφσ : (id ⁂ φ) ∘ (id ⁂ σ) ≈ id
    idφσ = ⁂∘⁂ ○ ⁂-cong₂ identityˡ φσ ○ ⟨⟩-cong₂ identityˡ identityˡ ○ η

    -- id ⁂ φⱼ at the generic element.
    gen₁ : ∀ {w : A ×ᶜ P ⇒ X} → w ∘ (id ⁂ φ₁) ≈ w ∘ ⟨ π₁ , ⟨ π₂ ∘ π₂ + π₁ ∘ π₂ , π₁ ∘ π₂ ⟩ ⟩
    gen₁ = refl⟩∘⟨ ⟨⟩-cong₂ identityˡ (⟨⟩∘ ○ ⟨⟩-cong₂ (∘-+ _ _ _) refl)

    gen₂ : ∀ {w : A ×ᶜ P ⇒ X} → w ∘ (id ⁂ φ₂) ≈ w ∘ ⟨ π₁ , ⟨ π₁ ∘ π₂ , suc (π₂ ∘ π₂) + π₁ ∘ π₂ ⟩ ⟩
    gen₂ = refl⟩∘⟨ ⟨⟩-cong₂ identityˡ (⟨⟩∘ ○ ⟨⟩-cong₂ refl (∘-+ _ _ _ ○ +-cong (∘-suc _ _) refl))

    comp : ∀ {w : A ×ᶜ P ⇒ X} {j : P ⇒ P ⊕ P} {φⱼ : P ⇒ P} → φ ∘ j ≈ φⱼ →
           (w ∘ (id ⁂ φ)) ∘ (id ⁂ j) ≈ w ∘ (id ⁂ φⱼ)
    comp p = pullʳ (⁂∘⁂ ○ ⁂-cong₂ identityˡ p)

    uφ : u ∘ (id ⁂ φ) ≈ v ∘ (id ⁂ φ)
    uφ = introʳ DI.isoʳ ○ pullˡ halves ○ assoc ○ elimʳ DI.isoʳ
      where
      halves : (u ∘ (id ⁂ φ)) ∘ Dist.distributeˡ ≈ (v ∘ (id ⁂ φ)) ∘ Dist.distributeˡ
      halves = ∘[] ○ []-cong₂
        (comp inject₁ ○ gen₁ ○ h₁ π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ○ ⟺ (comp inject₁ ○ gen₁))
        (comp inject₂ ○ gen₂ ○ h₂ π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ○ ⟺ (comp inject₂ ○ gen₂))
        ○ ⟺ ∘[]

-- At generalised elements, with a parameter a.
by-diag : ∀ (F G : ∀ {Δ} → Δ ⇒ A → Δ ⇒ N → Δ ⇒ N → Δ ⇒ X) →
  (∀ {Δ} (a : Δ ⇒ A) (x y : Δ ⇒ N) → F π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ F a x y) →
  (∀ {Δ} (a : Δ ⇒ A) (x y : Δ ⇒ N) → G π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ G a x y) →
  (∀ {Δ} (a : Δ ⇒ A) (n d : Δ ⇒ N) → F a (d + n) n ≈ G a (d + n) n) →
  (∀ {Δ} (a : Δ ⇒ A) (n d : Δ ⇒ N) → F a n (suc d + n) ≈ G a n (suc d + n)) →
  ∀ (a : Γ ⇒ A) (x y : Γ ⇒ N) → F a x y ≈ G a x y
by-diag F G natF natG h₁ h₂ a x y =
  ⟺ (natF a x y)
  ○ (by-diagᵐ {u = F π₁ (π₁ ∘ π₂) (π₂ ∘ π₂)} {v = G π₁ (π₁ ∘ π₂) (π₂ ∘ π₂)}
       (λ b n d → natF b _ _ ○ h₁ b n d ○ ⟺ (natG b _ _))
       (λ b n d → natF b _ _ ○ h₂ b n d ○ ⟺ (natG b _ _)) ⟩∘⟨refl)
  ○ natG a x y

-- Without a parameter, for maps out of N × N.
by-diag₀ : ∀ {u v : N ×ᶜ N ⇒ X} →
  (∀ {Δ} (n d : Δ ⇒ N) → u ∘ ⟨ d + n , n ⟩ ≈ v ∘ ⟨ d + n , n ⟩) →
  (∀ {Δ} (n d : Δ ⇒ N) → u ∘ ⟨ n , suc d + n ⟩ ≈ v ∘ ⟨ n , suc d + n ⟩) →
  u ≈ v
by-diag₀ {u = u} {v} h₁ h₂ =
  introʳ (project₂ {h = !} {i = id}) ○ pullˡ uv ○ assoc ○ elimʳ project₂
  where
  uv : u ∘ π₂ ≈ v ∘ π₂
  uv = by-diagᵐ {A = ⊤} {u = u ∘ π₂} {v = v ∘ π₂}
    (λ a n d → pullʳ project₂ ○ h₁ n d ○ ⟺ (pullʳ project₂))
    (λ a n d → pullʳ project₂ ○ h₂ n d ○ ⟺ (pullʳ project₂))

------------------------------------------------------------------------
-- Arithmetic lemmas

private
  ⇔-trans : ∀ {a b c} {P : Set a} {Q : Set b} {R : Set c} → P ⇔ Q → Q ⇔ R → P ⇔ R
  ⇔-trans p q = mk⇔ (λ x → to q (to p x)) (λ y → from p (from q y))

  ≈-true : ∀ {b b′ : Γ ⇒ 𝟚} → b ≈ b′ → (b ≈ true ⇔ b′ ≈ true)
  ≈-true p = mk⇔ (λ q → ⟺ p ○ q) (λ q → p ○ q)

  ∘-op : ∀ {Y Z} {op : N ×ᶜ N ⇒ Y} {p q : Z ⇒ N} {g : Γ ⇒ Z} →
         (op ∘ ⟨ p , q ⟩) ∘ g ≈ op ∘ ⟨ p ∘ g , q ∘ g ⟩
  ∘-op = pullʳ ⟨⟩∘

  -- projections out of A × (N × N)
  p₁ : ∀ {a : Γ ⇒ A} {x y : Γ ⇒ N} → (π₁ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ x
  p₁ = pullʳ project₂ ○ project₁

  p₂ : ∀ {a : Γ ⇒ A} {x y : Γ ⇒ N} → (π₂ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ y
  p₂ = pullʳ project₂ ○ project₂

zero-∸ : ∀ (x : Γ ⇒ N) → zero ∸ x ≈ zero
zero-∸ x = by-rec {A = N} (λ a n → zero ∸ n) (λ a n → zero) zero (pred ∘ π₂)
  (λ a n → ∘-∸ _ _ _ ○ ∸-cong (∘-zero _) project₂) (λ a n → ∘-zero _)
  (λ a → ∸-zeroʳ _ ○ ⟺ (∘-zero a)) (λ a n → ∸-sucʳ _ _ ○ ⟺ (pullʳ project₂))
  (λ a → ⟺ (∘-zero a)) (λ a n → ⟺ (pullʳ project₂ ○ pred-zero))
  x x

∸-self : ∀ (x : Γ ⇒ N) → x ∸ x ≈ zero
∸-self x = ∸-cong (⟺ (+-identityˡ x)) refl ○ +-∸ zero x

∸-+-zero : ∀ (x y : Γ ⇒ N) → x ∸ (x + y) ≈ zero
∸-+-zero x y = ⟺ (∸-+-comm x x y) ○ ∸-cong (∸-self x) refl ○ zero-∸ y

∸-+ˡ-zero : ∀ (x y : Γ ⇒ N) → x ∸ (y + x) ≈ zero
∸-+ˡ-zero x y = ∸-cong refl (+-comm y x) ○ ∸-+-zero x y

+-∸-+ : ∀ (x y z : Γ ⇒ N) → (x + z) ∸ (y + z) ≈ x ∸ y
+-∸-+ x y z = ∸-cong refl (+-comm y z) ○ ⟺ (∸-+-comm (x + z) z y) ○ ∸-cong (+-∸ x z) refl

+≈zeroˡ : ∀ {x y : Γ ⇒ N} → x + y ≈ zero → x ≈ zero
+≈zeroˡ {x = x} {y} p = ⟺ (+-∸ x y) ○ ∸-cong p refl ○ zero-∸ y

+≈zeroʳ : ∀ {x y : Γ ⇒ N} → x + y ≈ zero → y ≈ zero
+≈zeroʳ {x = x} {y} p = +≈zeroˡ (+-comm y x ○ p)

-- Both sides are max x y.
max-sym : ∀ (x y : Γ ⇒ N) → x + (y ∸ x) ≈ y + (x ∸ y)
max-sym x y = by-diag {A = ⊤} (λ _ x y → x + (y ∸ x)) (λ _ x y → y + (x ∸ y))
  (λ a x y → ∘-+ _ _ _ ○ +-cong p₁ (∘-∸ _ _ _ ○ ∸-cong p₂ p₁))
  (λ a x y → ∘-+ _ _ _ ○ +-cong p₂ (∘-∸ _ _ _ ○ ∸-cong p₁ p₂))
  (λ _ n d → +-cong refl (∸-+ˡ-zero n d) ○ +-zeroʳ _ ○ +-comm d n ○ ⟺ (+-cong refl (+-∸ d n)))
  (λ _ n d → +-cong refl (+-∸ (suc d) n) ○ +-comm n (suc d)
           ○ ⟺ (+-cong refl (∸-+ˡ-zero n (suc d)) ○ +-zeroʳ _))
  ! x y

∸-+-sym : ∀ (x y : Γ ⇒ N) → (x ∸ y) + y ≈ (y ∸ x) + x
∸-+-sym x y = +-comm _ y ○ ⟺ (max-sym x y) ○ +-comm x _

∸-distribʳ-· : ∀ (x y z : Γ ⇒ N) → (x ∸ y) · z ≈ x · z ∸ y · z
∸-distribʳ-· x y z = by-diag {A = N} (λ c x y → (x ∸ y) · c) (λ c x y → x · c ∸ y · c)
  (λ c x y → ∘-· _ _ _ ○ ·-cong (∘-∸ _ _ _ ○ ∸-cong p₁ p₂) project₁)
  (λ c x y → ∘-∸ _ _ _ ○ ∸-cong (∘-· _ _ _ ○ ·-cong p₁ project₁) (∘-· _ _ _ ○ ·-cong p₂ project₁))
  (λ c n d → ·-cong (+-∸ d n) refl ○ ⟺ (∸-cong (·-distribʳ c d n) refl ○ +-∸ _ _))
  (λ c n d → ·-cong (∸-+ˡ-zero n (suc d)) refl ○ ·-zeroˡ c
           ○ ⟺ (∸-cong refl (·-distribʳ c (suc d) n) ○ ∸-+ˡ-zero _ _))
  z x y

------------------------------------------------------------------------
-- Correctness of the tests

zero≢suc : ∀ {x : Γ ⇒ N} → zero ≈ suc x → IsInitial Γ
zero≢suc {x = x} eq = true≢false (⟺ isZero-zero ○ (refl⟩∘⟨ eq) ○ isZero-suc x)

isZero-correct : ∀ {n : Γ ⇒ N} → isZero ∘ n ≈ true ⇔ n ≈ zero
isZero-correct {n = n} = mk⇔
  (λ p → ν n ○ if-cong p refl refl ○ if-true _ _)
  (λ p → (refl⟩∘⟨ p) ○ isZero-zero)
  where
  ν : ∀ (n : Γ ⇒ N) → n ≈ if isZero ∘ n then zero else n
  ν n = by-cases {A = ⊤} (λ _ m → m) (λ _ m → if isZero ∘ m then zero else m)
    (λ _ _ → project₂)
    (λ _ _ → ∘-if _ _ _ _ ○ if-cong (pullʳ project₂) (∘-zero _) project₂)
    (λ _ → ⟺ (if-cong isZero-zero refl refl ○ if-true _ _))
    (λ _ m → ⟺ (if-cong (isZero-suc m) refl refl ○ if-false _ _))
    ! n

≤?-unfold : ∀ {x y : Γ ⇒ N} → x ≤? y ≈ isZero ∘ (x ∸ y)
≤?-unfold = assoc

<?-unfold : ∀ {x y : Γ ⇒ N} → x <? y ≈ isZero ∘ (suc x ∸ y)
<?-unfold = assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)) ○ assoc

≟-unfold : ∀ {x y : Γ ⇒ N} → x ≟ y ≈ isZero ∘ ((x ∸ y) + (y ∸ x))
≟-unfold = assoc ○ (refl⟩∘⟨ (∘-op ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (pullʳ swap∘⟨⟩))))

∘-≤? : ∀ (x y : Γ ⇒ N) (g : Δ ⇒ Γ) → (x ≤? y) ∘ g ≈ (x ∘ g) ≤? (y ∘ g)
∘-≤? x y g = ∘-op

∘-<? : ∀ (x y : Γ ⇒ N) (g : Δ ⇒ Γ) → (x <? y) ∘ g ≈ (x ∘ g) <? (y ∘ g)
∘-<? x y g = ∘-op

∘-≟ : ∀ (x y : Γ ⇒ N) (g : Δ ⇒ Γ) → (x ≟ y) ∘ g ≈ (x ∘ g) ≟ (y ∘ g)
∘-≟ x y g = ∘-op

≤?-correct : ∀ {x y : Γ ⇒ N} → x ≤ y ⇔ x ≤? y ≈ true
≤?-correct {x = x} {y} = ⇔-trans (⊩-^* {a = ⟨ x , y ⟩} le? {trueₛ}) ⊩-true

<?-correct : ∀ {x y : Γ ⇒ N} → x < y ⇔ x <? y ≈ true
<?-correct {x = x} {y} = ⇔-trans (⊩-^* {a = ⟨ x , y ⟩} lt? {trueₛ}) ⊩-true

≤⇔∸≈zero : ∀ {x y : Γ ⇒ N} → x ≤ y ⇔ x ∸ y ≈ zero
≤⇔∸≈zero = ⇔-trans ≤?-correct (⇔-trans (≈-true ≤?-unfold) isZero-correct)

<⇔∸≈zero : ∀ {x y : Γ ⇒ N} → x < y ⇔ suc x ∸ y ≈ zero
<⇔∸≈zero = ⇔-trans <?-correct (⇔-trans (≈-true <?-unfold) isZero-correct)

private
  antisym : ∀ {x y : Γ ⇒ N} → x ∸ y ≈ zero → y ∸ x ≈ zero → x ≈ y
  antisym {x = x} {y} p q =
    ⟺ (+-zeroʳ x) ○ +-cong refl (⟺ q) ○ max-sym x y ○ +-cong refl p ○ +-zeroʳ y

  -- y = x + k gives x ≤ y.
  ≤-+ : ∀ {x y k : Γ ⇒ N} → y ≈ x + k → x ≤ y
  ≤-+ {x = x} {k = k} p = from ≤⇔∸≈zero (∸-cong refl p ○ ∸-+-zero x k)

≟-correct : ∀ {x y : Γ ⇒ N} → x ≟ y ≈ true ⇔ x ≈ y
≟-correct {x = x} {y} = ⇔-trans (≈-true ≟-unfold) (⇔-trans isZero-correct (mk⇔
  (λ p → antisym (+≈zeroˡ p) (+≈zeroʳ p))
  (λ p → +-cong (∸-cong p refl ○ ∸-self y) (∸-cong refl p ○ ∸-self y) ○ +-zeroʳ zero)))

≤-correct : ∀ {x y : Γ ⇒ N} → x ≤ y ⇔ x + (y ∸ x) ≈ y
≤-correct {x = x} {y} = ⇔-trans ≤⇔∸≈zero (mk⇔
  (λ p → max-sym x y ○ +-cong refl p ○ +-zeroʳ y)
  (λ q → ∸-cong refl (⟺ q) ○ ∸-+-zero x (y ∸ x)))

<⇔suc≤ : ∀ {x y : Γ ⇒ N} → x < y ⇔ suc x ≤ y
<⇔suc≤ = ⇔-trans <⇔∸≈zero (⇔-sym ≤⇔∸≈zero)

-- Each test splits the stage.
≟-split : ∀ (x y : Γ ⇒ N) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c ≈ y ∘ e₁ c × (x ∘ e₂ c ≟ y ∘ e₂ c ≈ false))
≟-split x y with split (x ≟ y)
... | c , t , f = c , to (≟-correct {x = x ∘ e₁ c} {y ∘ e₁ c}) (⟺ ∘-op ○ t) , (⟺ ∘-op ○ f)

private
  -- If not x < y then y ≤ x.
  ≮⇒≥ : ∀ (x y : Γ ⇒ N) → if x <? y then zero else (y ∸ x) ≈ zero
  ≮⇒≥ x y = by-diag {A = ⊤} (λ _ x y → if x <? y then zero else (y ∸ x)) (λ _ _ _ → zero)
    (λ a x y → ∘-if _ _ _ _ ○ if-cong (∘-op ○ (refl⟩∘⟨ ⟨⟩-cong₂ p₁ p₂)) (∘-zero _) (∘-∸ _ _ _ ○ ∸-cong p₂ p₁))
    (λ _ _ _ → ∘-zero _)
    (λ _ n d → if-cong (<?-unfold ○ (refl⟩∘⟨ (∸-cong (⟺ (+-sucˡ d n)) refl ○ +-∸ (suc d) n))
                        ○ isZero-suc d)
                       refl (∸-+ˡ-zero n d)
             ○ if-false _ _)
    (λ _ n d → if-cong (<?-unfold ○ (refl⟩∘⟨ (∸-cong refl (+-sucˡ d n) ○ suc-∸ n (d + n)
                                           ○ ∸-+ˡ-zero n d))
                        ○ isZero-zero)
                       refl refl
             ○ if-true _ _)
    ! x y

compare : ∀ (x y : Γ ⇒ N) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
compare x y = go (split (x <? y))
  where
  go : Σ[ c ∈ BinaryCover _ ] ((x <? y) ∘ e₁ c ≈ true × (x <? y) ∘ e₂ c ≈ false) →
       Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
  go (c , t , f) =
    c , from (<?-correct {x = x ∘ e₁ c} {y ∘ e₁ c}) (⟺ ∘-op ○ t)
      , from (≤⇔∸≈zero {x = y ∘ e₂ c} {x ∘ e₂ c})
          (⟺ (if-cong {x = zero} {zero} {y ∘ e₂ c ∸ x ∘ e₂ c} (⟺ ∘-op ○ f) refl refl
              ○ if-false zero _)
           ○ ≮⇒≥ (x ∘ e₂ c) (y ∘ e₂ c))

------------------------------------------------------------------------
-- Order laws

≤-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ N} → x ≈ x′ → y ≈ y′ → x ≤ y → x′ ≤ y′
≤-resp-≈ p q = ⊩-resp-≈ {φ = Leₛ} (⟨⟩-cong₂ p q)

<-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ N} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
<-resp-≈ p q = ⊩-resp-≈ {φ = Ltₛ} (⟨⟩-cong₂ p q)

≤-stable : ∀ {x y : Γ ⇒ N} (g : Δ ⇒ Γ) → x ≤ y → x ∘ g ≤ y ∘ g
≤-stable g p = from ≤⇔∸≈zero (⟺ (∘-∸ _ _ g) ○ (to ≤⇔∸≈zero p ⟩∘⟨refl) ○ ∘-zero g)

<-stable : ∀ {x y : Γ ⇒ N} (g : Δ ⇒ Γ) → x < y → x ∘ g < y ∘ g
<-stable g p = from <⇔∸≈zero
  (∸-cong (⟺ (∘-suc _ g)) refl ○ ⟺ (∘-∸ _ _ g) ○ (to <⇔∸≈zero p ⟩∘⟨refl) ○ ∘-zero g)

≤-refl : ∀ {x : Γ ⇒ N} → x ≤ x
≤-refl = from ≤⇔∸≈zero (∸-self _)

≤-trans : ∀ {x y z : Γ ⇒ N} → x ≤ y → y ≤ z → x ≤ z
≤-trans p q = ≤-+ (⟺ (to ≤-correct q) ○ +-cong (⟺ (to ≤-correct p)) refl ○ +-assoc _ _ _)

≤-antisym : ∀ {x y : Γ ⇒ N} → x ≤ y → y ≤ x → x ≈ y
≤-antisym p q = antisym (to ≤⇔∸≈zero p) (to ≤⇔∸≈zero q)

<-irrefl : ∀ {x : Γ ⇒ N} → x < x → IsInitial Γ
<-irrefl {x = x} p = zero≢suc
  (⟺ (to <⇔∸≈zero p) ○ ∸-cong (⟺ (+-sucˡ zero x ○ (refl⟩∘⟨ +-identityˡ x))) refl
   ○ +-∸ (suc zero) x)

private
  ≤-suc : ∀ {x : Γ ⇒ N} → x ≤ suc x
  ≤-suc {x = x} = ≤-+ (⟺ (+-sucʳ x zero ○ (refl⟩∘⟨ +-zeroʳ x)))

<-trans : ∀ {x y z : Γ ⇒ N} → x < y → y < z → x < z
<-trans p q = from <⇔suc≤ (≤-trans (to <⇔suc≤ p) (≤-trans ≤-suc (to <⇔suc≤ q)))

<⇒≤ : ∀ {x y : Γ ⇒ N} → x < y → x ≤ y
<⇒≤ p = ≤-trans ≤-suc (to <⇔suc≤ p)

<-asym : ∀ {x y : Γ ⇒ N} → x < y → y < x → IsInitial Γ
<-asym p q = <-irrefl (<-trans p q)

z≤n : ∀ {x : Γ ⇒ N} → zero ≤ x
z≤n = from ≤⇔∸≈zero (zero-∸ _)

n≤0⇒n≈0 : ∀ {x : Γ ⇒ N} → x ≤ zero → x ≈ zero
n≤0⇒n≈0 p = ≤-antisym p z≤n

n<s : ∀ {x : Γ ⇒ N} → x < suc x
n<s = from <⇔suc≤ ≤-refl

+-mono-≤ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x ≤ y → x + z ≤ y + z
+-mono-≤ z p = from ≤⇔∸≈zero (+-∸-+ _ _ z ○ to ≤⇔∸≈zero p)

+-cancelʳ-≤ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x + z ≤ y + z → x ≤ y
+-cancelʳ-≤ {x = x} {y} z p = from ≤⇔∸≈zero (⟺ (+-∸-+ x y z) ○ to ≤⇔∸≈zero p)

+-mono-< : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x < y → x + z < y + z
+-mono-< z p = from <⇔∸≈zero
  (∸-cong (⟺ (+-sucˡ _ z)) refl ○ +-∸-+ _ _ z ○ to <⇔∸≈zero p)

suc-mono-≤ : ∀ {x y : Γ ⇒ N} → x ≤ y → suc x ≤ suc y
suc-mono-≤ p = ⊩-resp-≈ (⟨⟩-cong₂ one-r one-r) (+-mono-≤ (suc zero) p)
  where
  one-r : ∀ {x : Γ ⇒ N} → x + suc zero ≈ suc x
  one-r {x = x} = +-sucʳ x zero ○ (refl⟩∘⟨ +-zeroʳ x)

0<suc : ∀ {x : Γ ⇒ N} → zero < suc x
0<suc = from <⇔suc≤ (suc-mono-≤ z≤n)

≤-<-trans : ∀ {x y z : Γ ⇒ N} → x ≤ y → y < z → x < z
≤-<-trans p q = from <⇔suc≤ (≤-trans (suc-mono-≤ p) (to <⇔suc≤ q))

<-≤-trans : ∀ {x y z : Γ ⇒ N} → x < y → y ≤ z → x < z
<-≤-trans p q = from <⇔suc≤ (≤-trans (to <⇔suc≤ p) q)

·-mono-≤ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x ≤ y → x · z ≤ y · z
·-mono-≤ {x = x} {y} z p =
  ≤-+ (·-cong (⟺ (to ≤-correct p)) refl ○ ·-distribʳ z x (y ∸ x))

·-mono-< : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x < y → x · suc z < y · suc z
·-mono-< {x = x} {y} z p = from <⇔suc≤ (≤-+ (begin
  y · suc z                          ≈˘⟨ ·-cong (to ≤-correct (to <⇔suc≤ p)) refl ⟩
  (suc x + k) · suc z                ≈⟨ ·-distribʳ (suc z) (suc x) k ⟩
  suc x · suc z + k · suc z          ≈⟨ +-cong (·-sucˡ x (suc z)) refl ⟩
  (x · suc z + suc z) + k · suc z    ≈⟨ +-assoc _ _ _ ⟩
  x · suc z + (suc z + k · suc z)    ≈⟨ +-cong refl (+-sucˡ z _) ⟩
  x · suc z + suc (z + k · suc z)    ≈⟨ +-sucʳ _ _ ⟩
  suc (x · suc z + (z + k · suc z))  ≈˘⟨ +-sucˡ _ _ ⟩
  suc (x · suc z) + (z + k · suc z)  ∎))
  where k = y ∸ suc x

-- Cancellation of a positive factor.
·-cancelʳ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x · suc z ≈ y · suc z → x ≈ y
·-cancelʳ z eq = antisym (c eq) (c (⟺ eq))
  where
  c : ∀ {x y} → x · suc z ≈ y · suc z → x ∸ y ≈ zero
  c {x} {y} e = +≈zeroʳ (⟺ (·-sucʳ _ z)
    ○ ∸-distribʳ-· x y (suc z) ○ ∸-cong e refl ○ ∸-self _)

∸-+ : ∀ {x y : Γ ⇒ N} → y ≤ x → (x ∸ y) + y ≈ x
∸-+ {x = x} {y} p = ∸-+-sym x y ○ +-cong (to ≤⇔∸≈zero p) refl ○ +-identityˡ x

∸≈zero : ∀ {x y : Γ ⇒ N} → x ≤ y → x ∸ y ≈ zero
∸≈zero = to ≤⇔∸≈zero

-- y ≤ x and x ≠ y give y < x.
≤∧≢⇒< : ∀ {x y : Γ ⇒ N} → y ≤ x → x ≟ y ≈ false → y < x
≤∧≢⇒< {x = x} {y} p q = from <⇔∸≈zero (begin
  suc y ∸ x                ≈˘⟨ ∸-cong refl k-def ⟩
  suc y ∸ (y + k)          ≈˘⟨ ∸-+-comm (suc y) y k ⟩
  (suc y ∸ y) ∸ k          ≈⟨ ∸-cong suc-∸-self refl ⟩
  suc zero ∸ k             ≈˘⟨ if-cong isZero-k refl refl ○ if-false _ _ ⟩
  if isZero ∘ k then zero else (suc zero ∸ k) ≈⟨ cases k ⟩
  zero                     ∎)
  where
  k = x ∸ y
  k-def : y + k ≈ x
  k-def = to ≤-correct p
  suc-∸-self : suc y ∸ y ≈ suc zero
  suc-∸-self = ∸-cong (⟺ (+-sucˡ zero y ○ (refl⟩∘⟨ +-identityˡ y))) refl ○ +-∸ (suc zero) y
  isZero-k : isZero ∘ k ≈ false
  isZero-k = (refl⟩∘⟨ ⟺ (+-cong refl (∸≈zero p) ○ +-zeroʳ k)) ○ ⟺ ≟-unfold ○ q
  cases : ∀ (k : Γ ⇒ N) → if isZero ∘ k then zero else (suc zero ∸ k) ≈ zero
  cases k = by-cases {A = ⊤} (λ _ k → if isZero ∘ k then zero else (suc zero ∸ k)) (λ _ _ → zero)
    (λ _ _ → ∘-if _ _ _ _ ○ if-cong (pullʳ project₂) (∘-zero _)
                                    (∘-∸ _ _ _ ○ ∸-cong (∘-suc _ _ ○ (refl⟩∘⟨ ∘-zero _)) project₂))
    (λ _ _ → ∘-zero _)
    (λ _ → if-cong isZero-zero refl refl ○ if-true _ _)
    (λ _ m → if-cong (isZero-suc m) refl refl ○ if-false _ _ ○ suc-∸ zero m ○ zero-∸ m)
    ! k
