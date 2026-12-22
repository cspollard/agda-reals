{-# OPTIONS --without-K --safe #-}

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module DoTest
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (case_of_)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Do.Heyting regular extensive
open import Categories.Internal.Do.Induction regular extensive pnno
open import Categories.Internal.NaturalNumbers.Recursion
  (FinitelyComplete.cartesian (Regular.finitely-complete regular)) pnno using (N)

open Category 𝒞

private variable
  Γ X : Obj
  Ξ : Ctx
  fr : Fragment

-- ∨ as hypothesis and as goal
∨-comm : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ φ ∨ᶠ ψ → ρ ⊪ ψ ∨ᶠ φ
∨-comm d = do
  k , h ← split d
  case h of λ where
    (inj₁ p) → inr p
    (inj₂ q) → inl q

-- two binds, hypotheses restricted, ∧ of ∨s
dist : {ρ : Env Γ Ξ} {φ ψ χ : Formula fr Ξ} →
       ρ ⊪ φ ∨ᶠ ψ → ρ ⊪ φ ∨ᶠ χ → ρ ⊪ φ ∨ᶠ (ψ ∧ᶠ χ)
dist d d′ = do
  k , h ← split d
  case h of λ where
    (inj₁ p) → inl p
    (inj₂ q) → do
      j , h′ ← split (d′ ↑ k)
      case h′ of λ where
        (inj₁ p) → inl p
        (inj₂ r) → inr (both (q ↑ j) r)

-- ∃ as hypothesis and goal, under ∨
∃-∨ : {ρ : Env Γ Ξ} {φ ψ : Formula fr (Ξ ▹ X)} →
      ρ ⊪ ∃ᶠ X (φ ∨ᶠ ψ) → ρ ⊪ ∃ᶠ X φ ∨ᶠ ∃ᶠ X ψ
∃-∨ e = do
  k , b , d ← obtain e
  j , h ← split d
  case h of λ where
    (inj₁ p) → inl (give (b ∘ j) p)
    (inj₂ q) → inr (give (b ∘ j) q)

-- ⊥
⊥-elim : {ρ : Env Γ Ξ} {φ : Formula fr Ξ} → ρ ⊪ φ ∨ᶠ ⊥ᶠ → ρ ⊪ φ
⊥-elim d = do
  k , h ← split d
  case h of λ where
    (inj₁ p) → p
    (inj₂ q) → absurd q

-- ⇒ and ∀
module _ {H : HeytingSubobjects} where
  S : {ρ : Env Γ Ξ} {φ ψ χ : Fmᴴ H Ξ} →
      ρ ⊪ (φ ⇒ᶠ ψ ⇒ᶠ χ) ⇒ᶠ (φ ⇒ᶠ ψ) ⇒ᶠ φ ⇒ᶠ χ
  S = assume λ _ f → assume λ k g → assume λ j x → f ↑ k ↑ j · x · (g ↑ j · x)

  ∀-∧ : {ρ : Env Γ Ξ} {φ ψ : Fmᴴ H (Ξ ▹ X)} →
        ρ ⊪ ∀ᶠ X (φ ∧ᶠ ψ) → ρ ⊪ ∀ᶠ X φ
  ∀-∧ h = generalize λ k x → let p , _ = unpair ((h ↑ k) at x) in p

-- induction, with the formula inferred
all-N : {φ : Formula fr (∙ ▹ N)} →
        (∀ {Δ} (n : Δ ⇒ N) → (_ , n) ⊪ φ) → ∀ {Γ} (n : Γ ⇒ N) → (_ , n) ⊪ φ
all-N h n = induction (λ _ → h _) (λ _ m _ → h _) _ n
