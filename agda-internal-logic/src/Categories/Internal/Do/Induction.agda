{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- With a parametrised natural numbers object: induction on goals. The
-- formula is inferred from the goal.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.Do.Induction
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (_,_)

open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Do.Base regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊨)
open import Categories.Internal.NaturalNumbers.Recursion
  (FinitelyComplete.cartesian (Regular.finitely-complete regular)) pnno using (N; zero; suc)

open Category 𝒞

induction : ∀ {Γ fr Ξ} {φ : Formula fr (Ξ ▹ N)} →
            (∀ {Δ} (ρ : Env Δ Ξ) → (ρ , zero) ⊪ φ) →
            (∀ {Δ} (ρ : Env Δ Ξ) (n : Δ ⇒ N) → (ρ , n) ⊪ φ → (ρ , suc n) ⊪ φ) →
            (ρ : Env Γ Ξ) (n : Γ ⇒ N) → (ρ , n) ⊪ φ
induction {φ = φ} base step ρ n = proved (N-ind-⊨ φ
  (λ σ → proof (base σ)) (λ σ m p → proof (step σ m (proved p))) ρ n)
