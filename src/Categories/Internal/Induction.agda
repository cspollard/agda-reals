{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Induction for subobjects of A × N (Johnstone, Elephant A2.5.2).
--
-- If φ ↣ A × N contains the zero section and is closed under the
-- successor, it contains everything: ⟨ a , n ⟩ ⊩ φ at every stage. The
-- proof is Recursion.Induction with the subobject's mono in place of an
-- equaliser: recursion gives h : A × N ⇒ dom φ, and ι ∘ h = id by
-- uniqueness of the recursor.
--
-- N-ind-⊩₀ is the parameterless form (a subobject of N), and N-ind-⊨
-- the same for a formula whose last variable is in N, read at an
-- environment (Categories.Internal.Formula).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.Induction
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ)

open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (module Equivalence)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
  using (Formula; Env; ∙; _▹_; _⊨_; sound; ⟦_⟧ᶠ; ⟦_⟧ᶜ; ⟦_⟧ᵉ; idᵉ; _∘ᵉ_; ⟦idᵉ∘ᵉ⟧ᵉ)

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.NaturalNumbers.Recursion cartesian pnno using (N; s; zero; suc)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⟨⟩∘; ⟨⟩-cong₂; g-η; project₂) renaming (_×_ to _×ᶜ_)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open Equivalence using (to; from)
open ParametrizedNNO pnno using (universal; commute₁; commute₂) renaming (unique to nno-unique)
open _⊩_ using (witness; factors)

N-ind-⊩ : ∀ {A} (φ : Sub (A ×ᶜ N)) →
          (∀ {Γ} (a : Γ ⇒ A) → ⟨ a , zero ⟩ ⊩ φ) →
          (∀ {Γ} (a : Γ ⇒ A) (n : Γ ⇒ N) → ⟨ a , n ⟩ ⊩ φ → ⟨ a , suc n ⟩ ⊩ φ) →
          ∀ {Γ} (a : Γ ⇒ A) (n : Γ ⇒ N) → ⟨ a , n ⟩ ⊩ φ
N-ind-⊩ {A} φ hz hs a n = mk⊩ (h ∘ ⟨ a , n ⟩) (pullˡ eh ○ identityˡ)
  where
  ι = ιₛ φ
  base-⊩ = hz (id {A})
  step-⊩ = hs (π₁ ∘ ι) (π₂ ∘ ι) (⊩-resp-≈ {φ = φ} (⟺ g-η) (⊩-ι φ))
  base = witness base-⊩
  step = witness step-⊩

  step-ι : (id ⁂ s) ∘ ι ≈ ι ∘ step
  step-ι = ⟨⟩∘ ○ ⟨⟩-cong₂ (identityˡ ⟩∘⟨refl) assoc ○ ⟺ (factors step-⊩)

  h = universal base step

  -- ι ∘ h and id are both universal ⟨ id , zero ⟩ (id ⁂ s).
  eh : ι ∘ h ≈ id
  eh = nno-unique (⟺ (factors base-⊩) ○ (refl⟩∘⟨ commute₁) ○ sym-assoc)
                  (sym-assoc ○ (step-ι ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ commute₂) ○ sym-assoc)
     ○ ⟺ (nno-unique (⟺ identityˡ) (identityʳ ○ ⟺ identityˡ))

-- Without a parameter: a subobject of N containing zero and closed
-- under the successor is everything. (N-ind-⊩ at A = ⊤, for π₂ ^* φ.)
N-ind-⊩₀ : ∀ (φ : Sub N) →
           (∀ {Γ} → zero {Γ} ⊩ φ) →
           (∀ {Γ} (n : Γ ⇒ N) → n ⊩ φ → suc n ⊩ φ) →
           ∀ {Γ} (n : Γ ⇒ N) → n ⊩ φ
N-ind-⊩₀ φ hz hs n = ⊩-resp-≈ project₂ (to (⊩-^* π₂ {φ}) (N-ind-⊩ (π₂ ^* φ) hz′ hs′ ! n))
  where
  hz′ : ∀ {Γ} (a : Γ ⇒ ⊤) → ⟨ a , zero ⟩ ⊩ π₂ ^* φ
  hz′ a = from (⊩-^* π₂ {φ}) (⊩-resp-≈ (⟺ project₂) hz)
  hs′ : ∀ {Γ} (a : Γ ⇒ ⊤) (n : Γ ⇒ N) → ⟨ a , n ⟩ ⊩ π₂ ^* φ → ⟨ a , suc n ⟩ ⊩ π₂ ^* φ
  hs′ a n p = from (⊩-^* π₂ {φ})
    (⊩-resp-≈ (⟺ project₂) (hs n (⊩-resp-≈ project₂ (to (⊩-^* π₂ {φ}) p))))

-- Induction for a formula with a last variable in N, in Kripke–Joyal
-- form: if φ holds at zero and is preserved by the successor, at every
-- environment, then it holds everywhere.
N-ind-⊨ : ∀ {fr Γ} (φ : Formula fr (Γ ▹ N)) →
          (∀ {Δ} (ρ : Env Δ Γ) → (ρ , zero) ⊨ φ) →
          (∀ {Δ} (ρ : Env Δ Γ) (n : Δ ⇒ N) → (ρ , n) ⊨ φ → (ρ , suc n) ⊨ φ) →
          ∀ {Δ} (ρ : Env Δ Γ) (n : Δ ⇒ N) → (ρ , n) ⊨ φ
N-ind-⊨ {Γ = ∙} φ hz hs ρ n = to (sound φ (ρ , n)) (N-ind-⊩₀ ⟦ φ ⟧ᶠ
  (from (sound φ (tt , zero)) (hz tt))
  (λ m p → from (sound φ (tt , suc m)) (hs tt m (to (sound φ (tt , m)) p))) n)
N-ind-⊨ {Γ = Γ ▹ Y} φ hz hs ρ n = to (sound φ (ρ , n)) (N-ind-⊩ ⟦ φ ⟧ᶠ
  (λ a → ⊩-resp-≈ (eq a) (from (sound φ (σ a , zero)) (hz (σ a))))
  (λ a m p → ⊩-resp-≈ (eq a) (from (sound φ (σ a , suc m))
     (hs (σ a) m (to (sound φ (σ a , m)) (⊩-resp-≈ (⟺ (eq a)) p)))))
  ⟦ ρ ⟧ᵉ n)
  where
  σ : ∀ {Δ} → Δ ⇒ ⟦ Γ ▹ Y ⟧ᶜ → Env Δ (Γ ▹ Y)
  σ a = idᵉ {Γ ▹ Y} ∘ᵉ a
  eq : ∀ {Δ} (a : Δ ⇒ ⟦ Γ ▹ Y ⟧ᶜ) {m : Δ ⇒ N} → ⟨ ⟦ σ a ⟧ᵉ , m ⟩ ≈ ⟨ a , m ⟩
  eq a = ⟨⟩-cong₂ (⟦idᵉ∘ᵉ⟧ᵉ (Γ ▹ Y) a) refl
