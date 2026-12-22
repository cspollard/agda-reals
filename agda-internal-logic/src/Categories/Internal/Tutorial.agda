{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The worked examples of Tutorial.md, typechecked.
--
--   one+one      1 + 1 ≈ 2, an equation of maps: no forcing involved
--   φ, φ-holds   ∃ n. n + 1 ≈ 2, a formula and a proof at every stage
--   φ-reading    what a proof of an ∃ gives back: a witness on a cover
--
-- Keep this module and Tutorial.md in step: the text quotes these
-- definitions.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.Tutorial
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

private
  cartesian : Cartesian 𝒞
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno
open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive

open Category 𝒞
open Equiv using (refl)
private variable Δ : Obj
open HomReasoning
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; ⟨⟩-cong₂)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open import Data.Product.Base using (Σ-syntax)
open import Categories.Internal.Term cartesian using (‵!; _⊚_; ‵⟨_,_⟩)

private variable Γ : Obj

-- Example 1. 1 + 1 ≈ 2, as an equation of generalised elements of N at any stage Γ.
-- `one` is `suc zero`, so `one + one` is `one + suc zero`: one use of the
-- recursion equation for + and one of the equation at zero.
one+one : one + one {Γ} ≈ suc one
one+one = +-sucʳ one zero ○ suc-cong (+-zeroʳ one)

-- Example 2. ∃ n. n + 1 ≈ 2, as a formula in the empty context.
two : ⊤ ⇒ N
two = suc one

body : Fm (∙ ▹ N)
body = (add ⊚ ‵⟨ v₀ , ‵! one ⟩) ≐ ‵! two

φ : Fm ∙
φ = ∃ᶠ N body

φ-holds : ∀ {Δ} (ρ : Env Δ ∙) → _⊨_ {Δ = Δ} ρ φ
φ-holds ρ = ⊨-∃-intro body one proof
  where
  one∘! : one ∘ ! ≈ one {Δ}
  one∘! = ∘-suc zero ! ○ suc-cong (∘-zero !)
  proof : add ∘ ⟨ one , one ∘ ! ⟩ ≈ two ∘ !
  proof = (refl⟩∘⟨ ⟨⟩-cong₂ refl one∘!) ○ one+one ○ ⟺ (∘-suc one ! ○ suc-cong one∘!)

-- Reading ∃ back: a proof of ρ ⊨ φ is a witness on a *cover* of the stage Δ, not
-- necessarily at Δ itself. Here the type is the unfolded definition of ⊨.
φ-reading : ∀ {Δ} (ρ : Env Δ ∙) → _⊨_ {Δ = Δ} ρ φ →
            Locally (λ {Δ′} (k : Δ′ ⇒ Δ) → Σ[ b ∈ Δ′ ⇒ N ] (add ∘ ⟨ b , one ∘ ! ⟩ ≈ two ∘ !))
φ-reading ρ p = p
