{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Values of cuts (IsCutValue): they respect the forcing clauses and
-- equality, are stable under reindexing, and are unique when the field
-- is Archimedean. Uniqueness needs density of ℚ in F (as image-unique
-- in Images.agda): two values x < y would have a rational between them,
-- in U by x and in L by y, so below x.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Properties.CutValue
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.Reals.Specification regular extensive pnno
open import Categories.Object.Reals.Properties.Density regular extensive pnno using (Dense; density)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂; _⁂_) renaming (_×_ to _×ᶜ_)
open Cover using (cover)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (F : OrderedField) where
  private
    module F = OrderedField F
    module ℚ = CommutativeRing ℚ
    Qᶜ = ℚ.Carrier

    ⌜_⌝F : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ F.Carrier
    ⌜ q ⌝F = ⌜_⌝ isRationals F q

  module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} where

    IsCutValue-resp : ∀ {L′ U′ : Sub (Γ ×ᶜ Qᶜ)} {x x′ : Γ ⇒ F.Carrier} →
      (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L ⇔ ⟨ g , q ⟩ ⊩ L′) →
      (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U ⇔ ⟨ g , q ⟩ ⊩ U′) →
      x ≈ x′ → IsCutValue isRationals F L U x → IsCutValue isRationals F L′ U′ x′
    IsCutValue-resp eL eU x≈ cv = record
      { lower = λ g q → mk⇔
          (λ m → F.<-resp-≈ refl (x≈ ⟩∘⟨refl) (to (lower g q) (from (eL g q) m)))
          (λ p → to (eL g q) (from (lower g q) (F.<-resp-≈ refl (⟺ x≈ ⟩∘⟨refl) p)))
      ; upper = λ g q → mk⇔
          (λ m → F.<-resp-≈ (x≈ ⟩∘⟨refl) refl (to (upper g q) (from (eU g q) m)))
          (λ p → to (eU g q) (from (upper g q) (F.<-resp-≈ (⟺ x≈ ⟩∘⟨refl) refl p)))
      }
      where open IsCutValue cv

    IsCutValue-stable : ∀ {Δ} {x : Γ ⇒ F.Carrier} (h : Δ ⇒ Γ) → IsCutValue isRationals F L U x →
                        IsCutValue isRationals F ((h ⁂ id) ^* L) ((h ⁂ id) ^* U) (x ∘ h)
    IsCutValue-stable h cv = record
      { lower = λ g q → mk⇔
          (λ m → F.<-resp-≈ refl sym-assoc (to (lower (h ∘ g) q) (to (⊩-⁂ {φ = L} h g q) m)))
          (λ p → from (⊩-⁂ {φ = L} h g q) (from (lower (h ∘ g) q) (F.<-resp-≈ refl assoc p)))
      ; upper = λ g q → mk⇔
          (λ m → F.<-resp-≈ sym-assoc refl (to (upper (h ∘ g) q) (to (⊩-⁂ {φ = U} h g q) m)))
          (λ p → from (⊩-⁂ {φ = U} h g q) (from (upper (h ∘ g) q) (F.<-resp-≈ assoc refl p)))
      }
      where open IsCutValue cv

    -- Values are unique in an Archimedean field.
    IsCutValue-unique : IsArchimedean F → ∀ {x y : Γ ⇒ F.Carrier} →
                        IsCutValue isRationals F L U x → IsCutValue isRationals F L U y → x ≈ y
    IsCutValue-unique arch {x} {y} cx cy = F.#-tight λ h p →
      let (b , l , r) = to F.#⇔ p
      in initial-glue b (gap cx cy (h ∘ e₁ b) (F.<-resp-≈ assoc assoc l))
                        (gap cy cx (h ∘ e₂ b) (F.<-resp-≈ assoc assoc r))
      where
      gap : ∀ {v w} → IsCutValue isRationals F L U v → IsCutValue isRationals F L U w →
            ∀ {Δ} (h : Δ ⇒ Γ) → v ∘ h F.< w ∘ h → IsInitial Δ
      gap {v} {w} cv cw {Δ} h p = go (density isRationals F arch {x = v ∘ h} {y = w ∘ h} p)
        where
        go : Dense isRationals F (v ∘ h) (w ∘ h) → IsInitial Δ
        go (c ▸ (q , vq , qw)) = initial-local c (F.<-asym
          (to (IsCutValue.lower cv (h ∘ cover c) q)
            (from (IsCutValue.lower cw (h ∘ cover c) q) (F.<-resp-≈ refl assoc qw)))
          (F.<-resp-≈ assoc refl vq))
