{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Coherent theories are Heyting theories: the Heyting semantics of
-- coh→hey φ agrees with the coherent semantics of φ, so the models of a
-- coherent theory T and of its Heyting embedding coh→heyT T are the
-- same structures, and ⇑ / ⇓ are functors that are the identity on
-- structures and arrows.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Internal.Subobject.Heyting as HSub using ()

module Categories.Object.Algebra.Pilot.Heyting.Embedding
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (H : HSub.HeytingSubobjects regular extensive) where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst₂)

open import Categories.Functor using (Functor)
open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
import Categories.Object.Algebra.Pilot.Heyting.Semantics as Sem

open Core regular extensive
  using (cohᵉ; heyᵉ; fmᶠ; subᴴ; Formula; coherent; heyting; ⟦_⟧ᶠ;
         _∈ᶠ_; _≐_; ⊤ᶠ; ⊥ᶠ; _∧ᶠ_; _∨ᶠ_; ∃ᶠ; _∧ₛ_; _∨ₛ_; ∃ₛ; wk; ⊤ₛ; ⊥ₛ; _^*_; _≤ₛ_)

private
  module SC = Sem regular extensive coh cohᵉ
  module SH = Sem regular extensive hey (heyᵉ H)

------------------------------------------------------------------------
-- Weakening production formulas from the coherent to the Heyting fragment

weakᶠ : ∀ {Γ} → Formula coherent Γ → Formula (heyting H) Γ
weakᶠ (t ∈ᶠ R)  = t ∈ᶠ R
weakᶠ (s ≐ t)   = s ≐ t
weakᶠ ⊤ᶠ        = ⊤ᶠ
weakᶠ ⊥ᶠ        = ⊥ᶠ
weakᶠ (φ ∧ᶠ ψ)  = weakᶠ φ ∧ᶠ weakᶠ ψ
weakᶠ (φ ∨ᶠ ψ)  = weakᶠ φ ∨ᶠ weakᶠ ψ
weakᶠ (∃ᶠ X φ)  = ∃ᶠ X (weakᶠ φ)

⟦weakᶠ⟧ : ∀ {Γ} (φ : Formula coherent Γ) → ⟦ weakᶠ φ ⟧ᶠ ≡ ⟦ φ ⟧ᶠ
⟦weakᶠ⟧ (t ∈ᶠ R) = refl
⟦weakᶠ⟧ (s ≐ t)  = refl
⟦weakᶠ⟧ ⊤ᶠ       = refl
⟦weakᶠ⟧ ⊥ᶠ       = refl
⟦weakᶠ⟧ (φ ∧ᶠ ψ) = cong₂ _∧ₛ_ (⟦weakᶠ⟧ φ) (⟦weakᶠ⟧ ψ)
⟦weakᶠ⟧ (φ ∨ᶠ ψ) = cong₂ _∨ₛ_ (⟦weakᶠ⟧ φ) (⟦weakᶠ⟧ ψ)
⟦weakᶠ⟧ {Γ} (∃ᶠ X φ) = cong (∃ₛ (wk Γ)) (⟦weakᶠ⟧ φ)

------------------------------------------------------------------------
-- Compilation commutes with the embedding

module _ {sig} (S : Core.Struct regular extensive sig) where
  open Core regular extensive using (Carrier)

  fmᶠ-coh→hey : ∀ {n} (φ : HFm sig coh n) →
                fmᶠ S (heyᵉ H) (coh→hey φ) ≡ weakᶠ (fmᶠ S cohᵉ φ)
  fmᶠ-coh→hey ⊤ₕ         = refl
  fmᶠ-coh→hey ⊥ₕ         = refl
  fmᶠ-coh→hey (φ ∧ₕ ψ)   = cong₂ _∧ᶠ_ (fmᶠ-coh→hey φ) (fmᶠ-coh→hey ψ)
  fmᶠ-coh→hey (φ ∨ₕ ψ)   = cong₂ _∨ᶠ_ (fmᶠ-coh→hey φ) (fmᶠ-coh→hey ψ)
  fmᶠ-coh→hey (∃ₕ φ)     = cong (∃ᶠ (Carrier S)) (fmᶠ-coh→hey φ)
  fmᶠ-coh→hey (s ≐ₕ t)   = refl
  fmᶠ-coh→hey (HFm.rel r ts) = refl

  -- The subobject of coh→hey φ in the Heyting semantics is that of φ.
  subᴴ-coh→hey : ∀ {n} (φ : HFm sig coh n) →
                 subᴴ S (heyᵉ H) (coh→hey φ) ≡ subᴴ S cohᵉ φ
  subᴴ-coh→hey φ = trans′ (cong ⟦_⟧ᶠ (fmᶠ-coh→hey φ)) (⟦weakᶠ⟧ (fmᶠ S cohᵉ φ))
    where
    trans′ : ∀ {A : Set _} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    trans′ refl q = q

------------------------------------------------------------------------
-- Models of a coherent theory are models of its Heyting embedding

module _ (T : HTheory coh) where
  open Core regular extensive using (Struct)

  ⇑ : Functor (SC.Models T) (SH.Models (coh→heyT T))
  ⇑ = record
    { F₀ = λ M → record
        { struct    = SC.struct M
        ; satisfies = λ a → subst₂ _≤ₛ_
            (sym (subᴴ-coh→hey (SC.struct M) (ant T a)))
            (sym (subᴴ-coh→hey (SC.struct M) (cons T a)))
            (SC.satisfies M a)
        }
    ; F₁ = λ f → record
        { arr           = SC.arr f
        ; preserves-op  = SC.preserves-op f
        ; preserves-rel = SC.preserves-rel f
        }
    ; identity     = Category.Equiv.refl 𝒞
    ; homomorphism = Category.Equiv.refl 𝒞
    ; F-resp-≈     = λ p → p
    }

  ⇓ : Functor (SH.Models (coh→heyT T)) (SC.Models T)
  ⇓ = record
    { F₀ = λ M → record
        { struct    = SH.struct M
        ; satisfies = λ a → subst₂ _≤ₛ_
            (subᴴ-coh→hey (SH.struct M) (ant T a))
            (subᴴ-coh→hey (SH.struct M) (cons T a))
            (SH.satisfies M a)
        }
    ; F₁ = λ f → record
        { arr           = SH.arr f
        ; preserves-op  = SH.preserves-op f
        ; preserves-rel = SH.preserves-rel f
        }
    ; identity     = Category.Equiv.refl 𝒞
    ; homomorphism = Category.Equiv.refl 𝒞
    ; F-resp-≈     = λ p → p
    }
