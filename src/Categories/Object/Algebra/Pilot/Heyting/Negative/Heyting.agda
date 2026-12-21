{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- In a Heyting category the stage-wise (Refute) reading of a theory with
-- negative hypotheses and the subobject reading of its Heyting
-- embedding N→heyT agree: NModels T and Models (N→heyT T) are strongly
-- equivalent, by functors that are the identity on structures and arrows.
--
-- The heart is that the Kripke–Joyal reading of ¬ₕ χ for coherent χ is
-- Refute (⊩-¬ of Internal.Logic, unfolded).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Internal.Subobject.Heyting as HSub using ()

module Categories.Object.Algebra.Pilot.Heyting.Negative.Heyting
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (H : HSub.HeytingSubobjects regular extensive) where

open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import Categories.Category.Equivalence using (StrongEquivalence)
open import Categories.Functor using (Functor; _∘F_)
open import Categories.NaturalTransformation.NaturalIsomorphism using (niHelper)
open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
open Core regular extensive using (cohᵉ; heyᵉ)
import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive coh cohᵉ as SC
import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive hey (heyᵉ H) as SH
open import Categories.Object.Algebra.Pilot.Heyting.Embedding regular extensive H using (subᴴ-coh→hey)
open import Categories.Object.Algebra.Pilot.Heyting.Negative regular extensive

open SC using (Struct; Carrier; Xs; toEnv; fmᶠ; subᴴ; Env; _∘ᵉ_; ⟦_⟧ᵉ; _⊨_; sound; env-∘;
               Refute; refuted; refuteᴿ; _⊩_; ⊩-resp-≈)
open Category 𝒞 hiding (op)
open Equivalence using (to; from)

private
  variable
    Δ : Obj

------------------------------------------------------------------------
-- The Kripke reading of the Heyting embedding of a coherent formula

⊨-coh→hey : ∀ {sig n} {Δ : Obj} (S : Struct sig) (φ : HFm sig coh n) (ρ : Env Δ (Xs (Carrier S) n)) →
            ρ ⊨ fmᶠ S (heyᵉ H) (coh→hey φ) ⇔ ρ ⊨ fmᶠ S cohᵉ φ
⊨-coh→hey S φ ρ = mk⇔
  (λ p → to (sound (fmᶠ S cohᵉ φ) ρ)
           (subst (⟦ ρ ⟧ᵉ ⊩_) (subᴴ-coh→hey S φ) (from (sound (fmᶠ S (heyᵉ H) (coh→hey φ)) ρ) p)))
  (λ p → to (sound (fmᶠ S (heyᵉ H) (coh→hey φ)) ρ)
           (subst (⟦ ρ ⟧ᵉ ⊩_) (sym (subᴴ-coh→hey S φ)) (from (sound (fmᶠ S cohᵉ φ) ρ) p)))

-- ¬ₕ χ is forced exactly when χ is refuted.
⊨-¬ : ∀ {sig n} {Δ : Obj} (S : Struct sig) (χ : HFm sig coh n) (ρ : Env Δ (Xs (Carrier S) n)) →
      ρ ⊨ fmᶠ S (heyᵉ H) (¬ₕ coh→hey χ) ⇔ Refute (λ k → ⟦ ρ ⟧ᵉ ∘ k ⊩ SC.⟦ χ ⟧ₕ S)
⊨-¬ S χ ρ = mk⇔
  (λ h → refute-K⇒F S χ ρ (refuted λ {Δ′} k p → h {Δ′} k (from (⊨-coh→hey S χ (ρ ∘ᵉ k)) p)))
  (λ r {Δ′} k p → refuteᴿ (refute-F⇒K S χ ρ r) k (to (⊨-coh→hey S χ (ρ ∘ᵉ k)) p))

-- The whole antecedent of N→heyT.
⊨-negs : ∀ {sig n} {Δ : Obj} (S : Struct sig) (A : HFm sig coh n) (ns : List (HFm sig coh n))
         (ρ : Env Δ (Xs (Carrier S) n)) →
         ρ ⊨ fmᶠ S (heyᵉ H) (negs→hey (coh→hey A) ns) ⇔ ((ρ ⊨ fmᶠ S cohᵉ A) × Negs S ρ ns)
⊨-negs S A []       ρ = mk⇔
  (λ p → to (⊨-coh→hey S A ρ) p , [])
  (λ (p , _) → from (⊨-coh→hey S A ρ) p)
⊨-negs S A (χ ∷ ns) ρ = mk⇔ fwd bwd
  where
  fwd : ρ ⊨ fmᶠ S (heyᵉ H) (negs→hey (coh→hey A) (χ ∷ ns)) → (ρ ⊨ fmᶠ S cohᵉ A) × Negs S ρ (χ ∷ ns)
  fwd (n , p) with to (⊨-negs S A ns ρ) p
  ... | a , rest = a , to (⊨-¬ S χ ρ) n ∷ rest

  bwd : (ρ ⊨ fmᶠ S cohᵉ A) × Negs S ρ (χ ∷ ns) → ρ ⊨ fmᶠ S (heyᵉ H) (negs→hey (coh→hey A) (χ ∷ ns))
  bwd (a , r ∷ rest) = from (⊨-¬ S χ ρ) r , from (⊨-negs S A ns ρ) (a , rest)

------------------------------------------------------------------------
-- Models correspond

toHey : ∀ {T} → NModel T → SH.Model (N→heyT T)
toHey {T} M = SH.fromKripke (struct M) λ a env p →
  let (pa , ns) = to (⊨-negs (struct M) (antⁿ T a) (negⁿ T a) (toEnv env)) p
  in from (⊨-coh→hey (struct M) (consⁿ T a) (toEnv env)) (satisfiesₖ M a env pa ns)

fromHey : ∀ {T} → SH.Model (N→heyT T) → NModel T
fromHey {T} M = fromKripke (SH.struct M) λ a env pa ns →
  to (⊨-coh→hey (SH.struct M) (consⁿ T a) (toEnv env))
     (SH.satisfiesₖ M a env (from (⊨-negs (SH.struct M) (antⁿ T a) (negⁿ T a) (toEnv env)) (pa , ns)))

------------------------------------------------------------------------
-- Homomorphisms are the same, and the categories are equivalent

module _ (T : NTheory) where

  ⇑ᴺ : Functor (NModels T) (SH.Models (N→heyT T))
  ⇑ᴺ = record
    { F₀           = toHey
    ; F₁           = λ f → record
        { arr = arr f ; preserves-op = preserves-op f ; preserves-rel = preserves-rel f }
    ; identity     = Equiv.refl
    ; homomorphism = Equiv.refl
    ; F-resp-≈     = λ p → p
    }

  ⇓ᴺ : Functor (SH.Models (N→heyT T)) (NModels T)
  ⇓ᴺ = record
    { F₀           = fromHey
    ; F₁           = λ f → record
        { arr = SH.arr f ; preserves-op = SH.preserves-op f ; preserves-rel = SH.preserves-rel f }
    ; identity     = Equiv.refl
    ; homomorphism = Equiv.refl
    ; F-resp-≈     = λ p → p
    }

  -- Identities of the shared structure, typed exactly at the composite
  -- functors' action on objects (cf. Wrappers.field-round).
  private
    idʰ : (M : SH.Model (N→heyT T)) → SH.Model⇒ (Functor.F₀ (⇑ᴺ ∘F ⇓ᴺ) M) M
    idʰ M = record
      { arr           = id
      ; preserves-op  = SH.preserves-op (SH.id⇒ {M = M})
      ; preserves-rel = SH.preserves-rel (SH.id⇒ {M = M})
      }

    idʰ⁻¹ : (M : SH.Model (N→heyT T)) → SH.Model⇒ M (Functor.F₀ (⇑ᴺ ∘F ⇓ᴺ) M)
    idʰ⁻¹ M = record
      { arr           = id
      ; preserves-op  = SH.preserves-op (SH.id⇒ {M = M})
      ; preserves-rel = SH.preserves-rel (SH.id⇒ {M = M})
      }

    idᴺ : (M : NModel T) → NModel⇒ (Functor.F₀ (⇓ᴺ ∘F ⇑ᴺ) M) M
    idᴺ M = record
      { arr           = id
      ; preserves-op  = preserves-op (id⇒ᴺ {M = M})
      ; preserves-rel = preserves-rel (id⇒ᴺ {M = M})
      }

    idᴺ⁻¹ : (M : NModel T) → NModel⇒ M (Functor.F₀ (⇓ᴺ ∘F ⇑ᴺ) M)
    idᴺ⁻¹ M = record
      { arr           = id
      ; preserves-op  = preserves-op (id⇒ᴺ {M = M})
      ; preserves-rel = preserves-rel (id⇒ᴺ {M = M})
      }

  NModels≃Models : StrongEquivalence (NModels T) (SH.Models (N→heyT T))
  NModels≃Models = record
    { F            = ⇑ᴺ
    ; G            = ⇓ᴺ
    ; weak-inverse = record
        { F∘G≈id = niHelper record
            { η       = idʰ
            ; η⁻¹     = idʰ⁻¹
            ; commute = λ f → identityˡ ○ ⟺ identityʳ
            ; iso     = λ M → record { isoˡ = identity² ; isoʳ = identity² }
            }
        ; G∘F≈id = niHelper record
            { η       = idᴺ
            ; η⁻¹     = idᴺ⁻¹
            ; commute = λ f → identityˡ ○ ⟺ identityʳ
            ; iso     = λ M → record { isoˡ = identity² ; isoʳ = identity² }
            }
        }
    }
    where open HomReasoning
