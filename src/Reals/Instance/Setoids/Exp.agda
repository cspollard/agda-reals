{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: the series exp, read back as an external IsExp.
--
-- An external Cauchy reals R (Data.Real.Specification.Bundles) is a
-- Cauchy reals object in Setoids (Reals.Instance.Setoids.External.
-- CauchyReals). With a pseudo-ordered lattice on the same order (for
-- max, Reals.Instance.Setoids.External.Lattice) the series exp of
-- Categories.Object.Reals.Analysis.{Exp,ExpAdd,ExpOrder} is a morphism
-- ex : A ⇒ A. Its action on points,
--
--   exp a = ex ⟨$⟩ a,
--
-- satisfies the five axioms of Data.Real.Abstract.Exp.Structures.IsExp:
-- each external statement is the internal one at the stage ⋆, at the
-- global elements pt a, pt b, by the pointwise unfolding of External.
--
-- The lattice is an argument of the inner module Series: a record over
-- the order of R cannot be named in the telescope of this module.
------------------------------------------------------------------------

open import Level using (Level)
open import Data.Real.Specification.Bundles using (CauchyReals)

module Reals.Instance.Setoids.Exp
  {ℓ : Level} (R : CauchyReals ℓ ℓ ℓ ℓ) where

open import Algebra.Core using (Op₁; Op₂)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔; module Equivalence)

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Abstract.Exp.Structures using (IsExp)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)
open import Data.Real.Abstract.Lattice.Structures (CauchyReals._≈_ R) using (IsPseudoOrderedLattice)

open import Reals.Instance.Setoids.External.CauchyReals R using (E)

private
  module A = OrderedHeytingField E

open import Reals.Instance.Setoids.External.CauchyReals R
  using (orderedField; ℝₛ; <⇔; ≤⇔; +-pt; 1-pt; ·-pt; isArchimedean; isCauchyComplete)
open import Reals.Instance.Setoids.NaturalNumbers ℓ using (Setoids-PNNO)
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ) using (cartesian; OrderedField)

open Category 𝒮 using (_⇒_; _∘_)
open BinaryProducts (Cartesian.products cartesian) using () renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)

module Series (_⊔_ _⊓_ : Op₂ A.Carrier) (L : IsPseudoOrderedLattice A._<_ _⊔_ _⊓_) where

  open import Reals.Instance.Setoids.External.Lattice E using (module Max)
  private module IL = Max _⊔_ _⊓_ L

  open import Categories.Object.Reals.Analysis.Exp (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO orderedField IL.max
    using (exp)
  open import Categories.Object.Reals.Analysis.ExpAdd (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO orderedField IL.max
    using (exp-+)
  open import Categories.Object.Reals.Analysis.ExpLower (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO orderedField IL.max
    using (1+≤exp-all)
  open import Categories.Object.Reals.Analysis.ExpOrder (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO orderedField IL.max
    using (exp-0; exp-cong; exp-mono-<; exp-reflects-<)

  private
    module I = OrderedField orderedField
    cc = isCauchyComplete
    arch = isArchimedean

    ex : ℝₛ ⇒ ℝₛ
    ex = exp cc arch

  -- the series exponential on points
  expₚ : A.Carrier → A.Carrier
  expₚ a = ex ⟨$⟩ a

  isExp : IsExp (OrderedHeytingField.isOrderedHeytingField E) expₚ
  isExp = record
    { exp-cong       = λ {x} {y} p → Func.cong ex p
    ; exp-0          = exp-0 cc arch {⋆} {tt}
    ; exp-+          = exp-plus
    ; exp-mono-<     = exp-mono
    ; exp-reflects-< = exp-reflects
    }
    where
    exp-plus : ∀ a b → expₚ (a A.+ b) A.≈ (expₚ a A.* expₚ b)
    exp-plus a b = A.trans (Func.cong ex (A.sym (+-pt (pt ℝₛ a) (pt ℝₛ b) tt)))
      (A.trans (exp-+ cc arch (pt ℝₛ a) (pt ℝₛ b) {tt}) (·-pt (ex ∘ pt ℝₛ a) (ex ∘ pt ℝₛ b) tt))

    exp-mono : ∀ {x y} → x A.< y → expₚ x A.< expₚ y
    exp-mono {x} {y} p = to (<⇔ {⋆} {ex ∘ pt ℝₛ x} {ex ∘ pt ℝₛ y})
      (exp-mono-< cc arch (from (<⇔ {⋆} {pt ℝₛ x} {pt ℝₛ y}) (λ _ → p))) tt

    exp-reflects : ∀ {x y} → expₚ x A.< expₚ y → x A.< y
    exp-reflects {x} {y} p = to (<⇔ {⋆} {pt ℝₛ x} {pt ℝₛ y})
      (exp-reflects-< cc arch (from (<⇔ {⋆} {ex ∘ pt ℝₛ x} {ex ∘ pt ℝₛ y}) (λ _ → p))) tt

  -- 1 + x ≤ exp x at every point, from the internal 1+≤exp-all at the global element pt a
  isNaturalExp : IsNaturalExp (OrderedHeytingField.isOrderedHeytingField E) expₚ
  isNaturalExp = record
    { isExp  = isExp
    ; 1+≤exp = λ a → A.≤-respˡ-≈ (A.trans (+-pt I.1# (pt ℝₛ a) tt) (A.+-cong (1-pt {⋆} tt) A.refl))
                      (to (≤⇔ {⋆} {I.1# I.+ pt ℝₛ a} {ex ∘ pt ℝₛ a}) (1+≤exp-all cc arch (pt ℝₛ a)) tt)
    }
