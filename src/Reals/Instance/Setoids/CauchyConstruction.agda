{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Cauchy-reals construction (Categories.Object.Reals.Construction.Cauchy),
-- instantiated in Setoids.
--
-- Setoids is regular, extensive and Heyting, with a PNNO and the
-- rationals object (Categories.Object.Rationals). The remaining parameters are:
--
-- * ℚ^N (seq): the setoid of functions N → X under pointwise equality.
--   N has propositional equality, so every function out of it is a
--   setoid map.
-- * Effective quotients (quotients): X/E is X's carrier with E as its
--   equality. The quotient map is the identity on carriers, so it is
--   surjective.
-- * Countable choice (countableChoice): a cover of Γ × N is surjective.
--   On the discrete cover of Γ (propositional equality, so a map out of
--   it need not respect Γ's equality) a preimage of each (γ , n) can be
--   picked. This is countable choice in MLTT, which holds because a Σ
--   carries its witness.
--
-- So the construction gives a Cauchy reals object in Setoids
-- (cauchyReals).
------------------------------------------------------------------------

open import Level using (Level)

module Reals.Instance.Setoids.CauchyConstruction (ℓ : Level) where

open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (Func; _⟨$⟩_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.Instance.Properties.Setoids.Exact
  using (Setoids-Regular; Surjective⇒RegularEpi)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)

open import Reals.Instance.Setoids.NaturalNumbers ℓ using (ℕₛ; Setoids-PNNO)
open import Reals.Instance.Setoids.Rationals ℓ using (module SetoidsQ)
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Internal.Sequence (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO
  using (SequenceObject; IsEquivalenceₛ; Quotient; EffectiveQuotients; CountableChoice)
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
  using (cartesian)
import Categories.Object.Reals.Specification (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO as S
import Categories.Object.Reals.Construction.Cauchy as Construction

open Category 𝒮 using (Obj; _⇒_)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open Setoid using (Carrier; refl; sym; trans)
open Func using (cong)
open Cover using (Γ′; cover)
open Equivalence using (to; from)

------------------------------------------------------------------------
-- The object of sequences X^N

seq : (X : Obj) → SequenceObject X
seq X = record
  { S        = record
    { Carrier       = Carrier ℕₛ → Carrier X
    ; _≈_           = λ f g → ∀ n → Setoid._≈_ X (f n) (g n)
    ; isEquivalence = record
      { refl  = λ n → refl X
      ; sym   = λ p n → sym X (p n)
      ; trans = λ p q n → trans X (p n) (q n)
      }
    }
  ; ev       = record { to = λ (f , n) → f n ; cong = λ { (p , ≡.refl) → p _ } }
  ; curry    = λ f → record { to = λ γ n → f ⟨$⟩ (γ , n) ; cong = λ γ≈ n → cong f (γ≈ , ≡.refl) }
  ; ev-curry = λ f → refl X
  ; ev-ext   = λ p n → p
  }

------------------------------------------------------------------------
-- Effective quotients

module _ {X : Obj} (E : Sub (X ×ᶜ X)) (isEq : IsEquivalenceₛ E) where
  private
    module E = IsEquivalenceₛ isEq

    R : Carrier X → Carrier X → Set ℓ
    R x y = (x , y) ∈ E

    -- forcing at a pair of points is membership
    at : ∀ {x y} → ⟨ pt X x , pt X y ⟩ ⊩ E → R x y
    at p = to (⊩⇔∈ {φ = E}) p tt

    ta : ∀ {x y} → R x y → ⟨ pt X x , pt X y ⟩ ⊩ E
    ta r = from (⊩⇔∈ {φ = E}) (λ _ → r)

    R-refl : ∀ x → R x x
    R-refl x = at (E.reflₛ (pt X x))

    R-resp : ∀ {x y y′} → Setoid._≈_ X y y′ → R x y → R x y′
    R-resp y≈ (mk∈ w is) = mk∈ w (trans (X ×ᶜ X) is (refl X , y≈))

    X/E : Obj
    X/E = record
      { Carrier       = Carrier X
      ; _≈_           = R
      ; isEquivalence = record
        { refl  = R-refl _
        ; sym   = λ r → at (E.symₛ (ta r))
        ; trans = λ r r′ → at (E.transₛ (ta r) (ta r′))
        }
      }

    q : X ⇒ X/E
    q = record { to = λ x → x ; cong = λ x≈y → R-resp x≈y (R-refl _) }

  quotient : Quotient E
  quotient = record
    { X/E       = X/E
    ; q         = q
    ; q-epi     = Surjective⇒RegularEpi ℓ q (λ x → x , R-refl x)
    ; effective = λ {Γ} {x} {y} → mk⇔
        (λ p → from (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = E}) (λ γ → p {γ}))
        (λ h {γ} → to (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = E}) h γ)
    }

quotients : EffectiveQuotients
quotients E isEq = quotient E isEq

------------------------------------------------------------------------
-- Countable choice

countableChoice : CountableChoice
countableChoice {Γ} c = discreteCover Γ ▸ (s , λ {x} → proj₂ (pick x))
  where
  pick : ∀ x → Σ[ a ∈ Carrier (Γ′ c) ] Setoid._≈_ (Γ ×ᶜ ℕₛ) (cover c ⟨$⟩ a) x
  pick x = surjective (Cover.covers c) x

  s : discrete Γ ×ᶜ ℕₛ ⇒ Γ′ c
  s = record { to = λ x → proj₁ (pick x) ; cong = λ { (≡.refl , ≡.refl) → refl (Γ′ c) } }

------------------------------------------------------------------------
-- The Cauchy reals

module C = Construction (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO Setoids-Heyting
             SetoidsQ.isRationals (seq _) quotients

cauchyReals : S.CauchyReals SetoidsQ.isRationals
cauchyReals = C.cauchyReals countableChoice
