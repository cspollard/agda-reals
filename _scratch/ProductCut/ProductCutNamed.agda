{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is inhabited and rounded
-- (Reals.Properties.ProductCut), in Proof.Named. Disjointness is in
-- ProductDisjoint.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module ProductCutNamed
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; _▸_; Locally; ⊩-resp-≈)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ; Q⁴)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)
open import ProductFacts regular extensive pnno isRationals
open import ProductSplit regular extensive pnno isRationals

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
open Q using (_‵·_)
open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)

------------------------------------------------------------------------
-- A common point strictly inside two intervals with ends in a cut

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module C = CutFacts ic

  -- L has a member above any two: round a up to r and a′ up to r′, and
  -- take r′ if a < a′, else r
  above₂ : Lemma
  above₂ = prove (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ)
    (λ p a a′ → L [ p , a ] & L [ p , a′ ] ⟹ ∃[ s ∶ Qᶜ ] ((a <ⱽ s ∧ⱽ a′ <ⱽ s) ∧ⱽ L [ p , s ]))
    (λ { p a a′ a∈ a′∈ → do
      (r , a<r , r∈)     ← get C.roundL a∈
      (r′ , a′<r′ , r′∈) ← get C.roundL a′∈
      side               ← get <-cotrans {a′} a<r
      cases side
        (λ a<a′ → do
          a<r′ ← get <-trans a<a′ a′<r′
          done (r′ , (a<r′ , a′<r′) , r′∈))
        (λ a′<r → done (r , (a<r , a′<r) , r∈)) })
    qed

  -- such a member is also below b and b′
  common : Lemma
  common = prove (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p a b a′ b′ → L [ p , a ] ∧ⱽ U [ p , b ] & L [ p , a′ ] ∧ⱽ U [ p , b′ ] ⟹
      ∃[ s ∶ Qᶜ ] ((a <ⱽ s ∧ⱽ s <ⱽ b) ∧ⱽ (a′ <ⱽ s ∧ⱽ s <ⱽ b′)))
    (λ { p a b a′ b′ (a∈ , b∈) (a′∈ , b′∈) → do
      (s , (a<s , a′<s) , s∈) ← get above₂ a∈ a′∈
      s<b                     ← get C.L<U s∈ b∈
      s<b′                    ← get C.L<U s∈ b′∈
      done (s , (a<s , s<b) , (a′<s , s<b′)) })
    qed

------------------------------------------------------------------------
-- The product

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where
  private
    L U : Sub (Γ ×ᶜ Qᶜ)
    L = MulLₛ L₁ U₁ L₂ U₂
    U = MulUₛ L₁ U₁ L₂ U₂
    module C₁ = CutFacts ic₁
    module C₂ = CutFacts ic₂

  --------------------------------------------------------------------
  -- Inhabited: take the ends of any box

  inhabitedLˡ inhabitedUˡ : Lemma
  inhabitedLˡ = prove (∙ ▹ Γ) (λ p → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] L [ p , q ])
    (λ { p → do
      (a , a∈)    ← get C₁.inhabitedL {p}
      (b , b∈)    ← get C₁.inhabitedU {p}
      (c , c∈)    ← get C₂.inhabitedL {p}
      (d , d∈)    ← get C₂.inhabitedU {p}
      (q , below) ← get lb₄ {a} {b} {c} {d}
      q∈          ← get (joinL L₁ U₁ L₂ U₂) ((a∈ , b∈) , (c∈ , d∈)) below
      done (q , q∈) })
    qed
  inhabitedUˡ = prove (∙ ▹ Γ) (λ p → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] U [ p , q ])
    (λ { p → do
      (a , a∈)    ← get C₁.inhabitedL {p}
      (b , b∈)    ← get C₁.inhabitedU {p}
      (c , c∈)    ← get C₂.inhabitedL {p}
      (d , d∈)    ← get C₂.inhabitedU {p}
      (q , above) ← get ub₄ {a} {b} {c} {d}
      q∈          ← get (joinU L₁ U₁ L₂ U₂) ((a∈ , b∈) , (c∈ , d∈)) above
      done (q , q∈) })
    qed

  --------------------------------------------------------------------
  -- Rounded: the same box serves a slightly larger (smaller) rational

  roundL⇒ roundL⇐ roundU⇒ roundU⇐ : Lemma
  roundL⇒ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ L [ p , r ]))
    (λ { p q q∈ → do
      (w , box , below)   ← get (splitL L₁ U₁ L₂ U₂) q∈
      (r , q<r , r-below) ← get below₄ below
      r∈                  ← get (joinL L₁ U₁ L₂ U₂) box r-below
      done (r , q<r , r∈) })
    qed
  roundL⇐ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ L [ p , r ]) ⟹ L [ p , q ])
    (λ { p q (r , q<r , r∈) → do
      (w , box , ((r<ac , r<ad) , (r<bc , r<bd))) ← get (splitL L₁ U₁ L₂ U₂) r∈
      q<ac ← get <-trans q<r r<ac
      q<ad ← get <-trans q<r r<ad
      q<bc ← get <-trans q<r r<bc
      q<bd ← get <-trans q<r r<bd
      q∈   ← get (joinL L₁ U₁ L₂ U₂) box ((q<ac , q<ad) , (q<bc , q<bd))
      done q∈ })
    qed
  roundU⇒ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → U [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (r <ⱽ q ∧ⱽ U [ p , r ]))
    (λ { p q q∈ → do
      (w , box , above)   ← get (splitU L₁ U₁ L₂ U₂) q∈
      (r , r-above , r<q) ← get above₄ above
      r∈                  ← get (joinU L₁ U₁ L₂ U₂) box r-above
      done (r , r<q , r∈) })
    qed
  roundU⇐ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → ∃[ r ∶ Qᶜ ] (r <ⱽ q ∧ⱽ U [ p , r ]) ⟹ U [ p , q ])
    (λ { p q (r , r<q , r∈) → do
      (w , box , ((ac<r , ad<r) , (bc<r , bd<r))) ← get (splitU L₁ U₁ L₂ U₂) r∈
      ac<q ← get <-trans ac<r r<q
      ad<q ← get <-trans ad<r r<q
      bc<q ← get <-trans bc<r r<q
      bd<q ← get <-trans bd<r r<q
      q∈   ← get (joinU L₁ U₁ L₂ U₂) box ((ac<q , ad<q) , (bc<q , bd<q))
      done q∈ })
    qed

  --------------------------------------------------------------------
  -- At elements

  private
    -- the parameter at which a theorem in the context Γ is read is id
    unit : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} →
           Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ id ∘ k , q ⟩ ⊩ φ) →
           Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ φ)
    unit {φ} (c ▸ (q , q∈)) = c ▸ (q , ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ identityˡ Equiv.refl) q∈)

  inhabited-× : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂)
  inhabited-× = unit {φ = L} (at-elements inhabitedLˡ id _)

  inhabited-×U : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂)
  inhabited-×U = unit {φ = U} (at-elements inhabitedUˡ id _)

  roundedL-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂ ⇔
               Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k ℚo.< r × ⟨ g ∘ k , r ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂))
  roundedL-× g q = mk⇔ (at-elements roundL⇒ g q) (at-elements roundL⇐ g q)

  roundedU-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂ ⇔
               Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r ℚo.< q ∘ k × ⟨ g ∘ k , r ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂))
  roundedU-× g q = mk⇔ (at-elements roundU⇒ g q) (at-elements roundU⇐ g q)
