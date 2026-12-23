{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is inhabited, rounded and disjoint, proved in
-- Categories.Internal.Proof.Named and stated at elements; disjointness
-- is in Properties.ProductDisjoint. Locatedness, and the assembled
-- IsCut, are in Properties.ProductLocated.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductCut
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; ⊩-resp-≈; _▸_; Locally)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)
open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals
open import Categories.Object.Reals.Properties.ProductDisjoint regular extensive pnno isRationals public
  using (common; clash; disjoint-×)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier

open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)

------------------------------------------------------------------------
-- The product

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where
  private
    L U : Sub (Γ ×ᶜ Qᶜ)
    L = MulLₛ L₁ U₁ L₂ U₂
    U = MulUₛ L₁ U₁ L₂ U₂
    module P = ProductFacts L₁ U₁ L₂ U₂
    module C₁ = CutFacts ic₁
    module C₂ = CutFacts ic₂

  --------------------------------------------------------------------
  -- Inhabited: take the ends of any box

  inhabitedLˡ inhabitedUˡ : Lemma
  inhabitedLˡ = prove (∙ ▹ Γ) (λ p → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] L [ p , q ])
    (λ { p → do
      (a , a∈)    ← get C₁.inhabitedL
      (b , b∈)    ← get C₁.inhabitedU
      (c , c∈)    ← get C₂.inhabitedL
      (d , d∈)    ← get C₂.inhabitedU
      (q , below) ← get below-all
      q∈          ← get P.joinL ((a∈ , b∈) , (c∈ , d∈)) below
      done (q , q∈) })
    qed
  inhabitedUˡ = prove (∙ ▹ Γ) (λ p → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] U [ p , q ])
    (λ { p → do
      (a , a∈)    ← get C₁.inhabitedL
      (b , b∈)    ← get C₁.inhabitedU
      (c , c∈)    ← get C₂.inhabitedL
      (d , d∈)    ← get C₂.inhabitedU
      (q , above) ← get above-all
      q∈          ← get P.joinU ((a∈ , b∈) , (c∈ , d∈)) above
      done (q , q∈) })
    qed

  --------------------------------------------------------------------
  -- Rounded: the same box serves a slightly larger (smaller) rational

  roundL⇒ roundL⇐ roundU⇒ roundU⇐ : Lemma
  roundL⇒ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ L [ p , r ]))
    (λ { p q q∈ → do
      (w , ends , below)  ← get P.splitL q∈
      (r , q<r , r-below) ← get below₄ below
      r∈                  ← get P.joinL ends r-below
      done (r , q<r , r∈) })
    qed
  roundL⇐ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ L [ p , r ]) ⟹ L [ p , q ])
    (λ { p q (r , q<r , r∈) → do
      (w , ends , r-below) ← get P.splitL r∈
      q-below              ← get below-down q<r r-below
      q∈                   ← get P.joinL ends q-below
      done q∈ })
    qed
  roundU⇒ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → U [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (r <ⱽ q ∧ⱽ U [ p , r ]))
    (λ { p q q∈ → do
      (w , ends , above)  ← get P.splitU q∈
      (r , r-above , r<q) ← get above₄ above
      r∈                  ← get P.joinU ends r-above
      done (r , r<q , r∈) })
    qed
  roundU⇐ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → ∃[ r ∶ Qᶜ ] (r <ⱽ q ∧ⱽ U [ p , r ]) ⟹ U [ p , q ])
    (λ { p q (r , r<q , r∈) → do
      (w , ends , r-above) ← get P.splitU r∈
      q-above              ← get above-up r<q r-above
      q∈                   ← get P.joinU ends q-above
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
               Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k Q.< r × ⟨ g ∘ k , r ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂))
  roundedL-× g q = mk⇔ (at-elements roundL⇒ g q) (at-elements roundL⇐ g q)

  roundedU-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂ ⇔
               Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r Q.< q ∘ k × ⟨ g ∘ k , r ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂))
  roundedU-× g q = mk⇔ (at-elements roundU⇒ g q) (at-elements roundU⇐ g q)
