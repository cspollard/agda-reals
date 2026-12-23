{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is disjoint: two boxes, one with q below its
-- corners and one with q above, share an interior point (s , t), where
-- q < s t < q. Proved in Categories.Internal.Proof.Named.
-- Properties.ProductCut re-exports the statements at elements.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductDisjoint
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (_,_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; _▸_; module Cover; initial-local)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (Box; Below; Above; MulLₛ; MulUₛ; module Lower; module Upper)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)
open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open Cover using (cover)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier

open import Categories.Object.OrderedField.Named regular extensive Qf
  using (_<ⱽ_; <-asym; <-trans; <-cotrans)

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
      side               ← get <-cotrans a<r
      cases side
        (λ a<a′ → do
          a<r′ ← get <-trans a<a′ a′<r′
          done (r′ , (a<r′ , a′<r′) , r′∈))
        (λ a′<r → done (r , (a<r , a′<r) , r∈)) })
    qed

  -- such a member is also below b and b′
  commonˡ : Lemma
  commonˡ = prove (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p a b a′ b′ → L [ p , a ] ∧ⱽ U [ p , b ] & L [ p , a′ ] ∧ⱽ U [ p , b′ ] ⟹
      ∃[ s ∶ Qᶜ ] ((a <ⱽ s ∧ⱽ s <ⱽ b) ∧ⱽ (a′ <ⱽ s ∧ⱽ s <ⱽ b′)))
    (λ { p a b a′ b′ (a∈ , b∈) (a′∈ , b′∈) → do
      (s , (a<s , a′<s) , s∈) ← get above₂ a∈ a′∈
      s<b                     ← get C.L<U s∈ b∈
      s<b′                    ← get C.L<U s∈ b′∈
      done (s , (a<s , s<b) , (a′<s , s<b′)) })
    qed

  -- at elements: if no stage of D has such a point, D is initial
  common : ∀ {D} (h : D ⇒ Γ) {a b a′ b′ : D ⇒ Qᶜ} →
           ⟨ h , a ⟩ ⊩ L → ⟨ h , b ⟩ ⊩ U → ⟨ h , a′ ⟩ ⊩ L → ⟨ h , b′ ⟩ ⊩ U →
           (∀ {E} (k : E ⇒ D) (s : E ⇒ Qᶜ) →
              a ∘ k Q.< s → s Q.< b ∘ k → a′ ∘ k Q.< s → s Q.< b′ ∘ k → IsInitial E) →
           IsInitial D
  common h {a} {b} {a′} {b′} la ub la′ ub′ κ =
    let c ▸ (s , (as , sb) , (a′s , sb′)) = at-elements commonˡ h a b a′ b′ ((la , ub) , (la′ , ub′))
    in initial-local c (κ (cover c) s as sb a′s sb′)

------------------------------------------------------------------------
-- The product

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where
  private
    L U : Sub (Γ ×ᶜ Qᶜ)
    L = MulLₛ L₁ U₁ L₂ U₂
    U = MulUₛ L₁ U₁ L₂ U₂
    module P = ProductFacts L₁ U₁ L₂ U₂

  -- two boxes, one with q below its corners and one with q above, share
  -- an interior point (s , t), where q < s t < q
  disjointˡ : Lemma
  disjointˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] & U [ p , q ] ⟹ ⊥ⱽ)
    (λ { p q q∈L q∈U → do
      (w , (ab , cd) , below)     ← get P.splitL q∈L
      (v , (a′b′ , c′d′) , above) ← get P.splitU q∈U
      (s , s∈ab , s∈a′b′)         ← get (commonˡ ic₁) ab a′b′
      (t , t∈cd , t∈c′d′)         ← get (commonˡ ic₂) cd c′d′
      q<st                        ← get interior-loⱽ s∈ab t∈cd below
      st<q                        ← get interior-hiⱽ s∈a′b′ t∈c′d′ above
      no                          ← get <-asym q<st st<q
      done no })
    qed

  disjoint-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂ → ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂ → IsInitial D
  disjoint-× g q l u = at-elements disjointˡ g q (l , u)

  -- the same for given boxes
  clash : ∀ {D} {h : D ⇒ Γ} {q : D ⇒ Qᶜ} (B B′ : Box L₁ U₁ L₂ U₂ h) → Below q B → Above q B′ → IsInitial D
  clash {h = h} {q} B B′ lo hi = disjoint-× h q
    (Lower.Mul-intro L₁ U₁ L₂ U₂ h q B lo) (Upper.Mul-intro L₁ U₁ L₂ U₂ h q B′ hi)
