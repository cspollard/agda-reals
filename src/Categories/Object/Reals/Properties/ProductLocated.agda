{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is located, hence a cut.
--
-- Given q < r: take a box (a₀, b₀, c₀, d₀) to bound x and y, a margin
-- δ with q + δ < r − δ, and ε so small that a box of width ε around
-- (x, y) moves a·c by less than δ. Locate x and y within ε as
-- a < x < a + ε and c < y < c + ε; then either q + δ < ac, and q is
-- below every corner, or ac < r − δ, and r is above every corner.
-- Proved in Categories.Internal.Proof.Named; the arithmetic is in
-- Properties.ProductMargins.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductLocated
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; BinaryCover; module BinaryCover)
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
  using (module ProductFacts)
open import Categories.Object.Reals.Properties.ProductMargins regular extensive pnno isRationals
open import Categories.Object.Reals.Properties.ProductCut regular extensive pnno isRationals
  using (inhabited-×; inhabited-×U; roundedL-×; roundedU-×; disjoint-×)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open BinaryCover using (e₁; e₂)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
open Q using (_‵+_; _‵-_; ‵0; ‵1)

open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_; <-cotrans)

------------------------------------------------------------------------
-- A cut with members lo and hi, bounded by K, is located within ε at
-- some a with − K < a < K

private
  narrow : ∀ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} → S.IsCut isRationals L U → Lemma
  narrow {Γ} {L} {U} ic = prove (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p lo hi K ε →
      L [ p , lo ] ∧ⱽ U [ p , hi ] & hi <ⱽ K ∧ⱽ (‵1 ‵- lo) <ⱽ K & ‵0 <ⱽ ε ∧ⱽ ε <ⱽ ‵1 ⟹
      ∃[ a ∶ Qᶜ ] ((L [ p , a ] ∧ⱽ U [ p , a ‵+ ε ]) ∧ⱽ Within a K))
    (λ { p lo hi K ε (lo∈ , hi∈) lo-hi<K (0<ε , ε<1) → do
      (a , a∈ , a+ε∈) ← get C.gap 0<ε
      a<hi            ← get C.L<U a∈ hi∈
      lo<a+ε          ← get C.L<U lo∈ a+ε∈
      ∣a∣<K           ← get within lo-hi<K ε<1 a<hi lo<a+ε
      done (a , (a∈ , a+ε∈) , ∣a∣<K) })
    qed
    where module C = CutFacts ic

------------------------------------------------------------------------
-- The product

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where

  private
    ML MU : Sub (Γ ×ᶜ Qᶜ)
    ML = MulLₛ L₁ U₁ L₂ U₂
    MU = MulUₛ L₁ U₁ L₂ U₂
    module P = ProductFacts L₁ U₁ L₂ U₂
    module C₁ = CutFacts ic₁
    module C₂ = CutFacts ic₂

    located-×ˡ : Lemma
    located-×ˡ = prove (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ) (λ p q r → q <ⱽ r ⟹ ML [ p , q ] ∨ⱽ MU [ p , r ])
      (λ { p q r q<r → do
        -- bounds K of x and M of y, and a margin δ
        (a₀ , a₀∈)          ← get C₁.inhabitedL
        (b₀ , b₀∈)          ← get C₁.inhabitedU
        (c₀ , c₀∈)          ← get C₂.inhabitedL
        (d₀ , d₀∈)          ← get C₂.inhabitedU
        (K , 0<K , a₀b₀<K)  ← get radius
        (M , 0<M , c₀d₀<M)  ← get radius
        (δ , 0<δ , q+δ<r-δ) ← get margin q<r
        -- a < x < a + ε and c < y < c + ε
        (ε , ε-in , εKM<δ)  ← get small-step 0<K 0<M 0<δ
        (a , a∈ , ∣a∣<K)    ← get (narrow ic₁) (a₀∈ , b₀∈) a₀b₀<K ε-in
        (c , c∈ , ∣c∣<M)    ← get (narrow ic₂) (c₀∈ , d₀∈) c₀d₀<M ε-in
        -- a c is above q + δ or below r − δ
        side                ← get <-cotrans q+δ<r-δ
        cases side
          (λ q+δ<ac → do
            below ← get near-lo 0<K 0<M ∣a∣<K ∣c∣<M (ε-in , εKM<δ) q+δ<ac
            q∈    ← get P.joinL (a∈ , c∈) below
            done (inl q∈))
          (λ ac<r-δ → do
            above ← get near-hi 0<K 0<M ∣a∣<K ∣c∣<M (ε-in , εKM<δ) ac<r-δ
            r∈    ← get P.joinU (a∈ , c∈) above
            done (inr r∈)) })
      qed

  located-× : ∀ {D} (g : D ⇒ Γ) {q r : D ⇒ Qᶜ} → q Q.< r →
              Σ[ bc ∈ BinaryCover D ] (⟨ g ∘ e₁ bc , q ∘ e₁ bc ⟩ ⊩ ML × ⟨ g ∘ e₂ bc , r ∘ e₂ bc ⟩ ⊩ MU)
  located-× g {q} {r} = at-elements located-×ˡ g q r

  IsCut-· : S.IsCut isRationals ML MU
  IsCut-· = record
    { inhabitedL = inhabited-× ic₁ ic₂
    ; inhabitedU = inhabited-×U ic₁ ic₂
    ; roundedL   = roundedL-× ic₁ ic₂
    ; roundedU   = roundedU-× ic₁ ic₂
    ; disjoint   = disjoint-× ic₁ ic₂
    ; located    = located-×
    }
