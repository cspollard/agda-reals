{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Distributivity of the product of cuts over the sum, as the two
-- inclusions L(xy + xz) ⊆ L(x(y + z)) and U(xy + xz) ⊆ U(x(y + z)).
--
-- Given r below the corners of (a₁, b₁) × (c₁, d₁) and s below those
-- of (a₂, b₂) × (c₂, d₂), pick A ∈ L x above a₁, a₂ and B ∈ U x below
-- b₁, b₂. By convexity r < A c₁ (A between a₁ and b₁), s < A c₂, and
-- so on, so r + s lies below the corners of (A, B) × (c₁+c₂, d₁+d₂).
-- Proved in Categories.Internal.Proof.Named and stated at elements.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductDistrib
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (_,_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; _▸_; ⊩-local; module Cover)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.Sum regular extensive pnno isRationals
  using (Sumₛ; split; join)
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ; Q⁴)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)
open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals
  using (lo₁; hi₁; lo₂; hi₂; module ProductFacts)
open import Categories.Object.Reals.Properties.ProductRows regular extensive pnno isRationals
  using (Inside; add-below; add-above)
open import Categories.Object.Reals.Properties.CutIncl regular extensive pnno isRationals using (_⊆_)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open Cover using (cover)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
open Q using (_‵+_)

------------------------------------------------------------------------
-- An element of L above two given ones, and of U below two given ones,
-- at elements (in continuation-passing style).

module Inner {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module C = CutFacts ic

  aboveL : ∀ {D X} {χ : Sub X} {w : D ⇒ X} (h : D ⇒ Γ) {a a′ : D ⇒ Qᶜ} →
           ⟨ h , a ⟩ ⊩ L → ⟨ h , a′ ⟩ ⊩ L →
           (∀ {E} (k : E ⇒ D) (A : E ⇒ Qᶜ) → ⟨ h ∘ k , A ⟩ ⊩ L → a ∘ k Q.< A → a′ ∘ k Q.< A → (w ∘ k) ⊩ χ) →
           w ⊩ χ
  aboveL {χ = χ} {w} h {a} {a′} a∈ a′∈ κ =
    let c ▸ (s , (a<s , a′<s) , s∈) = at-elements C.above₂ h a a′ (a∈ , a′∈)
    in ⊩-local {a = w} {φ = χ} c (κ (cover c) s s∈ a<s a′<s)

  belowU : ∀ {D X} {χ : Sub X} {w : D ⇒ X} (h : D ⇒ Γ) {b b′ : D ⇒ Qᶜ} →
           ⟨ h , b ⟩ ⊩ U → ⟨ h , b′ ⟩ ⊩ U →
           (∀ {E} (k : E ⇒ D) (B : E ⇒ Qᶜ) → ⟨ h ∘ k , B ⟩ ⊩ U → B Q.< b ∘ k → B Q.< b′ ∘ k → (w ∘ k) ⊩ χ) →
           w ⊩ χ
  belowU {χ = χ} {w} h {b} {b′} b∈ b′∈ κ =
    let c ▸ (s , (s<b , s<b′) , s∈) = at-elements C.below₂ h b b′ (b∈ , b′∈)
    in ⊩-local {a = w} {φ = χ} c (κ (cover c) s s∈ s<b s<b′)

------------------------------------------------------------------------
-- Distributivity

module _ {Γ} {L₁ U₁ L₂ U₂ L₃ U₃ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) (ic₃ : S.IsCut isRationals L₃ U₃) where

  private
    SL SU : Sub (Γ ×ᶜ Qᶜ)
    SL = Sumₛ L₂ L₃
    SU = Sumₛ U₂ U₃
    ML MU ML₂ ML₃ MU₂ MU₃ : Sub (Γ ×ᶜ Qᶜ)
    ML = MulLₛ L₁ U₁ SL SU
    MU = MulUₛ L₁ U₁ SL SU
    ML₂ = MulLₛ L₁ U₁ L₂ U₂
    ML₃ = MulLₛ L₁ U₁ L₃ U₃
    MU₂ = MulUₛ L₁ U₁ L₂ U₂
    MU₃ = MulUₛ L₁ U₁ L₃ U₃
    module C₁ = CutFacts ic₁
    module P₂ = ProductFacts L₁ U₁ L₂ U₂
    module P₃ = ProductFacts L₁ U₁ L₃ U₃
    module P  = ProductFacts L₁ U₁ SL SU

    -- two boxes around p, for x y and x z, join to one for x (y + z):
    -- its first side (a , b) is inside both first sides, its second side
    -- is the sum of the second sides
    joined : Lemma
    joined = prove (∙ ▹ Γ ▹ Q⁴ ▹ Q⁴)
      (λ p w v →
        P₂.Boxⱽ p (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) & P₃.Boxⱽ p (lo₁ v) (hi₁ v) (lo₂ v) (hi₂ v) ⟹
        ∃[ a ∶ Qᶜ ] ∃[ b ∶ Qᶜ ]
          (P.Boxⱽ p a b (lo₂ w ‵+ lo₂ v) (hi₂ w ‵+ hi₂ v) ∧ⱽ (Inside a w v ∧ⱽ Inside b w v)))
      (λ { p w v ((a₁∈ , b₁∈) , (c₁∈ , d₁∈)) ((a₂∈ , b₂∈) , (c₂∈ , d₂∈)) → do
        (a , (a₁<a , a₂<a) , a∈) ← get C₁.above₂ a₁∈ a₂∈
        (b , (b<b₁ , b<b₂) , b∈) ← get C₁.below₂ b₁∈ b₂∈
        a<b₁                     ← get C₁.L<U a∈ b₁∈
        a<b₂                     ← get C₁.L<U a∈ b₂∈
        a₁<b                     ← get C₁.L<U a₁∈ b∈
        a₂<b                     ← get C₁.L<U a₂∈ b∈
        c∈                       ← get (join L₂ L₃) c₁∈ c₂∈ reflᵖ
        d∈                       ← get (join U₂ U₃) d₁∈ d₂∈ reflᵖ
        done (a , b , ((a∈ , b∈) , (c∈ , d∈)) , ((a₁<a , a<b₁) , (a₂<a , a<b₂))
                                              , ((a₁<b , b<b₁) , (a₂<b , b<b₂))) })
      qed

    distLˡ distUˡ : Lemma
    distLˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → Sumₛ ML₂ ML₃ [ p , q ] ⟹ ML [ p , q ])
      (λ { p q q∈ → do
        (r , r∈ , q-r∈)             ← get (split ML₂ ML₃) q∈
        (w , box₂ , r-below)        ← get P₂.splitL r∈
        (v , box₃ , q-r-below)      ← get P₃.splitL q-r∈
        (a , b , box , a-in , b-in) ← get joined box₂ box₃
        q-below                     ← get add-below a-in b-in r-below q-r-below
        q∈′                         ← get P.joinL box q-below
        done q∈′ })
      qed
    distUˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → Sumₛ MU₂ MU₃ [ p , q ] ⟹ MU [ p , q ])
      (λ { p q q∈ → do
        (r , r∈ , q-r∈)             ← get (split MU₂ MU₃) q∈
        (w , box₂ , r-above)        ← get P₂.splitU r∈
        (v , box₃ , q-r-above)      ← get P₃.splitU q-r∈
        (a , b , box , a-in , b-in) ← get joined box₂ box₃
        q-above                     ← get add-above a-in b-in r-above q-r-above
        q∈′                         ← get P.joinU box q-above
        done q∈′ })
      qed

  distL : Sumₛ ML₂ ML₃ ⊆ ML
  distL g q = at-elements distLˡ g q

  distU : Sumₛ MU₂ MU₃ ⊆ MU
  distU g q = at-elements distUˡ g q
