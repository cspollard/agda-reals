{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of distributivity for products of cuts, as facts for
-- Categories.Internal.Proof.Named: two boxes, one with r and one with
-- q − r below (above) its corners, add up to one with q below (above).
-- Used by Properties.ProductDistrib.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductRows
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals using (Q⁴)
open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals
  using (Belowⱽ; Aboveⱽ; lo₁; hi₁; lo₂; hi₂)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (π₁; π₂)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  module QH (Δ : Obj) = CommutativeRingᴬ (Q.homRing Δ)
  Qᶜ = Q.Carrier
open Q using (_‵+_; _‵-_; _‵·_)

open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)
open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (convex-lo; convex-hi; add-<)

------------------------------------------------------------------------
-- At elements. The boxes are w and v, with ends as in ProductFacts.
--
-- Each fact below is one named lemma applied to its variables: a proof
-- that uses a fact goes through whatever is written inside fact, and
-- with the arithmetic there 2 GB run out (LogicDSL.md §17).

private
  a₁ b₁ c₁ d₁ : ∀ {D} → D ⇒ Q⁴ → D ⇒ Qᶜ
  a₁ w = (π₁ ∘ π₁) ∘ w
  b₁ w = (π₂ ∘ π₁) ∘ w
  c₁ w = (π₁ ∘ π₂) ∘ w
  d₁ w = (π₂ ∘ π₂) ∘ w

  Insideᵉ : ∀ {D} → D ⇒ Qᶜ → (w v : D ⇒ Q⁴) → Set (ℓ ⊔ e)
  Insideᵉ x w v = (a₁ w Q.< x × x Q.< b₁ w) × (a₁ v Q.< x × x Q.< b₁ v)

  Belowᵉ Aboveᵉ : ∀ {D} (q a b c d : D ⇒ Qᶜ) → Set (ℓ ⊔ e)
  Belowᵉ q a b c d = (q Q.< a Q.· c × q Q.< a Q.· d) × (q Q.< b Q.· c × q Q.< b Q.· d)
  Aboveᵉ q a b c d = (a Q.· c Q.< q × a Q.· d Q.< q) × (b Q.· c Q.< q × b Q.· d Q.< q)

  opaque
    add-belowᵉ : ∀ {D} (q r a b : D ⇒ Qᶜ) (w v : D ⇒ Q⁴) →
      Insideᵉ a w v × Insideᵉ b w v ×
      Belowᵉ r (a₁ w) (b₁ w) (c₁ w) (d₁ w) × Belowᵉ (q Q.- r) (a₁ v) (b₁ v) (c₁ v) (d₁ v) →
      Belowᵉ q a b (c₁ w Q.+ c₁ v) (d₁ w Q.+ d₁ v)
    add-belowᵉ {D} q r a b w v
      (a-in , b-in , ((ac₁ , ad₁) , (bc₁ , bd₁)) , ((ac₂ , ad₂) , (bc₂ , bd₂))) =
      (mix a-in ac₁ bc₁ ac₂ bc₂ , mix a-in ad₁ bd₁ ad₂ bd₂) ,
      (mix b-in ac₁ bc₁ ac₂ bc₂ , mix b-in ad₁ bd₁ ad₂ bd₂)
      where
      -- r < x y and q − r < x z, by convexity, give q < x (y + z)
      mix : ∀ {x y z : D ⇒ Qᶜ} → Insideᵉ x w v →
           r Q.< a₁ w Q.· y → r Q.< b₁ w Q.· y → q Q.- r Q.< a₁ v Q.· z → q Q.- r Q.< b₁ v Q.· z →
           q Q.< x Q.· (y Q.+ z)
      mix {x} {y} {z} ((a<x , x<b) , (a′<x , x<b′)) r<ay r<by s<a′z s<b′z =
        Q.<-resp-≈ (OFP.add-diff Qf r q) (QH.sym D (QH.distribˡ D x y z))
          (add-< (convex-lo a<x x<b r<ay r<by) (convex-lo a′<x x<b′ s<a′z s<b′z))

    add-aboveᵉ : ∀ {D} (q r a b : D ⇒ Qᶜ) (w v : D ⇒ Q⁴) →
      Insideᵉ a w v × Insideᵉ b w v ×
      Aboveᵉ r (a₁ w) (b₁ w) (c₁ w) (d₁ w) × Aboveᵉ (q Q.- r) (a₁ v) (b₁ v) (c₁ v) (d₁ v) →
      Aboveᵉ q a b (c₁ w Q.+ c₁ v) (d₁ w Q.+ d₁ v)
    add-aboveᵉ {D} q r a b w v
      (a-in , b-in , ((ac₁ , ad₁) , (bc₁ , bd₁)) , ((ac₂ , ad₂) , (bc₂ , bd₂))) =
      (mix a-in ac₁ bc₁ ac₂ bc₂ , mix a-in ad₁ bd₁ ad₂ bd₂) ,
      (mix b-in ac₁ bc₁ ac₂ bc₂ , mix b-in ad₁ bd₁ ad₂ bd₂)
      where
      mix : ∀ {x y z : D ⇒ Qᶜ} → Insideᵉ x w v →
           a₁ w Q.· y Q.< r → b₁ w Q.· y Q.< r → a₁ v Q.· z Q.< q Q.- r → b₁ v Q.· z Q.< q Q.- r →
           x Q.· (y Q.+ z) Q.< q
      mix {x} {y} {z} ((a<x , x<b) , (a′<x , x<b′)) ay<r by<r a′z<s b′z<s =
        Q.<-resp-≈ (QH.sym D (QH.distribˡ D x y z)) (OFP.add-diff Qf r q)
          (add-< (convex-hi a<x x<b ay<r by<r) (convex-hi a′<x x<b′ a′z<s b′z<s))

------------------------------------------------------------------------
-- In the proof language

-- x is strictly inside the first sides of both boxes w and v
Inside : Tmⱽ Qᶜ → (w v : Tmⱽ Q⁴) → Fmⱽ
Inside x w v = (lo₁ w <ⱽ x ∧ⱽ x <ⱽ hi₁ w) ∧ⱽ (lo₁ v <ⱽ x ∧ⱽ x <ⱽ hi₁ v)

-- if r and q − r are below (above) the corners of the boxes w and v,
-- and a and b are inside the first sides of both, then q is below
-- (above) the corners of the box on (a , b) and the sum of the second
-- sides
add-below add-above : Lemma
add-below = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Q⁴ ▹ Q⁴)
  (λ q r a b w v →
    Inside a w v & Inside b w v &
    Belowⱽ r (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) & Belowⱽ (q ‵- r) (lo₁ v) (hi₁ v) (lo₂ v) (hi₂ v) ⟹
    Belowⱽ q a b (lo₂ w ‵+ lo₂ v) (hi₂ w ‵+ hi₂ v)) ≡-refl
  add-belowᵉ
add-above = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Q⁴ ▹ Q⁴)
  (λ q r a b w v →
    Inside a w v & Inside b w v &
    Aboveⱽ r (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) & Aboveⱽ (q ‵- r) (lo₁ v) (hi₁ v) (lo₂ v) (hi₂ v) ⟹
    Aboveⱽ q a b (lo₂ w ‵+ lo₂ v) (hi₂ w ‵+ hi₂ v)) ≡-refl
  add-aboveᵉ
