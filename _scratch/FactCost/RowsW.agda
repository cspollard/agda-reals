{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- What a fact's proof costs the theorems that use it (M23,
-- LogicDSL.md §17). Here: as RowsI, with fact replaced by factʷ, which puts the
-- soundness proof under an opaque function (seal).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module RowsW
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
open import Categories.Internal.Formula regular extensive using (∙; _▹_; Fm; _⊨_)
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
-- Compare Properties.ProductRows, whose lemmas are opaque.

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


-- fact, with its soundness proof under an opaque function
import Categories.Internal.Proof.Rules regular extensive as R
import Categories.Internal.Proof.Syntax regular extensive as S
opaque
  seal : ∀ {Θ} {a b : Fm Θ} → S.Valid a b → S.Valid a b
  seal v = v
factʷ : ∀ Θ (s : Statement Θ) (st : TypedS Θ s) →
       (∀ {Δ} → R.Elements {Δ = Δ} Θ
          (λ ρ → ρ ⊨ R.ante (readS Θ s st) → ρ ⊨ R.succ (readS Θ s st))) →
       Lemma
factʷ Θ s st h = restate
  (S.lemma Θ (R.ante (readS Θ s st)) (R.succ (readS Θ s st)) (seal {a = R.ante (readS Θ s st)} {R.succ (readS Θ s st)} (S.Lemma.valid (Lemma.old (fact Θ s st h)))))
  s st ≡-refl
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
add-below = factʷ (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Q⁴ ▹ Q⁴)
  (λ q r a b w v →
    Inside a w v & Inside b w v &
    Belowⱽ r (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) & Belowⱽ (q ‵- r) (lo₁ v) (hi₁ v) (lo₂ v) (hi₂ v) ⟹
    Belowⱽ q a b (lo₂ w ‵+ lo₂ v) (hi₂ w ‵+ hi₂ v)) ≡-refl
  (λ {D} q r a b w v
     (((e₁ , e₂) , (e₃ , e₄)) , ((b₁′ , b₂′) , (b₃′ , b₄′)) , ((ac₁ , ad₁) , (bc₁ , bd₁)) , ((ac₂ , ad₂) , (bc₂ , bd₂))) →
     (Q.<-resp-≈ (OFP.add-diff Qf r q) (QH.sym D (QH.distribˡ D a (c₁ w) (c₁ v))) (add-< (convex-lo e₁ e₂ ac₁ bc₁) (convex-lo e₃ e₄ ac₂ bc₂)) , Q.<-resp-≈ (OFP.add-diff Qf r q) (QH.sym D (QH.distribˡ D a (d₁ w) (d₁ v))) (add-< (convex-lo e₁ e₂ ad₁ bd₁) (convex-lo e₃ e₄ ad₂ bd₂))) ,
     (Q.<-resp-≈ (OFP.add-diff Qf r q) (QH.sym D (QH.distribˡ D b (c₁ w) (c₁ v))) (add-< (convex-lo b₁′ b₂′ ac₁ bc₁) (convex-lo b₃′ b₄′ ac₂ bc₂)) , Q.<-resp-≈ (OFP.add-diff Qf r q) (QH.sym D (QH.distribˡ D b (d₁ w) (d₁ v))) (add-< (convex-lo b₁′ b₂′ ad₁ bd₁) (convex-lo b₃′ b₄′ ad₂ bd₂))))
add-above = factʷ (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Q⁴ ▹ Q⁴)
  (λ q r a b w v →
    Inside a w v & Inside b w v &
    Aboveⱽ r (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) & Aboveⱽ (q ‵- r) (lo₁ v) (hi₁ v) (lo₂ v) (hi₂ v) ⟹
    Aboveⱽ q a b (lo₂ w ‵+ lo₂ v) (hi₂ w ‵+ hi₂ v)) ≡-refl
  (λ {D} q r a b w v
     (((e₁ , e₂) , (e₃ , e₄)) , ((b₁′ , b₂′) , (b₃′ , b₄′)) , ((ac₁ , ad₁) , (bc₁ , bd₁)) , ((ac₂ , ad₂) , (bc₂ , bd₂))) →
     (Q.<-resp-≈ (QH.sym D (QH.distribˡ D a (c₁ w) (c₁ v))) (OFP.add-diff Qf r q) (add-< (convex-hi e₁ e₂ ac₁ bc₁) (convex-hi e₃ e₄ ac₂ bc₂)) , Q.<-resp-≈ (QH.sym D (QH.distribˡ D a (d₁ w) (d₁ v))) (OFP.add-diff Qf r q) (add-< (convex-hi e₁ e₂ ad₁ bd₁) (convex-hi e₃ e₄ ad₂ bd₂))) ,
     (Q.<-resp-≈ (QH.sym D (QH.distribˡ D b (c₁ w) (c₁ v))) (OFP.add-diff Qf r q) (add-< (convex-hi b₁′ b₂′ ac₁ bc₁) (convex-hi b₃′ b₄′ ac₂ bc₂)) , Q.<-resp-≈ (QH.sym D (QH.distribˡ D b (d₁ w) (d₁ v))) (OFP.add-diff Qf r q) (add-< (convex-hi b₁′ b₂′ ad₁ bd₁) (convex-hi b₃′ b₄′ ad₂ bd₂))))
