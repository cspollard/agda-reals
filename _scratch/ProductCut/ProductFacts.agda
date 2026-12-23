{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts in Proof.Named: the vocabulary and the facts
-- of an ordered field. The facts about the cuts of the product are in
-- ProductSplit.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module ProductFacts
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Product.Base using (_×_; _,_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Internal.Logic regular extensive using (pureᴸ)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module OrderedField; module IsOrderedField)
open import Categories.Internal.Term cartesian using (_⊚_)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (Q⁴)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian) using (π₁; π₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
  module QH (Δ : Obj) = CommutativeRingᴬ (ℚ.homRing Δ)
open Q using (_‵·_)
open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)
open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (lb₂; ub₂; interior-lo; interior-hi)
import Categories.Object.OrderedField.Bounds regular extensive Qf as B

------------------------------------------------------------------------
-- Vocabulary

-- the ends of the two intervals of a box: a < b and c < d
lo₁ hi₁ lo₂ hi₂ : Tmⱽ Q⁴ → Tmⱽ Qᶜ
lo₁ w = (π₁ ∘ π₁) ⊚ w
hi₁ w = (π₂ ∘ π₁) ⊚ w
lo₂ w = (π₁ ∘ π₂) ⊚ w
hi₂ w = (π₂ ∘ π₂) ⊚ w

-- q below (above) the four corner products
Belowⱽ Aboveⱽ : (q a b c d : Tmⱽ Qᶜ) → Fmⱽ
Belowⱽ q a b c d = (q <ⱽ a ‵· c ∧ⱽ q <ⱽ a ‵· d) ∧ⱽ (q <ⱽ b ‵· c ∧ⱽ q <ⱽ b ‵· d)
Aboveⱽ q a b c d = (a ‵· c <ⱽ q ∧ⱽ a ‵· d <ⱽ q) ∧ⱽ (b ‵· c <ⱽ q ∧ⱽ b ‵· d <ⱽ q)

------------------------------------------------------------------------
-- Facts of an ordered field

<-asym : Lemma
<-asym = fact (∙ ▹ Qᶜ ▹ Qᶜ) (λ x y → x <ⱽ y & y <ⱽ x ⟹ ⊥ⱽ) refl
  λ x y (p , q) → ℚo.<-asym p q

<-trans : Lemma
<-trans = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ) (λ x y z → x <ⱽ y & y <ⱽ z ⟹ x <ⱽ z) refl
  λ x y z (p , q) → ℚo.<-trans p q

<-cotrans : Lemma
<-cotrans = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ) (λ z x y → x <ⱽ y ⟹ x <ⱽ z ∨ⱽ z <ⱽ y) refl
  λ z x y p → ℚo.<-cotrans p z

-- two elements have a lower (upper) bound
lower₂ upper₂ : Lemma
lower₂ = fact (∙ ▹ Qᶜ ▹ Qᶜ) (λ x y → ⊤ⱽ ⟹ ∃[ m ∶ Qᶜ ] (m <ⱽ x ∧ⱽ m <ⱽ y)) refl
  λ x y _ → pureᴸ (lb₂ (x ∘ id) (y ∘ id))
upper₂ = fact (∙ ▹ Qᶜ ▹ Qᶜ) (λ x y → ⊤ⱽ ⟹ ∃[ m ∶ Qᶜ ] (x <ⱽ m ∧ⱽ y <ⱽ m)) refl
  λ x y _ → pureᴸ (ub₂ (x ∘ id) (y ∘ id))

-- four lower (upper) bounds, from two at a time
lb₄ : Lemma
lb₄ = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ) (λ a b c d → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] Belowⱽ q a b c d)
  (λ { a b c d → do
    (m , m<ac , m<ad) ← get lower₂ {a ‵· c} {a ‵· d}
    (n , n<bc , n<bd) ← get lower₂ {b ‵· c} {b ‵· d}
    (q , q<m , q<n)   ← get lower₂ {m} {n}
    q<ac              ← get <-trans q<m m<ac
    q<ad              ← get <-trans q<m m<ad
    q<bc              ← get <-trans q<n n<bc
    q<bd              ← get <-trans q<n n<bd
    done (q , (q<ac , q<ad) , (q<bc , q<bd)) })
  qed

ub₄ : Lemma
ub₄ = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ) (λ a b c d → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] Aboveⱽ q a b c d)
  (λ { a b c d → do
    (m , ac<m , ad<m) ← get upper₂ {a ‵· c} {a ‵· d}
    (n , bc<n , bd<n) ← get upper₂ {b ‵· c} {b ‵· d}
    (q , m<q , n<q)   ← get upper₂ {m} {n}
    ac<q              ← get <-trans ac<m m<q
    ad<q              ← get <-trans ad<m m<q
    bc<q              ← get <-trans bc<n n<q
    bd<q              ← get <-trans bd<n n<q
    done (q , (ac<q , ad<q) , (bc<q , bd<q)) })
  qed

-- s t is above (below) whatever is below (above) all four corners
interior-loⱽ interior-hiⱽ : Lemma
interior-loⱽ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q a b c d s t → a <ⱽ s ∧ⱽ s <ⱽ b & c <ⱽ t ∧ⱽ t <ⱽ d & Belowⱽ q a b c d ⟹ q <ⱽ s ‵· t) refl
  λ q a b c d s t ((as , sb) , (ct , td) , ((ac , ad) , (bc , bd))) →
    interior-lo as sb ct td ac ad bc bd
interior-hiⱽ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q a b c d s t → a <ⱽ s ∧ⱽ s <ⱽ b & c <ⱽ t ∧ⱽ t <ⱽ d & Aboveⱽ q a b c d ⟹ s ‵· t <ⱽ q) refl
  λ q a b c d s t ((as , sb) , (ct , td) , ((ac , ad) , (bc , bd))) →
    interior-hi as sb ct td ac ad bc bd

-- below (above) any four bounds there is still room
below₄ above₄ : Lemma
below₄ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q w x y z → (q <ⱽ w ∧ⱽ q <ⱽ x) ∧ⱽ (q <ⱽ y ∧ⱽ q <ⱽ z) ⟹
    ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ ((r <ⱽ w ∧ⱽ r <ⱽ x) ∧ⱽ (r <ⱽ y ∧ⱽ r <ⱽ z)))) refl
  λ q w x y z ((a , b) , (c , d)) →
    pureᴸ (B.below₄ (ℚo.<-stable id a) (ℚo.<-stable id b) (ℚo.<-stable id c) (ℚo.<-stable id d))
above₄ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q w x y z → (w <ⱽ q ∧ⱽ x <ⱽ q) ∧ⱽ (y <ⱽ q ∧ⱽ z <ⱽ q) ⟹
    ∃[ r ∶ Qᶜ ] (((w <ⱽ r ∧ⱽ x <ⱽ r) ∧ⱽ (y <ⱽ r ∧ⱽ z <ⱽ r)) ∧ⱽ r <ⱽ q)) refl
  λ q w x y z ((a , b) , (c , d)) →
    pureᴸ (B.above₄ (ℚo.<-stable id a) (ℚo.<-stable id b) (ℚo.<-stable id c) (ℚo.<-stable id d))
