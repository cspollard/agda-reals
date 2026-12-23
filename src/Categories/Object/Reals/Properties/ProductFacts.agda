{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts as lemmas of the proof language with named
-- binders (Categories.Internal.Proof.Named): q below or above the four
-- corners of a box, and the two rules of the product formula. A member
-- of the product splits into a box around the parameter and its corner
-- inequalities; such a box joins to a member.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductFacts
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Product.Base using (_,_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Internal.Logic regular extensive
  using (Sub; _⊩_; _▸_; ⊩-resp-≈; pureᴸ; module Cover)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module OrderedField)
open import Categories.Internal.Term cartesian using (_⊚_)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ; Q⁴; box; module Lower; module Upper)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_])

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
  module QH (Δ : Obj) = CommutativeRingᴬ (Q.homRing Δ)
open Q using (_‵·_)

open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)
import Categories.Object.OrderedField.Bounds regular extensive Qf as B

------------------------------------------------------------------------
-- Corners

-- q below (above) the four corner products of the intervals (a , b)
-- and (c , d)
Belowⱽ Aboveⱽ : (q a b c d : Tmⱽ Qᶜ) → Fmⱽ
Belowⱽ q a b c d = (q <ⱽ a ‵· c ∧ⱽ q <ⱽ a ‵· d) ∧ⱽ (q <ⱽ b ‵· c ∧ⱽ q <ⱽ b ‵· d)
Aboveⱽ q a b c d = (a ‵· c <ⱽ q ∧ⱽ a ‵· d <ⱽ q) ∧ⱽ (b ‵· c <ⱽ q ∧ⱽ b ‵· d <ⱽ q)

-- two elements have a lower (upper) bound
lower₂ upper₂ : Lemma
lower₂ = fact (∙ ▹ Qᶜ ▹ Qᶜ) (λ x y → ⊤ⱽ ⟹ ∃[ m ∶ Qᶜ ] (m <ⱽ x ∧ⱽ m <ⱽ y)) refl
  λ x y _ → pureᴸ (B.lb₂ (x ∘ id) (y ∘ id))
upper₂ = fact (∙ ▹ Qᶜ ▹ Qᶜ) (λ x y → ⊤ⱽ ⟹ ∃[ m ∶ Qᶜ ] (x <ⱽ m ∧ⱽ y <ⱽ m)) refl
  λ x y _ → pureᴸ (B.ub₂ (x ∘ id) (y ∘ id))

-- what is below two (above two) elements stays so further down (up)
down₂ up₂ : Lemma
down₂ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q r x y → q <ⱽ r & r <ⱽ x ∧ⱽ r <ⱽ y ⟹ q <ⱽ x ∧ⱽ q <ⱽ y) refl
  λ q r x y (q<r , (r<x , r<y)) → Q.<-trans q<r r<x , Q.<-trans q<r r<y
up₂ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q r x y → r <ⱽ q & x <ⱽ r ∧ⱽ y <ⱽ r ⟹ x <ⱽ q ∧ⱽ y <ⱽ q) refl
  λ q r x y (r<q , (x<r , y<r)) → Q.<-trans x<r r<q , Q.<-trans y<r r<q

-- the same for the four corners
below-down above-up : Lemma
below-down = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q r a b c d → q <ⱽ r & Belowⱽ r a b c d ⟹ Belowⱽ q a b c d)
  (λ { q r a b c d q<r (r<a· , r<b·) → do
    q<a· ← get down₂ q<r r<a·
    q<b· ← get down₂ q<r r<b·
    done (q<a· , q<b·) })
  qed
above-up = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q r a b c d → r <ⱽ q & Aboveⱽ r a b c d ⟹ Aboveⱽ q a b c d)
  (λ { q r a b c d r<q (a·<r , b·<r) → do
    a·<q ← get up₂ r<q a·<r
    b·<q ← get up₂ r<q b·<r
    done (a·<q , b·<q) })
  qed

-- the corners have a lower (upper) bound, from two at a time
below-all above-all : Lemma
below-all = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ) (λ a b c d → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] Belowⱽ q a b c d)
  (λ { a b c d → do
    (m , m<a·)      ← get lower₂
    (n , n<b·)      ← get lower₂
    (q , q<m , q<n) ← get lower₂
    q<a·            ← get down₂ q<m m<a·
    q<b·            ← get down₂ q<n n<b·
    done (q , q<a· , q<b·) })
  qed
above-all = prove (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ) (λ a b c d → ⊤ⱽ ⟹ ∃[ q ∶ Qᶜ ] Aboveⱽ q a b c d)
  (λ { a b c d → do
    (m , a·<m)      ← get upper₂
    (n , b·<n)      ← get upper₂
    (q , m<q , n<q) ← get upper₂
    a·<q            ← get up₂ m<q a·<m
    b·<q            ← get up₂ n<q b·<n
    done (q , a·<q , b·<q) })
  qed

-- s t is above (below) whatever is below (above) all four corners
interior-loⱽ interior-hiⱽ : Lemma
interior-loⱽ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q a b c d s t → a <ⱽ s ∧ⱽ s <ⱽ b & c <ⱽ t ∧ⱽ t <ⱽ d & Belowⱽ q a b c d ⟹ q <ⱽ s ‵· t) refl
  λ q a b c d s t ((as , sb) , (ct , td) , ((ac , ad) , (bc , bd))) →
    B.interior-lo as sb ct td ac ad bc bd
interior-hiⱽ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q a b c d s t → a <ⱽ s ∧ⱽ s <ⱽ b & c <ⱽ t ∧ⱽ t <ⱽ d & Aboveⱽ q a b c d ⟹ s ‵· t <ⱽ q) refl
  λ q a b c d s t ((as , sb) , (ct , td) , ((ac , ad) , (bc , bd))) →
    B.interior-hi as sb ct td ac ad bc bd

-- below (above) any four bounds there is still room
below₄ above₄ : Lemma
below₄ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q w x y z → (q <ⱽ w ∧ⱽ q <ⱽ x) ∧ⱽ (q <ⱽ y ∧ⱽ q <ⱽ z) ⟹
    ∃[ r ∶ Qᶜ ] (q <ⱽ r ∧ⱽ ((r <ⱽ w ∧ⱽ r <ⱽ x) ∧ⱽ (r <ⱽ y ∧ⱽ r <ⱽ z)))) refl
  λ q w x y z ((a , b) , (c , d)) →
    pureᴸ (B.below₄ (Q.<-stable id a) (Q.<-stable id b) (Q.<-stable id c) (Q.<-stable id d))
above₄ = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q w x y z → (w <ⱽ q ∧ⱽ x <ⱽ q) ∧ⱽ (y <ⱽ q ∧ⱽ z <ⱽ q) ⟹
    ∃[ r ∶ Qᶜ ] (((w <ⱽ r ∧ⱽ x <ⱽ r) ∧ⱽ (y <ⱽ r ∧ⱽ z <ⱽ r)) ∧ⱽ r <ⱽ q)) refl
  λ q w x y z ((a , b) , (c , d)) →
    pureᴸ (B.above₄ (Q.<-stable id a) (Q.<-stable id b) (Q.<-stable id c) (Q.<-stable id d))

------------------------------------------------------------------------
-- Boxes

-- the ends of the two intervals (a , b) and (c , d) of a box
lo₁ hi₁ lo₂ hi₂ : Tmⱽ Q⁴ → Tmⱽ Qᶜ
lo₁ w = (π₁ ∘ π₁) ⊚ w
hi₁ w = (π₂ ∘ π₁) ⊚ w
lo₂ w = (π₁ ∘ π₂) ⊚ w
hi₂ w = (π₂ ∘ π₂) ⊚ w

private
  -- the ends of the box ⟨⟨a,b⟩,⟨c,d⟩⟩
  module Ends {Δ} (a b c d : Δ ⇒ Qᶜ) where
    w : Δ ⇒ Q⁴
    w = ⟨ ⟨ a , b ⟩ , ⟨ c , d ⟩ ⟩
    eA : (π₁ ∘ π₁) ∘ w ≈ a
    eA = pullʳ project₁ ○ project₁
    eB : (π₂ ∘ π₁) ∘ w ≈ b
    eB = pullʳ project₁ ○ project₂
    eC : (π₁ ∘ π₂) ∘ w ≈ c
    eC = pullʳ project₂ ○ project₁
    eD : (π₂ ∘ π₂) ∘ w ≈ d
    eD = pullʳ project₂ ○ project₂

  mem : ∀ {Γ Δ} (φ : Sub (Γ ×ᶜ Qᶜ)) {g : Δ ⇒ Γ} {x y : Δ ⇒ Qᶜ} →
        y ≈ x → ⟨ g , x ⟩ ⊩ φ → ⟨ g , y ⟩ ⊩ φ
  mem φ ey m = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ Equiv.refl (⟺ ey)) m

module ProductFacts {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) where
  private
    L U : Sub (Γ ×ᶜ Qᶜ)
    L = MulLₛ L₁ U₁ L₂ U₂
    U = MulUₛ L₁ U₁ L₂ U₂
    module Lo = Lower L₁ U₁ L₂ U₂
    module Up = Upper L₁ U₁ L₂ U₂

  -- a box around the point p
  Boxⱽ : Tmⱽ Γ → (a b c d : Tmⱽ Qᶜ) → Fmⱽ
  Boxⱽ p a b c d = (L₁ [ p , a ] ∧ⱽ U₁ [ p , b ]) ∧ⱽ (L₂ [ p , c ] ∧ⱽ U₂ [ p , d ])

  -- a member of L or U splits into a box and its corner inequalities,
  -- and these join to a member
  splitL joinL splitU joinU : Lemma
  splitL = fact (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] ⟹
    ∃[ w ∶ Q⁴ ] (Boxⱽ p (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) ∧ⱽ Belowⱽ q (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w))) refl
    λ p q h →
      let (k , box a b c d a∈ b∈ c∈ d∈ , (ac , ad) , (bc , bd)) = Lo.Mul-elim p q h
          open Ends a b c d
          corner : ∀ {x y u v} → u ≈ x → v ≈ y →
                   q ∘ cover k Q.< x Q.· y → q ∘ cover k Q.< u Q.· v
          corner ex ey = Q.<-resp-≈ Equiv.refl (QH.*-cong _ (⟺ ex) (⟺ ey))
      in k ▸ (w , ((mem L₁ eA a∈ , mem U₁ eB b∈) , (mem L₂ eC c∈ , mem U₂ eD d∈))
                , ((corner eA eC ac , corner eA eD ad) , (corner eB eC bc , corner eB eD bd)))
  joinL = fact (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p q a b c d → Boxⱽ p a b c d & Belowⱽ q a b c d ⟹ L [ p , q ]) refl
    λ p q a b c d (((a∈ , b∈) , (c∈ , d∈)) , below) →
      Lo.Mul-intro p q (box a b c d a∈ b∈ c∈ d∈) below
  splitU = fact (∙ ▹ Γ ▹ Qᶜ) (λ p q → U [ p , q ] ⟹
    ∃[ w ∶ Q⁴ ] (Boxⱽ p (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) ∧ⱽ Aboveⱽ q (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w))) refl
    λ p q h →
      let (k , box a b c d a∈ b∈ c∈ d∈ , (ac , ad) , (bc , bd)) = Up.Mul-elim p q h
          open Ends a b c d
          corner : ∀ {x y u v} → u ≈ x → v ≈ y →
                   x Q.· y Q.< q ∘ cover k → u Q.· v Q.< q ∘ cover k
          corner ex ey = Q.<-resp-≈ (QH.*-cong _ (⟺ ex) (⟺ ey)) Equiv.refl
      in k ▸ (w , ((mem L₁ eA a∈ , mem U₁ eB b∈) , (mem L₂ eC c∈ , mem U₂ eD d∈))
                , ((corner eA eC ac , corner eA eD ad) , (corner eB eC bc , corner eB eD bd)))
  joinU = fact (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p q a b c d → Boxⱽ p a b c d & Aboveⱽ q a b c d ⟹ U [ p , q ]) refl
    λ p q a b c d (((a∈ , b∈) , (c∈ , d∈)) , above) →
      Up.Mul-intro p q (box a b c d a∈ b∈ c∈ d∈) above
