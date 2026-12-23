{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The lower and upper cuts of a product in Proof.Named: a member
-- splits into a box around the point and four corner inequalities, and
-- such a box joins to a member.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module ProductSplit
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
open import Categories.Internal.Logic regular extensive using (Sub; _⊩_; _▸_; ⊩-resp-≈; module Cover)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module OrderedField; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (MulLₛ; MulUₛ; Q⁴; box; module Lower; module Upper)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_])
open import ProductFacts regular extensive pnno isRationals

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  Qᶜ = Q.Carrier
  module QH (Δ : Obj) = CommutativeRingᴬ (ℚ.homRing Δ)

------------------------------------------------------------------------
-- The product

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

module _ {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) where
  private
    L U : Sub (Γ ×ᶜ Qᶜ)
    L = MulLₛ L₁ U₁ L₂ U₂
    U = MulUₛ L₁ U₁ L₂ U₂
    module Lo = Lower L₁ U₁ L₂ U₂
    module Up = Upper L₁ U₁ L₂ U₂

  -- a box around the point p
  Boxⱽ : Tmⱽ Γ → (a b c d : Tmⱽ Qᶜ) → Fmⱽ
  Boxⱽ p a b c d = (L₁ [ p , a ] ∧ⱽ U₁ [ p , b ]) ∧ⱽ (L₂ [ p , c ] ∧ⱽ U₂ [ p , d ])

  splitL joinL splitU joinU : Lemma
  splitL = fact (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] ⟹
    ∃[ w ∶ Q⁴ ] (Boxⱽ p (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w) ∧ⱽ Belowⱽ q (lo₁ w) (hi₁ w) (lo₂ w) (hi₂ w))) refl
    λ p q h →
      let (k , box a b c d a∈ b∈ c∈ d∈ , (ac , ad) , (bc , bd)) = Lo.Mul-elim p q h
          open Ends a b c d
          corner : ∀ {x y u v} → u ≈ x → v ≈ y →
                   q ∘ cover k ℚo.< x ℚ.· y → q ∘ cover k ℚo.< u ℚ.· v
          corner ex ey = ℚo.<-resp-≈ Equiv.refl (QH.*-cong _ (⟺ ex) (⟺ ey))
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
                   x ℚ.· y ℚo.< q ∘ cover k → u ℚ.· v ℚo.< q ∘ cover k
          corner ex ey = ℚo.<-resp-≈ (QH.*-cong _ (⟺ ex) (⟺ ey)) Equiv.refl
      in k ▸ (w , ((mem L₁ eA a∈ , mem U₁ eB b∈) , (mem L₂ eC c∈ , mem U₂ eD d∈))
                , ((corner eA eC ac , corner eA eD ad) , (corner eB eC bc , corner eB eD bd)))
  joinU = fact (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p q a b c d → Boxⱽ p a b c d & Aboveⱽ q a b c d ⟹ U [ p , q ]) refl
    λ p q a b c d (((a∈ , b∈) , (c∈ , d∈)) , above) →
      Up.Mul-intro p q (box a b c d a∈ b∈ c∈ d∈) above
