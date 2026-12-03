{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product formula for cuts (M7; HoTT book §11.2.1, the box/corner
-- form of multiplication):
--
--   L× = { q | ∃ a b c d. a ∈ L₁, b ∈ U₁, c ∈ L₂, d ∈ U₂,
--                         q < ac, q < ad, q < bc, q < bd }
--   U× = { q | ∃ a b c d. (the same box), ac < q, ad < q, bc < q, bd < q }
--
-- Both are instances of one formula, in which `rel q p` places q and the
-- corner product p in the order: ⟨ q , p ⟩ for L×, ⟨ p , q ⟩ for U×.
-- The formula is opaque, with an introduction and an elimination rule
-- in terms of external boxes. That the product is a cut is in
-- Properties.ProductCut.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Product
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Data.Unit.Polymorphic.Base using (tt)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; ‵⟨_,_⟩; _⊚_)
open import Categories.Internal.Formula regular extensive
  using (∙; _▹_; Tmᶠ; Env; _⟨_⟩ᵗ; Fm; _⊨_; Var; var; ∃ⁿ; _∧ᶠ_; _∈ᶠ_; ⟦_⟧ᶠ; sound)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; swap; swap∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- Boxes: a ∈ L₁, b ∈ U₁, c ∈ L₂, d ∈ U₂ at a stage

record Box {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) {Δ} (g : Δ ⇒ Γ) : Set (o ⊔ ℓ ⊔ e) where
  constructor box
  field
    a b c d : Δ ⇒ Qᶜ
    a∈ : ⟨ g , a ⟩ ⊩ L₁
    b∈ : ⟨ g , b ⟩ ⊩ U₁
    c∈ : ⟨ g , c ⟩ ⊩ L₂
    d∈ : ⟨ g , d ⟩ ⊩ U₂

-- The four corners of a box each in relation R to q.
module _ (R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)) where
  Corners : ∀ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)} {Δ} {g : Δ ⇒ Γ} →
            Δ ⇒ Qᶜ → Box L₁ U₁ L₂ U₂ g → Set (ℓ ⊔ e)
  Corners q (box a b c d _ _ _ _) =
    (R q (a ℚ.· c) × R q (a ℚ.· d)) × (R q (b ℚ.· c) × R q (b ℚ.· d))

------------------------------------------------------------------------
-- The formula

Q⁴ : Obj
Q⁴ = (Qᶜ ×ᶜ Qᶜ) ×ᶜ (Qᶜ ×ᶜ Qᶜ)

module Formula {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ))
  (rel : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ)
  (rel-cong : ∀ {W} {x x′ y y′ : W ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → rel x y ≈ rel x′ y′)
  -- the same pairing on terms, agreeing with rel at every environment
  (relᵗ : ∀ {Ξ} → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ (Qᶜ ×ᶜ Qᶜ))
  (rel-sound : ∀ {Ξ Δ} (s t : Tmᶠ Ξ Qᶜ) (ρ : Env Δ Ξ) → relᵗ s t ⟨ ρ ⟩ᵗ ≈ rel (s ⟨ ρ ⟩ᵗ) (t ⟨ ρ ⟩ᵗ))
  where

  R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
  R x y = rel x y ⊩ ℚo.<ₛ

  private
    infix 5 _⋈_
    _⋈_ : ∀ {Ξ} → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ Qᶜ → Fm Ξ
    s ⋈ t = relᵗ s t ∈ᶠ ℚo.<ₛ

    πa πb πc πd : Q⁴ ⇒ Qᶜ
    πa = π₁ ∘ π₁
    πb = π₂ ∘ π₁
    πc = π₁ ∘ π₂
    πd = π₂ ∘ π₂

    a b c d : ∀ {Ξ} → Tmᶠ Ξ Q⁴ → Tmᶠ Ξ Qᶜ
    a w = πa ⊚ w
    b w = πb ⊚ w
    c w = πc ⊚ w
    d w = πd ⊚ w

    γ : Var 0
    γ = var 0
    q : Var 1
    q = var 1

  Mulᶠ : Fm (∙ ▹ Γ ▹ Qᶜ)
  Mulᶠ = ∃ᶠ[ w ∶ Q⁴ ]
       ( (‵⟨ γ , a w ⟩ ∈ᶠ L₁ ∧ᶠ ‵⟨ γ , b w ⟩ ∈ᶠ U₁) ∧ᶠ (‵⟨ γ , c w ⟩ ∈ᶠ L₂ ∧ᶠ ‵⟨ γ , d w ⟩ ∈ᶠ U₂) )
    ∧ᶠ ( (q ⋈ a w ℚ.‵· c w ∧ᶠ q ⋈ a w ℚ.‵· d w) ∧ᶠ (q ⋈ b w ℚ.‵· c w ∧ᶠ q ⋈ b w ℚ.‵· d w) )

  private
    Ξ₄ = ∙ ▹ Γ ▹ Qᶜ ▹ Q⁴

    -- a corner at an environment, up to ≈ in its components
    corner : ∀ {Δ} (s t : Tmᶠ Ξ₄ Qᶜ) (ρ : Env Δ Ξ₄) {x y : Δ ⇒ Qᶜ} →
             s ⟨ ρ ⟩ᵗ ≈ x → t ⟨ ρ ⟩ᵗ ≈ y → R x y → ρ ⊨ s ⋈ t
    corner s t ρ es et r = ⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ (rel-sound s t ρ ○ rel-cong es et)) r

    uncorner : ∀ {Δ} (s t : Tmᶠ Ξ₄ Qᶜ) (ρ : Env Δ Ξ₄) → ρ ⊨ s ⋈ t → R (s ⟨ ρ ⟩ᵗ) (t ⟨ ρ ⟩ᵗ)
    uncorner s t ρ = ⊩-resp-≈ {φ = ℚo.<ₛ} (rel-sound s t ρ)

  opaque
    Mulₛ : Sub (Γ ×ᶜ Qᶜ)
    Mulₛ = ⟦ Mulᶠ ⟧ᶠ

    Mul-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (B : Box L₁ U₁ L₂ U₂ g) →
                Corners R q B → ⟨ g , q ⟩ ⊩ Mulₛ
    Mul-intro {Δ} g q B@(box a b c d a∈ b∈ c∈ d∈) ((rac , rad) , (rbc , rbd)) =
      from (sound Mulᶠ ((tt , g) , q)) (pureᴸ (w
        , ( (mem L₁ eA a∈ , mem U₁ eB b∈) , (mem L₂ eC c∈ , mem U₂ eD d∈) )
        , ( (cor πa πc eA eC rac , cor πa πd eA eD rad)
          , (cor πb πc eB eC rbc , cor πb πd eB eD rbd) )))
      where
      w : Δ ⇒ Q⁴
      w = ⟨ ⟨ a , b ⟩ , ⟨ c , d ⟩ ⟩
      ρ : Env Δ Ξ₄
      ρ = ((tt , g ∘ id) , q ∘ id) , w
      eA : πa ∘ w ≈ a
      eA = pullʳ project₁ ○ project₁
      eB : πb ∘ w ≈ b
      eB = pullʳ project₁ ○ project₂
      eC : πc ∘ w ≈ c
      eC = pullʳ project₂ ○ project₁
      eD : πd ∘ w ≈ d
      eD = pullʳ project₂ ○ project₂
      mem : ∀ φ {X : Q⁴ ⇒ Qᶜ} {x} → X ∘ w ≈ x → ⟨ g , x ⟩ ⊩ φ → ⟨ g ∘ id , X ∘ w ⟩ ⊩ φ
      mem φ ex m = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ identityʳ) (⟺ ex)) m
      cor : ∀ (X Y : Q⁴ ⇒ Qᶜ) {x y} → X ∘ w ≈ x → Y ∘ w ≈ y → R q (x ℚ.· y) →
            ρ ⊨ var 1 ⋈ (X ⊚ var 2) ℚ.‵· (Y ⊚ var 2)
      cor X Y ex ey = corner (var 1) ((X ⊚ var 2) ℚ.‵· (Y ⊚ var 2)) ρ identityʳ (QH.*-cong Δ ex ey)

    Mul-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Mulₛ →
               Σ[ c ∈ Cover Δ ] Σ[ B ∈ Box L₁ U₁ L₂ U₂ (g ∘ cover c) ] Corners R (q ∘ cover c) B
    Mul-elim g q h =
      let (k ▸ (w , ((a∈ , b∈) , (c∈ , d∈)) , ((rac , rad) , (rbc , rbd))))
            = to (sound Mulᶠ ((tt , g) , q)) h
          ρ = ((tt , g ∘ cover k) , q ∘ cover k) , w
          un : ∀ (X Y : Q⁴ ⇒ Qᶜ) → ρ ⊨ var 1 ⋈ (X ⊚ var 2) ℚ.‵· (Y ⊚ var 2) →
               R (q ∘ cover k) ((X ∘ w) ℚ.· (Y ∘ w))
          un X Y = uncorner (var 1) ((X ⊚ var 2) ℚ.‵· (Y ⊚ var 2)) ρ
      in k , box (πa ∘ w) (πb ∘ w) (πc ∘ w) (πd ∘ w) a∈ b∈ c∈ d∈
           , ((un πa πc rac , un πa πd rad) , (un πb πc rbc , un πb πd rbd))

------------------------------------------------------------------------
-- The lower and upper formulas

private
  lo : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ
  lo x y = ⟨ x , y ⟩
  hi : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ
  hi x y = ⟨ y , x ⟩

module Lower {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) =
  Formula L₁ U₁ L₂ U₂ lo (λ p q → ⟨⟩-cong₂ p q) ‵⟨_,_⟩ (λ _ _ _ → refl)
module Upper {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) =
  Formula L₁ U₁ L₂ U₂ hi (λ p q → ⟨⟩-cong₂ q p) (λ s t → ‵⟨ t , s ⟩) (λ _ _ _ → refl)

MulLₛ MulUₛ : ∀ {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) → Sub (Γ ×ᶜ Qᶜ)
MulLₛ L₁ U₁ L₂ U₂ = Lower.Mulₛ L₁ U₁ L₂ U₂
MulUₛ L₁ U₁ L₂ U₂ = Upper.Mulₛ L₁ U₁ L₂ U₂

-- q below (above) every corner
Below Above : ∀ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)} {Δ} {g : Δ ⇒ Γ} →
              Δ ⇒ Qᶜ → Box L₁ U₁ L₂ U₂ g → Set (ℓ ⊔ e)
Below = Corners (λ x y → x ℚo.< y)
Above = Corners (λ x y → y ℚo.< x)
