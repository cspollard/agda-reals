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
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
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
  (rel-∘ : ∀ {W V} (x y : W ⇒ Qᶜ) (h : V ⇒ W) → rel x y ∘ h ≈ rel (x ∘ h) (y ∘ h))
  (rel-cong : ∀ {W} {x x′ y y′ : W ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → rel x y ≈ rel x′ y′)
  where

  R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
  R x y = rel x y ⊩ ℚo.<ₛ

  W = (Γ ×ᶜ Qᶜ) ×ᶜ Q⁴

  Gm Qm Am Bm Cm Dm : W ⇒ _
  Gm = π₁ ∘ π₁
  Qm = π₂ ∘ π₁
  Am = π₁ ∘ π₁ ∘ π₂
  Bm = π₂ ∘ π₁ ∘ π₂
  Cm = π₁ ∘ π₂ ∘ π₂
  Dm = π₂ ∘ π₂ ∘ π₂

  InA InB InC InD : Sub W
  InA = ⟨ Gm , Am ⟩ ^* L₁
  InB = ⟨ Gm , Bm ⟩ ^* U₁
  InC = ⟨ Gm , Cm ⟩ ^* L₂
  InD = ⟨ Gm , Dm ⟩ ^* U₂

  BoxF : Sub W
  BoxF = (InA ∧ₛ InB) ∧ₛ (InC ∧ₛ InD)

  Rac Rad Rbc Rbd : Sub W
  Rac = rel Qm (Am ℚ.· Cm) ^* ℚo.<ₛ
  Rad = rel Qm (Am ℚ.· Dm) ^* ℚo.<ₛ
  Rbc = rel Qm (Bm ℚ.· Cm) ^* ℚo.<ₛ
  Rbd = rel Qm (Bm ℚ.· Dm) ^* ℚo.<ₛ

  CorF : Sub W
  CorF = (Rac ∧ₛ Rad) ∧ₛ (Rbc ∧ₛ Rbd)

  Body : Sub W
  Body = BoxF ∧ₛ CorF

  private
    -- pulling back along f, at an element whose image under f is known
    pull : ∀ {X} {φ : Sub X} (f : W ⇒ X) {w : Δ ⇒ W} {v : Δ ⇒ X} →
           f ∘ w ≈ v → w ⊩ f ^* φ ⇔ v ⊩ φ
    pull {φ = φ} f {w} eq = mk⇔
      (λ m → ⊩-resp-≈ {φ = φ} eq (to (⊩-^* {a = w} f {φ}) m))
      (λ m → from (⊩-^* {a = w} f {φ}) (⊩-resp-≈ {φ = φ} (⟺ eq) m))

    ∧-in : ∀ {X} {a : Δ ⇒ X} {φ ψ : Sub X} → a ⊩ φ → a ⊩ ψ → a ⊩ φ ∧ₛ ψ
    ∧-in {a = a} {φ} {ψ} p q = from (⊩-∧ {a = a} {φ = φ} {ψ = ψ}) (p , q)

    ∧-out : ∀ {X} {a : Δ ⇒ X} {φ ψ : Sub X} → a ⊩ φ ∧ₛ ψ → a ⊩ φ × a ⊩ ψ
    ∧-out {a = a} {φ} {ψ} = to (⊩-∧ {a = a} {φ = φ} {ψ = ψ})

    -- products at an element
    prod : ∀ (X Y : W ⇒ Qᶜ) {w : Δ ⇒ W} {x y : Δ ⇒ Qᶜ} →
           X ∘ w ≈ x → Y ∘ w ≈ y → (X ℚ.· Y) ∘ w ≈ x ℚ.· y
    prod X Y {w} ex ey = ℚ.∘-· X Y w ○ QH.*-cong _ ex ey

  opaque
    Mulₛ : Sub (Γ ×ᶜ Qᶜ)
    Mulₛ = ∃ₛ π₁ Body

    Mul-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (B : Box L₁ U₁ L₂ U₂ g) →
                Corners R q B → ⟨ g , q ⟩ ⊩ Mulₛ
    Mul-intro {Δ} g q B@(box a b c d a∈ b∈ c∈ d∈) ((rac , rad) , (rbc , rbd)) =
      ⊩-resp-≈ {φ = Mulₛ} project₁ (⊩-∃-intro π₁ {φ = Body} {b = w}
        (∧-in {φ = BoxF} {CorF}
          (∧-in {φ = InA ∧ₛ InB} {InC ∧ₛ InD}
            (∧-in {φ = InA} {InB} (from (pull {φ = L₁} ⟨ Gm , Am ⟩ (pr eA)) a∈) (from (pull {φ = U₁} ⟨ Gm , Bm ⟩ (pr eB)) b∈))
            (∧-in {φ = InC} {InD} (from (pull {φ = L₂} ⟨ Gm , Cm ⟩ (pr eC)) c∈) (from (pull {φ = U₂} ⟨ Gm , Dm ⟩ (pr eD)) d∈)))
          (∧-in {φ = Rac ∧ₛ Rad} {Rbc ∧ₛ Rbd}
            (∧-in {φ = Rac} {Rad} (from (pull {φ = ℚo.<ₛ} (rel Qm (Am ℚ.· Cm)) (cr Am Cm eA eC)) rac)
                                  (from (pull {φ = ℚo.<ₛ} (rel Qm (Am ℚ.· Dm)) (cr Am Dm eA eD)) rad))
            (∧-in {φ = Rbc} {Rbd} (from (pull {φ = ℚo.<ₛ} (rel Qm (Bm ℚ.· Cm)) (cr Bm Cm eB eC)) rbc)
                                  (from (pull {φ = ℚo.<ₛ} (rel Qm (Bm ℚ.· Dm)) (cr Bm Dm eB eD)) rbd)))))
      where
      w : Δ ⇒ W
      w = ⟨ ⟨ g , q ⟩ , ⟨ ⟨ a , b ⟩ , ⟨ c , d ⟩ ⟩ ⟩
      eG : Gm ∘ w ≈ g
      eG = pullʳ project₁ ○ project₁
      eQ : Qm ∘ w ≈ q
      eQ = pullʳ project₁ ○ project₂
      eA : Am ∘ w ≈ a
      eA = pullʳ (pullʳ project₂) ○ (refl⟩∘⟨ project₁) ○ project₁
      eB : Bm ∘ w ≈ b
      eB = pullʳ (pullʳ project₂) ○ (refl⟩∘⟨ project₁) ○ project₂
      eC : Cm ∘ w ≈ c
      eC = pullʳ (pullʳ project₂) ○ (refl⟩∘⟨ project₂) ○ project₁
      eD : Dm ∘ w ≈ d
      eD = pullʳ (pullʳ project₂) ○ (refl⟩∘⟨ project₂) ○ project₂
      pr : ∀ {X : W ⇒ Qᶜ} {x} → X ∘ w ≈ x → ⟨ Gm , X ⟩ ∘ w ≈ ⟨ g , x ⟩
      pr ex = ⟨⟩∘ ○ ⟨⟩-cong₂ eG ex
      cr : ∀ (X Y : W ⇒ Qᶜ) {x y} → X ∘ w ≈ x → Y ∘ w ≈ y → rel Qm (X ℚ.· Y) ∘ w ≈ rel q (x ℚ.· y)
      cr X Y ex ey = rel-∘ Qm (X ℚ.· Y) w ○ rel-cong eQ (prod X Y ex ey)

    Mul-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Mulₛ →
               Σ[ c ∈ Cover Δ ] Σ[ B ∈ Box L₁ U₁ L₂ U₂ (g ∘ cover c) ] Corners R (q ∘ cover c) B
    Mul-elim {Δ} g q h = go (to (⊩-∃ {a = ⟨ g , q ⟩} π₁ {Body}) h)
      where
      go : (Σ[ c ∈ Cover Δ ] Σ[ w ∈ Γ′ c ⇒ W ] (π₁ ∘ w ≈ ⟨ g , q ⟩ ∘ cover c × w ⊩ Body)) →
           Σ[ c ∈ Cover Δ ] Σ[ B ∈ Box L₁ U₁ L₂ U₂ (g ∘ cover c) ] Corners R (q ∘ cover c) B
      go (c , w , eq , m) =
          c
        , box (Am ∘ w) (Bm ∘ w) (Cm ∘ w) (Dm ∘ w)
              (to (pull {φ = L₁} ⟨ Gm , Am ⟩ (pr Am)) (proj₁ (∧-out {a = w} {φ = InA} {InB} (proj₁ bx))))
              (to (pull {φ = U₁} ⟨ Gm , Bm ⟩ (pr Bm)) (proj₂ (∧-out {a = w} {φ = InA} {InB} (proj₁ bx))))
              (to (pull {φ = L₂} ⟨ Gm , Cm ⟩ (pr Cm)) (proj₁ (∧-out {a = w} {φ = InC} {InD} (proj₂ bx))))
              (to (pull {φ = U₂} ⟨ Gm , Dm ⟩ (pr Dm)) (proj₂ (∧-out {a = w} {φ = InC} {InD} (proj₂ bx))))
        , ( ( to (pull {φ = ℚo.<ₛ} (rel Qm (Am ℚ.· Cm)) (cr Am Cm)) (proj₁ (∧-out {a = w} {φ = Rac} {Rad} (proj₁ co)))
            , to (pull {φ = ℚo.<ₛ} (rel Qm (Am ℚ.· Dm)) (cr Am Dm)) (proj₂ (∧-out {a = w} {φ = Rac} {Rad} (proj₁ co))) )
          , ( to (pull {φ = ℚo.<ₛ} (rel Qm (Bm ℚ.· Cm)) (cr Bm Cm)) (proj₁ (∧-out {a = w} {φ = Rbc} {Rbd} (proj₂ co)))
            , to (pull {φ = ℚo.<ₛ} (rel Qm (Bm ℚ.· Dm)) (cr Bm Dm)) (proj₂ (∧-out {a = w} {φ = Rbc} {Rbd} (proj₂ co))) ) )
        where
        C : Γ′ c ⇒ Δ
        C = cover c
        bc : w ⊩ BoxF × w ⊩ CorF
        bc = ∧-out {a = w} {φ = BoxF} {CorF} m
        bx : w ⊩ InA ∧ₛ InB × w ⊩ InC ∧ₛ InD
        bx = ∧-out {a = w} {φ = InA ∧ₛ InB} {InC ∧ₛ InD} (proj₁ bc)
        co : w ⊩ Rac ∧ₛ Rad × w ⊩ Rbc ∧ₛ Rbd
        co = ∧-out {a = w} {φ = Rac ∧ₛ Rad} {Rbc ∧ₛ Rbd} (proj₂ bc)
        eG : Gm ∘ w ≈ g ∘ C
        eG = pullʳ eq ○ pullˡ project₁
        eQ : Qm ∘ w ≈ q ∘ C
        eQ = pullʳ eq ○ pullˡ project₂
        pr : ∀ (X : W ⇒ Qᶜ) → ⟨ Gm , X ⟩ ∘ w ≈ ⟨ g ∘ C , X ∘ w ⟩
        pr X = ⟨⟩∘ ○ ⟨⟩-cong₂ eG refl
        cr : ∀ (X Y : W ⇒ Qᶜ) → rel Qm (X ℚ.· Y) ∘ w ≈ rel (q ∘ C) ((X ∘ w) ℚ.· (Y ∘ w))
        cr X Y = rel-∘ Qm (X ℚ.· Y) w ○ rel-cong eQ (ℚ.∘-· X Y w)

------------------------------------------------------------------------
-- The lower and upper formulas

private
  lo : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ
  lo x y = ⟨ x , y ⟩
  hi : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ
  hi x y = ⟨ y , x ⟩

module Lower {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) =
  Formula L₁ U₁ L₂ U₂ lo (λ x y h → ⟨⟩∘) (λ p q → ⟨⟩-cong₂ p q)
module Upper {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) =
  Formula L₁ U₁ L₂ U₂ hi (λ x y h → ⟨⟩∘) (λ p q → ⟨⟩-cong₂ q p)

MulLₛ MulUₛ : ∀ {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) → Sub (Γ ×ᶜ Qᶜ)
MulLₛ L₁ U₁ L₂ U₂ = Lower.Mulₛ L₁ U₁ L₂ U₂
MulUₛ L₁ U₁ L₂ U₂ = Upper.Mulₛ L₁ U₁ L₂ U₂

-- q below (above) every corner
Below Above : ∀ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)} {Δ} {g : Δ ⇒ Γ} →
              Δ ⇒ Qᶜ → Box L₁ U₁ L₂ U₂ g → Set (ℓ ⊔ e)
Below = Corners (λ x y → x ℚo.< y)
Above = Corners (λ x y → y ℚo.< x)
