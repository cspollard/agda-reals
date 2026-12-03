{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the product of two positive Dedekind reals is positive.
--
-- With 0 < a ∈ L x, b ∈ U x, 0 < c ∈ L y and d ∈ U y at one stage, every
-- corner of the box [a, b] × [c, d] is at least a · c > 0, so a rational
-- m strictly between 0 and a · c lies in L (x · y) and in U 0.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Internal.PowerObject as PO

module Reals.Construction.Dedekind.Positive
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Product regular extensive pnno isRationals using (module Lower; box)
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
  using (_·ᴰ_; lower-·)
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ
  using (<ₛ; _<_; Between; ⊩-<; between)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  Lo x = lower (cutOf x)
  Up x = upper (cutOf x)

  0ᴰ : Γ ⇒ ℝᴰ
  0ᴰ = ⌜ ℚ.0# ⌝ᴰ

  <-stable : ∀ {x y : Γ ⇒ ℝᴰ} (g : Δ ⇒ Γ) → x < y → x ∘ g < y ∘ g
  <-stable {x = x} {y} g p = ⊩-resp-≈ {φ = <ₛ} ⟨⟩∘ (⊩-stable {a = ⟨ x , y ⟩} {φ = <ₛ} g p)

  <-local : ∀ {a b : Γ ⇒ ℝᴰ} (c : Cover Γ) → a ∘ cover c < b ∘ cover c → a < b
  <-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = <ₛ} c (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) p)

  -- the elements of U 0 are the positive rationals
  pos : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Up 0ᴰ → ℚ.0# ℚo.< q
  pos g q u = ℚo.<-resp-≈ (ℚ.∘-0 g) refl (to (upper-⌜⌝ ℚ.0# g q) u)

-- x < y seen at a stage g: locally, a rational above x and below y.
between-at : ∀ {x y : Γ ⇒ ℝᴰ} {D} (g : D ⇒ Γ) → x < y →
             Σ[ c ∈ Cover D ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ]
               (⟨ g ∘ cover c , q ⟩ ⊩ Up x × ⟨ g ∘ cover c , q ⟩ ⊩ Lo y)
between-at {x = x} {y} {D} g p = go (to ⊩-< (<-stable g p))
  where
  go : Between (x ∘ g) (y ∘ g) →
       Σ[ c ∈ Cover D ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] (⟨ g ∘ cover c , q ⟩ ⊩ Up x × ⟨ g ∘ cover c , q ⟩ ⊩ Lo y)
  go (c , q , u , l) = c , q , to (upper-∘ x g (cover c) q) u , to (lower-∘ y g (cover c) q) l

-- The box argument at one stage.
pos-box : ∀ (x y : Γ ⇒ ℝᴰ) {D} (g : D ⇒ Γ) {a b c d : D ⇒ Qᶜ} →
          ℚ.0# ℚo.< a → ℚ.0# ℚo.< c →
          ⟨ g , a ⟩ ⊩ Lo x → ⟨ g , b ⟩ ⊩ Up x → ⟨ g , c ⟩ ⊩ Lo y → ⟨ g , d ⟩ ⊩ Up y →
          0ᴰ ∘ g < (x ·ᴰ y) ∘ g
pos-box x y {D} g {a} {b} {c} {d} 0<a 0<c a∈ b∈ c∈ d∈ = go (OFP.dense Qf (ℚo.·-pos 0<a 0<c))
  where
  a<b : a ℚo.< b
  a<b = Cuts.L<U (isCut x) g a∈ b∈
  c<d : c ℚo.< d
  c<d = Cuts.L<U (isCut y) g c∈ d∈
  ac<ad : a ℚ.· c ℚo.< a ℚ.· d
  ac<ad = ℚo.<-resp-≈ (QH.*-comm D c a) (QH.*-comm D d a) (OFP.·-monoʳ-< Qf 0<a c<d)
  ac<bc : a ℚ.· c ℚo.< b ℚ.· c
  ac<bc = OFP.·-monoʳ-< Qf 0<c a<b
  ad<bd : a ℚ.· d ℚo.< b ℚ.· d
  ad<bd = OFP.·-monoʳ-< Qf (ℚo.<-trans 0<c c<d) a<b

  go : Σ[ m ∈ D ⇒ Qᶜ ] (ℚ.0# ℚo.< m × m ℚo.< a ℚ.· c) → 0ᴰ ∘ g < (x ·ᴰ y) ∘ g
  go (m , 0<m , m<ac) = between 0ᴰ (x ·ᴰ y) g m
    (from (upper-⌜⌝ ℚ.0# g m) (ℚo.<-resp-≈ (⟺ (ℚ.∘-0 g)) refl 0<m))
    (from (lower-· x y g m)
      (Lower.Mul-intro (Lo x) (Up x) (Lo y) (Up y) g m (box a b c d a∈ b∈ c∈ d∈)
        ( (m<ac , ℚo.<-trans m<ac ac<ad)
        , (ℚo.<-trans m<ac ac<bc , ℚo.<-trans m<ac (ℚo.<-trans ac<ad ad<bd)) )))

------------------------------------------------------------------------
-- 0 < x, 0 < y ⇒ 0 < x · y

·ᴰ-pos : ∀ {x y : Γ ⇒ ℝᴰ} → 0ᴰ < x → 0ᴰ < y → 0ᴰ < x ·ᴰ y
·ᴰ-pos {Γ} {x} {y} px py = go₁ (to ⊩-< px)
  where
  go₁ : Between 0ᴰ x → 0ᴰ < x ·ᴰ y
  go₁ (c₁ , a , a₀ , a∈) = go₂ (between-at g₁ py)
    where
    g₁ = cover c₁

    go₂ : Σ[ c ∈ Cover (Γ′ c₁) ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g₁ ∘ cover c , q ⟩ ⊩ Up 0ᴰ × ⟨ g₁ ∘ cover c , q ⟩ ⊩ Lo y) → 0ᴰ < x ·ᴰ y
    go₂ (c₂ , c , c₀ , c∈) = go₃ (Cuts.inhabited-at (S.IsCut.inhabitedU (isCut x)) g₂)
      where
      C₂ = cover c₂
      g₂ = g₁ ∘ C₂

      go₃ : Σ[ k ∈ Cover (Γ′ c₂) ] Σ[ q ∈ Γ′ k ⇒ Qᶜ ] ⟨ g₂ ∘ cover k , q ⟩ ⊩ Up x → 0ᴰ < x ·ᴰ y
      go₃ (c₃ , b , b∈) = go₄ (Cuts.inhabited-at (S.IsCut.inhabitedU (isCut y)) g₃)
        where
        C₃ = cover c₃
        g₃ = g₂ ∘ C₃

        go₄ : Σ[ k ∈ Cover (Γ′ c₃) ] Σ[ q ∈ Γ′ k ⇒ Qᶜ ] ⟨ g₃ ∘ cover k , q ⟩ ⊩ Up y → 0ᴰ < x ·ᴰ y
        go₄ (c₄ , d , d∈) =
          <-local (((c₁ ⊙ c₂) ⊙ c₃) ⊙ c₄)
            (pos-box x y g₄ (pos g₄ a′ (L₁ {φ = Up 0ᴰ} a₀)) (pos g₄ c′ (L₂ {φ = Up 0ᴰ} c₀))
                     (L₁ {φ = Lo x} a∈) (Cuts.⊩-later {φ = Up x} C₄ b∈) (L₂ {φ = Lo y} c∈) d∈)
          where
          C₄ = cover c₄
          g₄ = g₃ ∘ C₄
          a′ = ((a ∘ C₂) ∘ C₃) ∘ C₄
          c′ = (c ∘ C₃) ∘ C₄

          L₁ : ∀ {φ} → ⟨ g₁ , a ⟩ ⊩ φ → ⟨ g₄ , a′ ⟩ ⊩ φ
          L₁ {φ} m = Cuts.⊩-later {φ = φ} C₄ (Cuts.⊩-later {φ = φ} C₃ (Cuts.⊩-later {φ = φ} C₂ m))

          L₂ : ∀ {φ} → ⟨ g₂ , c ⟩ ⊩ φ → ⟨ g₄ , c′ ⟩ ⊩ φ
          L₂ {φ} m = Cuts.⊩-later {φ = φ} C₄ (Cuts.⊩-later {φ = φ} C₃ m)
