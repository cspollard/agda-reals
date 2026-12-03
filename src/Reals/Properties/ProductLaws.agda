{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Laws of the product of cuts (M7), as one inclusion on each side
-- (Properties.CutIncl turns these into equalities):
--   1 · x : a < 1 < b and q below the corners of (a, b) × (c, d);
--           round c up to t ∈ L x, then q < 1 · t = t (interpolation).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.ProductLaws
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Product regular extensive pnno isRationals
  using (Box; box; Below; Above; MulLₛ; MulUₛ; module Lower; module Upper)
open import Reals.Properties.CutIncl regular extensive pnno isRationals using (_⊆_)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qf = Ordered.orderedField isRationals
  Qᶜ = ℚ.Carrier

open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (interior-lo; interior-hi)

private
  -- a product moved along a map
  ·∘ : ∀ {X Y} {p : X ⇒ Qᶜ} (x y : X ⇒ Qᶜ) (k : Y ⇒ X) → p ℚo.< x ℚ.· y → p ∘ k ℚo.< x ∘ k ℚ.· y ∘ k
  ·∘ x y k lt = ℚo.<-resp-≈ refl (ℚ.∘-· x y k) (ℚo.<-stable k lt)

  ∘· : ∀ {X Y} {p : X ⇒ Qᶜ} (x y : X ⇒ Qᶜ) (k : Y ⇒ X) → x ℚ.· y ℚo.< p → x ∘ k ℚ.· y ∘ k ℚo.< p ∘ k
  ∘· x y k lt = ℚo.<-resp-≈ (ℚ.∘-· x y k) refl (ℚo.<-stable k lt)

------------------------------------------------------------------------
-- 1 · x

module _ {Γ} {L₁ U₁ L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U)
  (one-L : ∀ {D} (g : D ⇒ Γ) (r : D ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ L₁ → r ℚo.< ℚ.1#)
  (one-U : ∀ {D} (g : D ⇒ Γ) (r : D ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ U₁ → ℚ.1# ℚo.< r) where

  oneL : MulLₛ L₁ U₁ L U ⊆ L
  oneL {D} g q m = go (Lower.Mul-elim L₁ U₁ L U g q m)
    where
    go : Σ[ c ∈ Cover D ] Σ[ B ∈ Box L₁ U₁ L U (g ∘ cover c) ] Below (q ∘ cover c) B → ⟨ g , q ⟩ ⊩ L
    go (c , box a b x d a∈ b∈ x∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
      ⊩-local {a = ⟨ g , q ⟩} {φ = L} c (⊩-resp-≈ {φ = L} (⟺ ⟨⟩∘) (go₂ (to (roundedL ic (g ∘ C) x) x∈)))
      where
      C : Γ′ c ⇒ D
      C = cover c
      go₂ : Σ[ c′ ∈ Cover (Γ′ c) ] Σ[ t ∈ Γ′ c′ ⇒ Qᶜ ] (x ∘ cover c′ ℚo.< t × ⟨ (g ∘ C) ∘ cover c′ , t ⟩ ⊩ L) →
            ⟨ g ∘ C , q ∘ C ⟩ ⊩ L
      go₂ (c′ , t , x<t , tL) =
        ⊩-local {a = ⟨ g ∘ C , q ∘ C ⟩} {φ = L} c′
          (⊩-resp-≈ {φ = L} (⟺ ⟨⟩∘) (Cuts.L-down ic ((g ∘ C) ∘ K) tL q<t))
        where
        K : Γ′ c′ ⇒ Γ′ c
        K = cover c′
        q<t : (q ∘ C) ∘ K ℚo.< t
        q<t = ℚo.<-resp-≈ refl (QH.*-identityˡ (Γ′ c′) t)
          (interior-lo (one-L ((g ∘ C) ∘ K) (a ∘ K) (Cuts.⊩-later {φ = L₁} K a∈))
                       (one-U ((g ∘ C) ∘ K) (b ∘ K) (Cuts.⊩-later {φ = U₁} K b∈))
                       x<t (Cuts.L<U ic ((g ∘ C) ∘ K) tL (Cuts.⊩-later {φ = U} K d∈))
                       (·∘ a x K p₁) (·∘ a d K p₂) (·∘ b x K p₃) (·∘ b d K p₄))

  oneU : MulUₛ L₁ U₁ L U ⊆ U
  oneU {D} g q m = go (Upper.Mul-elim L₁ U₁ L U g q m)
    where
    go : Σ[ c ∈ Cover D ] Σ[ B ∈ Box L₁ U₁ L U (g ∘ cover c) ] Above (q ∘ cover c) B → ⟨ g , q ⟩ ⊩ U
    go (c , box a b x d a∈ b∈ x∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
      ⊩-local {a = ⟨ g , q ⟩} {φ = U} c (⊩-resp-≈ {φ = U} (⟺ ⟨⟩∘) (go₂ (to (roundedU ic (g ∘ C) d) d∈)))
      where
      C : Γ′ c ⇒ D
      C = cover c
      go₂ : Σ[ c′ ∈ Cover (Γ′ c) ] Σ[ t ∈ Γ′ c′ ⇒ Qᶜ ] (t ℚo.< d ∘ cover c′ × ⟨ (g ∘ C) ∘ cover c′ , t ⟩ ⊩ U) →
            ⟨ g ∘ C , q ∘ C ⟩ ⊩ U
      go₂ (c′ , t , t<d , tU) =
        ⊩-local {a = ⟨ g ∘ C , q ∘ C ⟩} {φ = U} c′
          (⊩-resp-≈ {φ = U} (⟺ ⟨⟩∘) (Cuts.U-up ic ((g ∘ C) ∘ K) tU t<q))
        where
        K : Γ′ c′ ⇒ Γ′ c
        K = cover c′
        t<q : t ℚo.< (q ∘ C) ∘ K
        t<q = ℚo.<-resp-≈ (QH.*-identityˡ (Γ′ c′) t) refl
          (interior-hi (one-L ((g ∘ C) ∘ K) (a ∘ K) (Cuts.⊩-later {φ = L₁} K a∈))
                       (one-U ((g ∘ C) ∘ K) (b ∘ K) (Cuts.⊩-later {φ = U₁} K b∈))
                       (Cuts.L<U ic ((g ∘ C) ∘ K) (Cuts.⊩-later {φ = L} K x∈) tU) t<d
                       (∘· a x K p₁) (∘· a d K p₂) (∘· b x K p₃) (∘· b d K p₄))
