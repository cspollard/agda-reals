{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- More laws for images (Images.agda): negation and subtraction, the
-- converse of image-<, ≤ in both directions, and (given images
-- locally) inverses.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Properties.ImageLaws
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.Reals.Specification regular extensive pnno using (IsArchimedean; embed; ⌜_⌝)
open import Categories.Object.Reals.Properties.Density regular extensive pnno using (Dense; density)
open import Categories.Object.Reals.Properties.Images regular extensive pnno using (<-local; module Map)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Cover using (Γ′; cover)
open Equivalence using (to; from)
open CommutativeRing⇒ using (arr)

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ)
         (F : OrderedField) (arch : IsArchimedean F) (RF : OrderedField) (archR : IsArchimedean RF) where
  private
    module R = OrderedField RF
    module F = OrderedField F
    module ℚ = CommutativeRing ℚ
  open Map isRationals F arch RF archR
  open IsImage

  private
    -- ⌜q⌝ < −y ⇔ y < ⌜−q⌝, and −y < ⌜q⌝ ⇔ ⌜−q⌝ < y, in any ordered field.
    module Flip (G : OrderedField) where
      private
        module G = OrderedField G
        module HP (Δ : Obj) = RingProperties (CommutativeRingᴬ.ring (G.homRing Δ))
        E′ = embed isRationals G
        ⌜_⌝G : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ G.Carrier
        ⌜ q ⌝G = ⌜_⌝ isRationals G q

      flipL : ∀ {Δ} (q : Δ ⇒ Qᶜ) (y : Δ ⇒ G.Carrier) → ⌜ q ⌝G G.< G.- y ⇔ y G.< ⌜ ℚ.- q ⌝G
      flipL {Δ} q y = mk⇔
        (λ p → G.<-resp-≈ (HP.-‿involutive Δ y) (⟺ (arr-neg E′ q)) (OFP.neg-< G p))
        (λ p → G.<-resp-≈ (HP.-‿involutive Δ _) refl (OFP.neg-< G (G.<-resp-≈ refl (arr-neg E′ q) p)))

      flipU : ∀ {Δ} (q : Δ ⇒ Qᶜ) (y : Δ ⇒ G.Carrier) → G.- y G.< ⌜ q ⌝G ⇔ ⌜ ℚ.- q ⌝G G.< y
      flipU {Δ} q y = mk⇔
        (λ p → G.<-resp-≈ (⟺ (arr-neg E′ q)) (HP.-‿involutive Δ y) (OFP.neg-< G p))
        (λ p → G.<-resp-≈ refl (HP.-‿involutive Δ _) (OFP.neg-< G (G.<-resp-≈ (arr-neg E′ q) refl p)))

    module FF = Flip F
    module FR = Flip RF

  image-neg : ∀ {Γ} {x : Γ ⇒ F.Carrier} {v} → IsImage x v → IsImage (F.- x) (R.- v)
  image-neg {x = x} {v} i = record
    { below = λ g q → mk⇔
        (λ p → R.<-resp-≈ refl (⟺ (R.∘-- v g)) (from (FR.flipL q (v ∘ g))
                 (to (above i g (ℚ.- q)) (to (FF.flipL q (x ∘ g)) (F.<-resp-≈ refl (F.∘-- x g) p)))))
        (λ p → F.<-resp-≈ refl (⟺ (F.∘-- x g)) (from (FF.flipL q (x ∘ g))
                 (from (above i g (ℚ.- q)) (to (FR.flipL q (v ∘ g)) (R.<-resp-≈ refl (R.∘-- v g) p)))))
    ; above = λ g q → mk⇔
        (λ p → R.<-resp-≈ (⟺ (R.∘-- v g)) refl (from (FR.flipU q (v ∘ g))
                 (to (below i g (ℚ.- q)) (to (FF.flipU q (x ∘ g)) (F.<-resp-≈ (F.∘-- x g) refl p)))))
        (λ p → F.<-resp-≈ (⟺ (F.∘-- x g)) refl (from (FF.flipU q (x ∘ g))
                 (from (below i g (ℚ.- q)) (to (FR.flipU q (v ∘ g)) (R.<-resp-≈ (R.∘-- v g) refl p)))))
    }

  image-sub : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → IsImage (x F.- y) (v R.- w)
  image-sub i j = image-+ i (image-neg j)

  -- The converse of image-<.
  image-<⁻ : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → v R.< w → x F.< y
  image-<⁻ {Γ} {x} {y} {v} {w} i j p = go (density isRationals RF archR {x = v} {y = w} p)
    where
    go : Dense isRationals RF v w → x F.< y
    go (c ▸ (q , l , r)) = <-local F c (F.<-trans (from (above i (cover c) q) l) (from (below j (cover c) q) r))

  image-≤ : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → x F.≤ y → v R.≤ w
  image-≤ i j (F.mk≤ f) = R.mk≤ λ h p → f h (image-<⁻ (image-stable h j) (image-stable h i) p)

  image-≤⁻ : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → v R.≤ w → x F.≤ y
  image-≤⁻ i j (R.mk≤ f) = F.mk≤ λ h p → f h (image-< (image-stable h j) (image-stable h i) p)

  module _ (exists : ∀ {Γ} (x : Γ ⇒ F.Carrier) →
                     Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ] IsImage (x ∘ cover c) v) where

    -- Images of inverses are inverses.
    image-inv : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w →
                x F.· y ≈ F.1# → v R.· w ≈ R.1#
    image-inv i j xy = image-unique (image-· exists i j) (image-resp (⟺ xy) refl image-1)
