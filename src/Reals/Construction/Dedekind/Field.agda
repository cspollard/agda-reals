{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the Dedekind reals are an Archimedean ordered field object.
--
-- The order laws come from Construction/Dedekind/Order, the field laws
-- from Positive (·-pos), Inverse (#⇒invertible) and Apart
-- (invertible⇒#). Archimedean: x is below some q ∈ U x, which is below
-- some n · 1 in ℚ, and ⌜_⌝ᴰ commutes with n ↦ n · 1.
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

module Reals.Construction.Dedekind.Field
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; IsOrderedField; OrderedField; module Relations)
open NO cartesian pnno using (fromℕᴿ; fromℕᴿ-natural)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Addition regular extensive pnno heyting isRationals PQ
  using (+ᴰ-via-add)
open import Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
  using (·ᴰ-via-mul)
open import Reals.Construction.Dedekind.Negation regular extensive pnno heyting isRationals PQ
  using (0<1ᴰ)
open import Reals.Construction.Dedekind.Group regular extensive pnno heyting isRationals PQ
  using (+ᴰ-mono-<)
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ
  using (<ₛ; _<_; between; <-asym; <-cotrans) renaming (≤-antisym to ≤ᴰ-antisym)
open import Reals.Construction.Dedekind.Positive regular extensive pnno heyting isRationals PQ
  using (·ᴰ-pos)
open import Reals.Construction.Dedekind.CommRing regular extensive pnno heyting isRationals PQ
  using (ringᴰ; 0ᴰ!; 1ᴰ!; ⌜id⌝; ⌜⌝⇒)
open import Reals.Construction.Dedekind.Apart regular extensive pnno heyting isRationals PQ
  using (#ₛ; invertible⇒#ᴰ)
open import Reals.Construction.Dedekind.Inverse regular extensive pnno heyting isRationals PQ
  using (#⇒invertibleᴰ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module R = CommutativeRing ringᴰ
  Qᶜ = ℚ.Carrier

  variable
    Γ : Obj

  -- moving between the ring's constants and the rational cuts
  <-resp : ∀ {x x′ y y′ : Γ ⇒ ℝᴰ} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
  <-resp ex ey = ⊩-resp-≈ {φ = <ₛ} (⟨⟩-cong₂ ex ey)

------------------------------------------------------------------------
-- The ordered field

isOrderedFieldᴰ : IsOrderedField ringᴰ
isOrderedFieldᴰ = record
  { <ₛ           = <ₛ
  ; <-asym       = <-asym
  ; <-cotrans    = <-cotrans
  ; ≤-antisym    = λ { (mk≤ f) (mk≤ h) → ≤ᴰ-antisym f h }
  ; 0<1          = <-resp (⟺ 0ᴰ!) (⟺ 1ᴰ!) 0<1ᴰ
  ; +-mono-<     = λ {_} {x} {y} z p → <-resp (⟺ (+ᴰ-via-add x z)) (⟺ (+ᴰ-via-add y z)) (+ᴰ-mono-< z p)
  ; ·-pos        = λ {_} {x} {y} p q → <-resp (⟺ 0ᴰ!) (⟺ (·ᴰ-via-mul x y))
                     (·ᴰ-pos (<-resp 0ᴰ! refl p) (<-resp 0ᴰ! refl q))
  ; #⇒invertible = #⇒invertibleᴰ
  ; invertible⇒# = λ {_} {x} {y} eq → ⊩-resp-≈ {φ = #ₛ} (⟨⟩-cong₂ refl (⟺ 0ᴰ!))
                     (invertible⇒#ᴰ (⟺ (·ᴰ-via-mul x y) ○ eq ○ 1ᴰ!))
  }
  where open Relations ringᴰ <ₛ using (mk≤)

orderedFieldᴰ : OrderedField
orderedFieldᴰ = record { commutativeRing = ringᴰ ; isOrderedField = isOrderedFieldᴰ }

------------------------------------------------------------------------
-- Archimedean

-- ⌜ n · 1 ⌝ᴰ = n · 1
⌜fromℕ⌝ : ∀ (n : Γ ⇒ _) → ⌜ fromℕᴿ ℚ ∘ n ⌝ᴰ ≈ fromℕᴿ ringᴰ ∘ n
⌜fromℕ⌝ n = ⟺ (⌜id⌝ (fromℕᴿ ℚ ∘ n)) ○ sym-assoc ○ (fromℕᴿ-natural ⌜⌝⇒ ⟩∘⟨refl)

isArchimedeanᴰ : S.IsArchimedean orderedFieldᴰ
isArchimedeanᴰ = record { archimedean = arch }
  where
  arch : ∀ {Γ} (x : Γ ⇒ ℝᴰ) → Σ[ c ∈ Cover Γ ] Σ[ n ∈ Γ′ c ⇒ _ ] x ∘ cover c < S.⌜_⌝ℕ orderedFieldᴰ n
  arch {Γ} x = go (S.IsCut.inhabitedU (isCut x))
    where
    go : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ upper (cutOf x) →
         Σ[ c ∈ Cover Γ ] Σ[ n ∈ Γ′ c ⇒ _ ] x ∘ cover c < S.⌜_⌝ℕ orderedFieldᴰ n
    go (c , q , q∈) = go′ (Ordered.archimedean isRationals q)
      where
      go′ : Σ[ n ∈ Γ′ c ⇒ _ ] q ℚo.< fromℕᴿ ℚ ∘ n →
            Σ[ c ∈ Cover Γ ] Σ[ n ∈ Γ′ c ⇒ _ ] x ∘ cover c < S.⌜_⌝ℕ orderedFieldᴰ n
      go′ (n , q<n) = c , n , <-resp identityʳ (identityʳ ○ ⌜fromℕ⌝ n)
        (between (x ∘ cover c) ⌜ fromℕᴿ ℚ ∘ n ⌝ᴰ id q
          (from (upper-∘ x (cover c) id q) (⊩-resp-≈ {φ = upper (cutOf x)} (⟨⟩-cong₂ (⟺ identityʳ) refl) q∈))
          (from (lower-⌜⌝ (fromℕᴿ ℚ ∘ n) id q) (ℚo.<-resp-≈ refl (⟺ identityʳ) q<n)))
