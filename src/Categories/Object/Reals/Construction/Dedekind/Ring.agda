{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the multiplicative laws of Dedekind reals. Each is one inclusion
-- of lower parts and one of upper parts (Properties.ProductLaws), which
-- Properties.CutIncl turns into an equality.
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

module Categories.Object.Reals.Construction.Dedekind.Ring
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Function.Construct.Symmetry using (⇔-sym)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Properties.ProductLocated regular extensive pnno isRationals using (IsCut-·)
open import Categories.Object.Reals.Properties.CutIncl regular extensive pnno isRationals using (incl-L; incl-U; cross-L; cross-U)
open import Categories.Object.Reals.Properties.ProductAssoc regular extensive pnno isRationals using (clash)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Reals.Properties.ProductLaws regular extensive pnno isRationals using (oneL; oneU)
open import Categories.Object.Reals.Properties.ProductDistrib regular extensive pnno isRationals using (distL; distU)
open import Categories.Object.Reals.Properties.Sum regular extensive pnno isRationals using (IsCut-+; Sum-cong)
import Categories.Object.Reals.Properties.ProductShift regular extensive pnno isRationals as Shift
open import Categories.Object.Reals.Construction.Dedekind.Addition regular extensive pnno heyting isRationals PQ
  using (_+ᴰ_; lower-+; upper-+)
open import Categories.Object.Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
  using (_·ᴰ_; lower-·; upper-·; ·ᴰ-comm; ·ᴰ-cong)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Categories.Object.Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

  refl⇔ : ∀ {χ : Sub (Γ ×ᶜ Qᶜ)} {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ χ ⇔ ⟨ g , s ⟩ ⊩ χ
  refl⇔ g s = mk⇔ (λ m → m) (λ m → m)

------------------------------------------------------------------------
-- 1 · x ≈ x ≈ x · 1

·ᴰ-identityˡ : ∀ (x : Γ ⇒ ℝᴰ) → ⌜ ℚ.1# ⌝ᴰ ·ᴰ x ≈ x
·ᴰ-identityˡ x = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-· ⌜ ℚ.1# ⌝ᴰ x g s) (incl-L icm (isCut x) l⊆ u⊆ g s))
  (λ g s → ⇔-trans (upper-· ⌜ ℚ.1# ⌝ᴰ x g s) (incl-U icm (isCut x) l⊆ u⊆ g s))
  where
  icm = IsCut-· (isCut ⌜ ℚ.1# ⌝ᴰ) (isCut x)
  oL : ∀ {D} (g : D ⇒ _) (r : D ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Lo ⌜ ℚ.1# ⌝ᴰ → r ℚo.< ℚ.1#
  oL g r m = ℚo.<-resp-≈ refl (ℚ.∘-1 g) (to (lower-⌜⌝ ℚ.1# g r) m)
  oU : ∀ {D} (g : D ⇒ _) (r : D ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Up ⌜ ℚ.1# ⌝ᴰ → ℚ.1# ℚo.< r
  oU g r m = ℚo.<-resp-≈ (ℚ.∘-1 g) refl (to (upper-⌜⌝ ℚ.1# g r) m)
  l⊆ = oneL (isCut x) oL oU
  u⊆ = oneU (isCut x) oL oU

-- x · 1 ≈ x
·ᴰ-identityʳ : ∀ (x : Γ ⇒ ℝᴰ) → x ·ᴰ ⌜ ℚ.1# ⌝ᴰ ≈ x
·ᴰ-identityʳ x = ·ᴰ-comm x ⌜ ℚ.1# ⌝ᴰ ○ ·ᴰ-identityˡ x

------------------------------------------------------------------------
-- x · (y + z) ≈ x · y + x · z

·ᴰ-distribˡ : ∀ (x y z : Γ ⇒ ℝᴰ) → x ·ᴰ (y +ᴰ z) ≈ (x ·ᴰ y) +ᴰ (x ·ᴰ z)
·ᴰ-distribˡ {Γ} x y z = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-· x (y +ᴰ z) g s)
             (⇔-trans (Shift.Lo.cong refl⇔ refl⇔ (lower-+ y z) (upper-+ y z) g s)
             (⇔-trans (⇔-sym (incl-L ic ic′ l⊆ u⊆ g s))
             (⇔-trans (Sum-cong (λ g′ s′ → ⇔-sym (lower-· x y g′ s′)) (λ g′ s′ → ⇔-sym (lower-· x z g′ s′)) g s)
                      (⇔-sym (lower-+ (x ·ᴰ y) (x ·ᴰ z) g s))))))
  (λ g s → ⇔-trans (upper-· x (y +ᴰ z) g s)
             (⇔-trans (Shift.Up.cong refl⇔ refl⇔ (lower-+ y z) (upper-+ y z) g s)
             (⇔-trans (⇔-sym (incl-U ic ic′ l⊆ u⊆ g s))
             (⇔-trans (Sum-cong (λ g′ s′ → ⇔-sym (upper-· x y g′ s′)) (λ g′ s′ → ⇔-sym (upper-· x z g′ s′)) g s)
                      (⇔-sym (upper-+ (x ·ᴰ y) (x ·ᴰ z) g s))))))
  where
  icx = isCut x
  icy = isCut y
  icz = isCut z
  ic = IsCut-+ (IsCut-· icx icy) (IsCut-· icx icz)
  ic′ = IsCut-· icx (IsCut-+ icy icz)
  l⊆ = distL icx icy icz
  u⊆ = distU icx icy icz

------------------------------------------------------------------------
-- (x · y) · z ≈ x · (y · z), from cross-disjointness of the two cuts

private
  disj : ∀ (x y z : Γ ⇒ ℝᴰ) {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) →
         ⟨ g , s ⟩ ⊩ Lo ((x ·ᴰ y) ·ᴰ z) → ⟨ g , s ⟩ ⊩ Up (x ·ᴰ (y ·ᴰ z)) → IsInitial D
  disj x y z g s m n = clash (isCut x) (isCut y) (isCut z) g s
    (to (Shift.Lo.cong (lower-· x y) (upper-· x y) refl⇔ refl⇔ g s)
        (to (lower-· (x ·ᴰ y) z g s) m))
    (to (Shift.Up.cong refl⇔ refl⇔ (lower-· y z) (upper-· y z) g s)
        (to (upper-· x (y ·ᴰ z) g s) n))

  disj′ : ∀ (x y z : Γ ⇒ ℝᴰ) {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) →
          ⟨ g , s ⟩ ⊩ Lo (x ·ᴰ (y ·ᴰ z)) → ⟨ g , s ⟩ ⊩ Up ((x ·ᴰ y) ·ᴰ z) → IsInitial D
  disj′ x y z g s m n = disj z y x g s (to (Lo-resp e₁ g s) m) (to (Up-resp e₂ g s) n)
    where
    e₁ : x ·ᴰ (y ·ᴰ z) ≈ (z ·ᴰ y) ·ᴰ x
    e₁ = ·ᴰ-comm x (y ·ᴰ z) ○ ·ᴰ-cong (·ᴰ-comm y z) refl
    e₂ : (x ·ᴰ y) ·ᴰ z ≈ z ·ᴰ (y ·ᴰ x)
    e₂ = ·ᴰ-comm (x ·ᴰ y) z ○ ·ᴰ-cong refl (·ᴰ-comm x y)

·ᴰ-assoc : ∀ (x y z : Γ ⇒ ℝᴰ) → (x ·ᴰ y) ·ᴰ z ≈ x ·ᴰ (y ·ᴰ z)
·ᴰ-assoc x y z = ℝᴰ-ext
  (λ g s → mk⇔ (cross-L icA icB (disj x y z) g s) (cross-L icB icA (disj′ x y z) g s))
  (λ g s → mk⇔ (cross-U icA icB (disj′ x y z) g s) (cross-U icB icA (disj x y z) g s))
  where
  icA = isCut ((x ·ᴰ y) ·ᴰ z)
  icB = isCut (x ·ᴰ (y ·ᴰ z))
