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

module Reals.Construction.Dedekind.Ring
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Reals.Specification regular extensive pnno as S
open import Reals.Properties.Product regular extensive pnno isRationals using (MulLₛ; MulUₛ)
open import Reals.Properties.ProductLocated regular extensive pnno isRationals using (IsCut-·)
open import Reals.Properties.CutIncl regular extensive pnno isRationals using (incl-L; incl-U; cross-L; cross-U)
open import Reals.Properties.ProductAssoc regular extensive pnno isRationals using (clash)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Reals.Properties.ProductLaws regular extensive pnno isRationals using (oneL; oneU)
open import Reals.Properties.ProductDistrib regular extensive pnno isRationals using (distL; distU)
open import Reals.Properties.Sum regular extensive pnno isRationals using (Sumₛ; IsCut-+; Sum-cong)
import Reals.Properties.ProductShift regular extensive pnno isRationals as Shift
open import Reals.Construction.Dedekind.Addition regular extensive pnno heyting isRationals PQ
  using (_+ᴰ_; lower-+; upper-+)
open import Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
  using (_·ᴰ_; lower-·; upper-·; ·ᴰ-comm; ·ᴰ-cong)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

  ⇔-trans : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → A ⇔ B → B ⇔ C → A ⇔ C
  ⇔-trans f g = mk⇔ (λ x → to g (to f x)) (λ z → from f (from g z))

  ⇔-sym : ∀ {a b} {A : Set a} {B : Set b} → A ⇔ B → B ⇔ A
  ⇔-sym f = mk⇔ (from f) (to f)

  Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  Lo x = lower (cutOf x)
  Up x = upper (cutOf x)

------------------------------------------------------------------------
-- 1 · x ≈ x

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

------------------------------------------------------------------------
-- x · (y + z) ≈ x · y + x · z

·ᴰ-distribˡ : ∀ (x y z : Γ ⇒ ℝᴰ) → x ·ᴰ (y +ᴰ z) ≈ (x ·ᴰ y) +ᴰ (x ·ᴰ z)
·ᴰ-distribˡ {Γ} x y z = ℝᴰ-ext
  (λ g s → ⇔-trans (lower-· x (y +ᴰ z) g s)
             (⇔-trans (Shift.Lo.cong (≅id refl⇔) (≅id refl⇔) (≅id (lower-+ y z)) (≅id (upper-+ y z)) g s)
             (⇔-trans (⇔-sym (incl-L ic ic′ l⊆ u⊆ g s))
             (⇔-trans (Sum-cong (λ g′ s′ → ⇔-sym (lower-· x y g′ s′)) (λ g′ s′ → ⇔-sym (lower-· x z g′ s′)) g s)
                      (⇔-sym (lower-+ (x ·ᴰ y) (x ·ᴰ z) g s))))))
  (λ g s → ⇔-trans (upper-· x (y +ᴰ z) g s)
             (⇔-trans (Shift.Up.cong (≅id refl⇔) (≅id refl⇔) (≅id (lower-+ y z)) (≅id (upper-+ y z)) g s)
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
  refl⇔ : ∀ {χ : Sub (Γ ×ᶜ Qᶜ)} {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ χ ⇔ ⟨ g , s ⟩ ⊩ χ
  refl⇔ g s = mk⇔ (λ m → m) (λ m → m)
  ≅id : ∀ {φ ψ : Sub (Γ ×ᶜ Qᶜ)} → (∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ g , s ⟩ ⊩ ψ) →
        ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ id ∘ g , s ⟩ ⊩ ψ
  ≅id {ψ = ψ} e g s = mk⇔ (λ m → ⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ (⟺ identityˡ) refl) (to (e g s) m))
                         (λ m → from (e g s) (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ identityˡ refl) m))

------------------------------------------------------------------------
-- (x · y) · z ≈ x · (y · z), from cross-disjointness of the two cuts

private
  lo : ∀ {a b : Γ ⇒ ℝᴰ} → a ≈ b → ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Lo a ⇔ ⟨ g , s ⟩ ⊩ Lo b
  lo e g s = mk⇔ (lower-resp (refl⟩∘⟨ e) g s) (lower-resp (refl⟩∘⟨ ⟺ e) g s)
  hi : ∀ {a b : Γ ⇒ ℝᴰ} → a ≈ b → ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Up a ⇔ ⟨ g , s ⟩ ⊩ Up b
  hi e g s = mk⇔ (upper-resp (refl⟩∘⟨ e) g s) (upper-resp (refl⟩∘⟨ ⟺ e) g s)

  ≅id : ∀ {Γ} {φ ψ : Sub (Γ ×ᶜ Qᶜ)} → (∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ g , s ⟩ ⊩ ψ) →
        ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ id ∘ g , s ⟩ ⊩ ψ
  ≅id {ψ = ψ} e g s = mk⇔ (λ m → ⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ (⟺ identityˡ) refl) (to (e g s) m))
                         (λ m → from (e g s) (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ identityˡ refl) m))

  refl⇔ : ∀ {Γ} {χ : Sub (Γ ×ᶜ Qᶜ)} {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ χ ⇔ ⟨ g , s ⟩ ⊩ χ
  refl⇔ g s = mk⇔ (λ m → m) (λ m → m)

  disj : ∀ (x y z : Γ ⇒ ℝᴰ) {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) →
         ⟨ g , s ⟩ ⊩ Lo ((x ·ᴰ y) ·ᴰ z) → ⟨ g , s ⟩ ⊩ Up (x ·ᴰ (y ·ᴰ z)) → IsInitial D
  disj x y z g s m n = clash (isCut x) (isCut y) (isCut z) g s
    (to (Shift.Lo.cong (≅id (lower-· x y)) (≅id (upper-· x y)) (≅id refl⇔) (≅id refl⇔) g s)
        (to (lower-· (x ·ᴰ y) z g s) m))
    (to (Shift.Up.cong (≅id refl⇔) (≅id refl⇔) (≅id (lower-· y z)) (≅id (upper-· y z)) g s)
        (to (upper-· x (y ·ᴰ z) g s) n))

  disj′ : ∀ (x y z : Γ ⇒ ℝᴰ) {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) →
          ⟨ g , s ⟩ ⊩ Lo (x ·ᴰ (y ·ᴰ z)) → ⟨ g , s ⟩ ⊩ Up ((x ·ᴰ y) ·ᴰ z) → IsInitial D
  disj′ x y z g s m n = disj z y x g s (to (lo e₁ g s) m) (to (hi e₂ g s) n)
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
