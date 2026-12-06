{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: elements of ℝᴰ from cuts, and the rational cuts.
--
-- The rational q is the cut ({r | r < q}, {r | q < r}) (named by
-- make, Construction.Dedekind.Cut). The embedding preserves and
-- reflects < and ≤, is injective, and 0 < 1.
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

module Categories.Object.Reals.Construction.Dedekind.Rational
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
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open import Categories.Object.Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Categories.Object.Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂)
  renaming (_×_ to _×ᶜ_)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- Rational cuts

-- ℚ's strict order descends along covers.
<ℚ-local : ∀ {a b : Γ ⇒ Qᶜ} (c : Cover Γ) → a ∘ cover c ℚo.< b ∘ cover c → a ℚo.< b
<ℚ-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = ℚo.<ₛ} c (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ ⟨⟩∘) p)

Lᵠ Uᵠ : Γ ⇒ Qᶜ → Sub (Γ ×ᶜ Qᶜ)
Lᵠ q = ⟨ π₂ , q ∘ π₁ ⟩ ^* ℚo.<ₛ
Uᵠ q = ⟨ q ∘ π₁ , π₂ ⟩ ^* ℚo.<ₛ

⊩-Lᵠ : ∀ (q : Γ ⇒ Qᶜ) (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Lᵠ q ⇔ r ℚo.< q ∘ g
⊩-Lᵠ q g r = mk⇔
  (λ h → ⊩-resp-≈ {φ = ℚo.<ₛ} eq (to (⊩-^* ⟨ π₂ , q ∘ π₁ ⟩ {ℚo.<ₛ}) h))
  (λ h → from (⊩-^* ⟨ π₂ , q ∘ π₁ ⟩ {ℚo.<ₛ}) (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ eq) h))
  where
  eq : ⟨ π₂ , q ∘ π₁ ⟩ ∘ ⟨ g , r ⟩ ≈ ⟨ r , q ∘ g ⟩
  eq = ⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ project₁)

⊩-Uᵠ : ∀ (q : Γ ⇒ Qᶜ) (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Uᵠ q ⇔ q ∘ g ℚo.< r
⊩-Uᵠ q g r = mk⇔
  (λ h → ⊩-resp-≈ {φ = ℚo.<ₛ} eq (to (⊩-^* ⟨ q ∘ π₁ , π₂ ⟩ {ℚo.<ₛ}) h))
  (λ h → from (⊩-^* ⟨ q ∘ π₁ , π₂ ⟩ {ℚo.<ₛ}) (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ eq) h))
  where
  eq : ⟨ q ∘ π₁ , π₂ ⟩ ∘ ⟨ g , r ⟩ ≈ ⟨ q ∘ g , r ⟩
  eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂

isCutᵠ : ∀ (q : Γ ⇒ Qᶜ) → S.IsCut isRationals (Lᵠ q) (Uᵠ q)
isCutᵠ {Γ} q = record
  { inhabitedL = idᶜ ▸ (q ℚ.- ℚ.1# , from (⊩-Lᵠ q id (q ℚ.- ℚ.1#))
                   (ℚo.<-resp-≈ refl (⟺ identityʳ) (OFP.-1< Qf q)))
  ; inhabitedU = idᶜ ▸ (q ℚ.+ ℚ.1# , from (⊩-Uᵠ q id (q ℚ.+ ℚ.1#))
                   (ℚo.<-resp-≈ (⟺ identityʳ) refl (OFP.<+1 Qf q)))
  ; roundedL   = λ {Δ} g r → mk⇔ (λ m → rL→ g r (to (⊩-Lᵠ q g r) m)) (λ w → from (⊩-Lᵠ q g r) (rL← g r w))
  ; roundedU   = λ {Δ} g r → mk⇔ (λ m → rU→ g r (to (⊩-Uᵠ q g r) m)) (λ w → from (⊩-Uᵠ q g r) (rU← g r w))
  ; disjoint   = λ {Δ} g r l u → ℚo.<-asym (to (⊩-Lᵠ q g r) l) (to (⊩-Uᵠ q g r) u)
  ; located    = λ {Δ} g {r} {s} r<s → loc g r s (ℚo.<-cotrans r<s (q ∘ g))
  }
  where
  RndL RndU : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → Set _
  RndL {Δ} g r = Locally (λ k → Σ[ s ∈ _ ⇒ Qᶜ ] (r ∘ k ℚo.< s × ⟨ g ∘ k , s ⟩ ⊩ Lᵠ q))
  RndU {Δ} g r = Locally (λ k → Σ[ s ∈ _ ⇒ Qᶜ ] (s ℚo.< r ∘ k × ⟨ g ∘ k , s ⟩ ⊩ Uᵠ q))

  rL→ : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → r ℚo.< q ∘ g → RndL g r
  rL→ {Δ} g r p = go (OFP.dense Qf p)
    where
    go : Σ[ m ∈ Δ ⇒ Qᶜ ] (r ℚo.< m × m ℚo.< q ∘ g) → RndL g r
    go (m , r<m , m<q) = idᶜ ▸ (m , ℚo.<-resp-≈ (⟺ identityʳ) refl r<m
                       , from (⊩-Lᵠ q (g ∘ id) m) (ℚo.<-resp-≈ refl (refl⟩∘⟨ ⟺ identityʳ) m<q))

  rL← : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → RndL g r → r ℚo.< q ∘ g
  rL← g r (c ▸ (s , r<s , l)) = <ℚ-local c
    (ℚo.<-trans r<s (ℚo.<-resp-≈ refl sym-assoc (to (⊩-Lᵠ q (g ∘ cover c) s) l)))

  rU→ : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → q ∘ g ℚo.< r → RndU g r
  rU→ {Δ} g r p = go (OFP.dense Qf p)
    where
    go : Σ[ m ∈ Δ ⇒ Qᶜ ] (q ∘ g ℚo.< m × m ℚo.< r) → RndU g r
    go (m , q<m , m<r) = idᶜ ▸ (m , ℚo.<-resp-≈ refl (⟺ identityʳ) m<r
                       , from (⊩-Uᵠ q (g ∘ id) m) (ℚo.<-resp-≈ (refl⟩∘⟨ ⟺ identityʳ) refl q<m))

  rU← : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → RndU g r → q ∘ g ℚo.< r
  rU← g r (c ▸ (s , s<r , u)) = <ℚ-local c
    (ℚo.<-trans (ℚo.<-resp-≈ sym-assoc refl (to (⊩-Uᵠ q (g ∘ cover c) s) u)) s<r)

  loc : ∀ {Δ} (g : Δ ⇒ Γ) (r s : Δ ⇒ Qᶜ) →
        (Σ[ b ∈ BinaryCover Δ ] (r ∘ e₁ b ℚo.< (q ∘ g) ∘ e₁ b × (q ∘ g) ∘ e₂ b ℚo.< s ∘ e₂ b)) →
        Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , r ∘ e₁ b ⟩ ⊩ Lᵠ q × ⟨ g ∘ e₂ b , s ∘ e₂ b ⟩ ⊩ Uᵠ q)
  loc g r s (b , l , u) = b
    , from (⊩-Lᵠ q (g ∘ e₁ b) (r ∘ e₁ b)) (ℚo.<-resp-≈ refl assoc l)
    , from (⊩-Uᵠ q (g ∘ e₂ b) (s ∘ e₂ b)) (ℚo.<-resp-≈ assoc refl u)

-- The embedding of the rationals.
opaque
  ⌜_⌝ᴰ : Γ ⇒ Qᶜ → Γ ⇒ ℝᴰ
  ⌜ q ⌝ᴰ = make (Lᵠ q) (Uᵠ q) (isCutᵠ q)

  lower-⌜⌝ : ∀ (q : Γ ⇒ Qᶜ) (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) →
             ⟨ g , r ⟩ ⊩ lower (cutOf ⌜ q ⌝ᴰ) ⇔ r ℚo.< q ∘ g
  lower-⌜⌝ q g r = mk⇔ (λ m → to (⊩-Lᵠ q g r) (to (lower-make (Lᵠ q) (Uᵠ q) (isCutᵠ q) g r) m))
                       (λ p → from (lower-make (Lᵠ q) (Uᵠ q) (isCutᵠ q) g r) (from (⊩-Lᵠ q g r) p))

  upper-⌜⌝ : ∀ (q : Γ ⇒ Qᶜ) (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) →
             ⟨ g , r ⟩ ⊩ upper (cutOf ⌜ q ⌝ᴰ) ⇔ q ∘ g ℚo.< r
  upper-⌜⌝ q g r = mk⇔ (λ m → to (⊩-Uᵠ q g r) (to (upper-make (Lᵠ q) (Uᵠ q) (isCutᵠ q) g r) m))
                       (λ p → from (upper-make (Lᵠ q) (Uᵠ q) (isCutᵠ q) g r) (from (⊩-Uᵠ q g r) p))

-- Naturality in the stage.
⌜⌝-∘ : ∀ (q : Γ ⇒ Qᶜ) (h : Δ ⇒ Γ) → ⌜ q ⌝ᴰ ∘ h ≈ ⌜ q ∘ h ⌝ᴰ
⌜⌝-∘ {Γ} {Δ} q h = ℝᴰ-ext lw up
  where
  lw : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
       ⟨ g , s ⟩ ⊩ lower (cutOf (⌜ q ⌝ᴰ ∘ h)) ⇔ ⟨ g , s ⟩ ⊩ lower (cutOf ⌜ q ∘ h ⌝ᴰ)
  lw g s = mk⇔
    (λ m → from (lower-⌜⌝ (q ∘ h) g s)
             (ℚo.<-resp-≈ refl sym-assoc (to (lower-⌜⌝ q (h ∘ g) s) (to (lower-∘ ⌜ q ⌝ᴰ h g s) m))))
    (λ m → from (lower-∘ ⌜ q ⌝ᴰ h g s)
             (from (lower-⌜⌝ q (h ∘ g) s) (ℚo.<-resp-≈ refl assoc (to (lower-⌜⌝ (q ∘ h) g s) m))))
  up : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
       ⟨ g , s ⟩ ⊩ upper (cutOf (⌜ q ⌝ᴰ ∘ h)) ⇔ ⟨ g , s ⟩ ⊩ upper (cutOf ⌜ q ∘ h ⌝ᴰ)
  up g s = mk⇔
    (λ m → from (upper-⌜⌝ (q ∘ h) g s)
             (ℚo.<-resp-≈ sym-assoc refl (to (upper-⌜⌝ q (h ∘ g) s) (to (upper-∘ ⌜ q ⌝ᴰ h g s) m))))
    (λ m → from (upper-∘ ⌜ q ⌝ᴰ h g s)
             (from (upper-⌜⌝ q (h ∘ g) s) (ℚo.<-resp-≈ assoc refl (to (upper-⌜⌝ (q ∘ h) g s) m))))

-- The embedding preserves and reflects the order.
⌜⌝-mono-< : ∀ {p q : Γ ⇒ Qᶜ} → p ℚo.< q → ⌜ p ⌝ᴰ < ⌜ q ⌝ᴰ
⌜⌝-mono-< {Γ} {p} {q} lt = go (OFP.dense Qf lt)
  where
  go : Σ[ m ∈ Γ ⇒ Qᶜ ] (p ℚo.< m × m ℚo.< q) → ⌜ p ⌝ᴰ < ⌜ q ⌝ᴰ
  go (m , p<m , m<q) = from ⊩-<
    ( idᶜ ▸ (m
    , from (upper-⌜⌝ p id m) (ℚo.<-resp-≈ (⟺ identityʳ) refl p<m)
    , from (lower-⌜⌝ q id m) (ℚo.<-resp-≈ refl (⟺ identityʳ) m<q)))

⌜⌝-reflect-< : ∀ {p q : Γ ⇒ Qᶜ} → ⌜ p ⌝ᴰ < ⌜ q ⌝ᴰ → p ℚo.< q
⌜⌝-reflect-< {Γ} {p} {q} lt = go (to ⊩-< lt)
  where
  go : Between ⌜ p ⌝ᴰ ⌜ q ⌝ᴰ → p ℚo.< q
  go (c ▸ (m , u , l)) = <ℚ-local c
    (ℚo.<-trans (to (upper-⌜⌝ p (cover c) m) u) (to (lower-⌜⌝ q (cover c) m) l))

-- The zero cut.
0ᴰ : Γ ⇒ ℝᴰ
0ᴰ = ⌜ ℚ.0# ⌝ᴰ

-- ≤ on the rationals is ≤ on their cuts.
⌜⌝-mono-≤ : ∀ {p q : Γ ⇒ Qᶜ} → p ℚo.≤ q → ⌜ p ⌝ᴰ ≤ ⌜ q ⌝ᴰ
⌜⌝-mono-≤ {p = p} {q} (ℚo.mk≤ r) g lt = r g (⌜⌝-reflect-< (<-resp (⌜⌝-∘ q g) (⌜⌝-∘ p g) lt))

⌜⌝-reflect-≤ : ∀ {p q : Γ ⇒ Qᶜ} → ⌜ p ⌝ᴰ ≤ ⌜ q ⌝ᴰ → p ℚo.≤ q
⌜⌝-reflect-≤ {p = p} {q} le = ℚo.mk≤ λ g lt → le g (<-resp (⟺ (⌜⌝-∘ q g)) (⟺ (⌜⌝-∘ p g)) (⌜⌝-mono-< lt))

-- The embedding is injective.
⌜⌝-inj : ∀ {p q : Γ ⇒ Qᶜ} → ⌜ p ⌝ᴰ ≈ ⌜ q ⌝ᴰ → p ≈ q
⌜⌝-inj e = ℚo.≤-antisym (⌜⌝-reflect-≤ (≤-reflexive e)) (⌜⌝-reflect-≤ (≤-reflexive (⟺ e)))
  where
  ≤-reflexive : ∀ {Γ} {x y : Γ ⇒ ℝᴰ} → x ≈ y → x ≤ y
  ≤-reflexive e g lt = let lt′ = <-resp refl (e ⟩∘⟨refl) lt in <-asym lt′ lt′

-- 0 < 1
0<1ᴰ : ⌜ ℚ.0# {Γ} ⌝ᴰ < ⌜ ℚ.1# ⌝ᴰ
0<1ᴰ = ⌜⌝-mono-< (OFP.0<1′ Qf)
