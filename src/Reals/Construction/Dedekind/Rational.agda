{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: elements of ℝᴰ from cuts, and the rational cuts.
--
-- A cut (L, U) on Γ × ℚ, given by any two formulas, names an element
-- make L U : Γ ⇒ ℝᴰ whose lower and upper parts are L and U. The
-- rational q is the cut ({r | r < q}, {r | q < r}); the embedding
-- preserves and reflects <.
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

module Reals.Construction.Dedekind.Rational
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; unique′)
  renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier
  module PQ = PO.PowerObject PQ
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- Lower and upper parts along maps

lower-resp : ∀ {c c′ : Γ ⇒ PP} → c ≈ c′ → ∀ (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
             ⟨ g , s ⟩ ⊩ lower c → ⟨ g , s ⟩ ⊩ lower c′
lower-resp {c = c} {c′} eq g s h =
  from (⊩-lower c′ g s) (∋-resp (refl⟩∘⟨ (eq ⟩∘⟨refl)) refl (to (⊩-lower c g s) h))

upper-resp : ∀ {c c′ : Γ ⇒ PP} → c ≈ c′ → ∀ (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
             ⟨ g , s ⟩ ⊩ upper c → ⟨ g , s ⟩ ⊩ upper c′
upper-resp {c = c} {c′} eq g s h =
  from (⊩-upper c′ g s) (∋-resp (refl⟩∘⟨ (eq ⟩∘⟨refl)) refl (to (⊩-upper c g s) h))

-- The cut of x ∘ h at g is the cut of x at h ∘ g.
lower-∘ : ∀ {D} (x : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
          ⟨ g , s ⟩ ⊩ lower (cutOf (x ∘ h)) ⇔ ⟨ h ∘ g , s ⟩ ⊩ lower (cutOf x)
lower-∘ x h g s = mk⇔
  (λ m → from (⊩-lower (cutOf x) (h ∘ g) s) (∋-resp (refl⟩∘⟨ eq) refl (to (⊩-lower (cutOf (x ∘ h)) g s) m)))
  (λ m → from (⊩-lower (cutOf (x ∘ h)) g s) (∋-resp (refl⟩∘⟨ ⟺ eq) refl (to (⊩-lower (cutOf x) (h ∘ g) s) m)))
  where
  eq : cutOf (x ∘ h) ∘ g ≈ cutOf x ∘ (h ∘ g)
  eq = assoc ○ (refl⟩∘⟨ assoc) ○ sym-assoc

upper-∘ : ∀ {D} (x : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
          ⟨ g , s ⟩ ⊩ upper (cutOf (x ∘ h)) ⇔ ⟨ h ∘ g , s ⟩ ⊩ upper (cutOf x)
upper-∘ x h g s = mk⇔
  (λ m → from (⊩-upper (cutOf x) (h ∘ g) s) (∋-resp (refl⟩∘⟨ eq) refl (to (⊩-upper (cutOf (x ∘ h)) g s) m)))
  (λ m → from (⊩-upper (cutOf (x ∘ h)) g s) (∋-resp (refl⟩∘⟨ ⟺ eq) refl (to (⊩-upper (cutOf x) (h ∘ g) s) m)))
  where
  eq : cutOf (x ∘ h) ∘ g ≈ cutOf x ∘ (h ∘ g)
  eq = assoc ○ (refl⟩∘⟨ assoc) ○ sym-assoc

-- Elements with the same lower and upper parts are equal.
ℝᴰ-ext : ∀ {x y : Γ ⇒ ℝᴰ} →
  (∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ lower (cutOf x) ⇔ ⟨ g , s ⟩ ⊩ lower (cutOf y)) →
  (∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ upper (cutOf x) ⇔ ⟨ g , s ⟩ ⊩ upper (cutOf y)) →
  x ≈ y
ℝᴰ-ext {x = x} {y} eL eU = cut-ext (unique′ lw up)
  where
  lw : π₁ ∘ cutOf x ≈ π₁ ∘ cutOf y
  lw = PQ.ext (π₁ ∘ cutOf x) (π₁ ∘ cutOf y)
    (λ {Δ} g s m → ∋-resp sym-assoc refl (to (⊩-lower (cutOf y) g s)
                     (to (eL g s) (from (⊩-lower (cutOf x) g s) (∋-resp assoc refl m)))))
    (λ {Δ} g s m → ∋-resp sym-assoc refl (to (⊩-lower (cutOf x) g s)
                     (from (eL g s) (from (⊩-lower (cutOf y) g s) (∋-resp assoc refl m)))))
  up : π₂ ∘ cutOf x ≈ π₂ ∘ cutOf y
  up = PQ.ext (π₂ ∘ cutOf x) (π₂ ∘ cutOf y)
    (λ {Δ} g s m → ∋-resp sym-assoc refl (to (⊩-upper (cutOf y) g s)
                     (to (eU g s) (from (⊩-upper (cutOf x) g s) (∋-resp assoc refl m)))))
    (λ {Δ} g s m → ∋-resp sym-assoc refl (to (⊩-upper (cutOf x) g s)
                     (from (eU g s) (from (⊩-upper (cutOf y) g s) (∋-resp assoc refl m)))))

------------------------------------------------------------------------
-- The element named by a cut

module _ (L U : Sub (Γ ×ᶜ Qᶜ)) where
  private
    named : Γ ⇒ PP
    named = ⟨ PQ.name L , PQ.name U ⟩

    lower-named : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ L ⇔ ⟨ g , s ⟩ ⊩ lower named
    lower-named g s = mk⇔
      (λ m → from (⊩-lower named g s) (∋-resp (⟺ (pullˡ project₁)) refl (from (PQ.name-∈ L g s) m)))
      (λ m → to (PQ.name-∈ L g s) (∋-resp (pullˡ project₁) refl (to (⊩-lower named g s) m)))

    upper-named : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ U ⇔ ⟨ g , s ⟩ ⊩ upper named
    upper-named g s = mk⇔
      (λ m → from (⊩-upper named g s) (∋-resp (⟺ (pullˡ project₂)) refl (from (PQ.name-∈ U g s) m)))
      (λ m → to (PQ.name-∈ U g s) (∋-resp (pullˡ project₂) refl (to (⊩-upper named g s) m)))

    isCut-named : S.IsCut isRationals L U → S.IsCut isRationals (lower named) (upper named)
    isCut-named = Cuts.IsCut-resp lower-named upper-named

  make : S.IsCut isRationals L U → Γ ⇒ ℝᴰ
  make ic = fromCut named (isCut-named ic)

  lower-make : ∀ (ic : S.IsCut isRationals L U) {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
               ⟨ g , s ⟩ ⊩ lower (cutOf (make ic)) ⇔ ⟨ g , s ⟩ ⊩ L
  lower-make ic g s = mk⇔
    (λ m → from (lower-named g s) (lower-resp (cutOf-fromCut named (isCut-named ic)) g s m))
    (λ m → lower-resp (⟺ (cutOf-fromCut named (isCut-named ic))) g s (to (lower-named g s) m))

  upper-make : ∀ (ic : S.IsCut isRationals L U) {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
               ⟨ g , s ⟩ ⊩ upper (cutOf (make ic)) ⇔ ⟨ g , s ⟩ ⊩ U
  upper-make ic g s = mk⇔
    (λ m → from (upper-named g s) (upper-resp (cutOf-fromCut named (isCut-named ic)) g s m))
    (λ m → upper-resp (⟺ (cutOf-fromCut named (isCut-named ic))) g s (to (upper-named g s) m))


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
  { inhabitedL = idᶜ , q ℚ.- ℚ.1# , from (⊩-Lᵠ q id (q ℚ.- ℚ.1#))
                   (ℚo.<-resp-≈ refl (⟺ identityʳ) (OFP.-1< Qf q))
  ; inhabitedU = idᶜ , q ℚ.+ ℚ.1# , from (⊩-Uᵠ q id (q ℚ.+ ℚ.1#))
                   (ℚo.<-resp-≈ (⟺ identityʳ) refl (OFP.<+1 Qf q))
  ; roundedL   = λ {Δ} g r → mk⇔ (λ m → rL→ g r (to (⊩-Lᵠ q g r) m)) (λ w → from (⊩-Lᵠ q g r) (rL← g r w))
  ; roundedU   = λ {Δ} g r → mk⇔ (λ m → rU→ g r (to (⊩-Uᵠ q g r) m)) (λ w → from (⊩-Uᵠ q g r) (rU← g r w))
  ; disjoint   = λ {Δ} g r l u → ℚo.<-asym (to (⊩-Lᵠ q g r) l) (to (⊩-Uᵠ q g r) u)
  ; located    = λ {Δ} g {r} {s} r<s → loc g r s (ℚo.<-cotrans r<s (q ∘ g))
  }
  where
  RndL RndU : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → Set _
  RndL {Δ} g r = Σ[ c ∈ Cover Δ ] Σ[ s ∈ Γ′ c ⇒ Qᶜ ] (r ∘ cover c ℚo.< s × ⟨ g ∘ cover c , s ⟩ ⊩ Lᵠ q)
  RndU {Δ} g r = Σ[ c ∈ Cover Δ ] Σ[ s ∈ Γ′ c ⇒ Qᶜ ] (s ℚo.< r ∘ cover c × ⟨ g ∘ cover c , s ⟩ ⊩ Uᵠ q)

  rL→ : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → r ℚo.< q ∘ g → RndL g r
  rL→ {Δ} g r p = go (OFP.dense Qf p)
    where
    go : Σ[ m ∈ Δ ⇒ Qᶜ ] (r ℚo.< m × m ℚo.< q ∘ g) → RndL g r
    go (m , r<m , m<q) = idᶜ , m , ℚo.<-resp-≈ (⟺ identityʳ) refl r<m
                       , from (⊩-Lᵠ q (g ∘ id) m) (ℚo.<-resp-≈ refl (refl⟩∘⟨ ⟺ identityʳ) m<q)

  rL← : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → RndL g r → r ℚo.< q ∘ g
  rL← g r (c , s , r<s , l) = <ℚ-local c
    (ℚo.<-trans r<s (ℚo.<-resp-≈ refl sym-assoc (to (⊩-Lᵠ q (g ∘ cover c) s) l)))

  rU→ : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → q ∘ g ℚo.< r → RndU g r
  rU→ {Δ} g r p = go (OFP.dense Qf p)
    where
    go : Σ[ m ∈ Δ ⇒ Qᶜ ] (q ∘ g ℚo.< m × m ℚo.< r) → RndU g r
    go (m , q<m , m<r) = idᶜ , m , ℚo.<-resp-≈ refl (⟺ identityʳ) m<r
                       , from (⊩-Uᵠ q (g ∘ id) m) (ℚo.<-resp-≈ (refl⟩∘⟨ ⟺ identityʳ) refl q<m)

  rU← : ∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → RndU g r → q ∘ g ℚo.< r
  rU← g r (c , s , s<r , u) = <ℚ-local c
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
    ( idᶜ , m
    , from (upper-⌜⌝ p id m) (ℚo.<-resp-≈ (⟺ identityʳ) refl p<m)
    , from (lower-⌜⌝ q id m) (ℚo.<-resp-≈ refl (⟺ identityʳ) m<q))

⌜⌝-reflect-< : ∀ {p q : Γ ⇒ Qᶜ} → ⌜ p ⌝ᴰ < ⌜ q ⌝ᴰ → p ℚo.< q
⌜⌝-reflect-< {Γ} {p} {q} lt = go (to ⊩-< lt)
  where
  go : Between ⌜ p ⌝ᴰ ⌜ q ⌝ᴰ → p ℚo.< q
  go (c , m , u , l) = <ℚ-local c
    (ℚo.<-trans (to (upper-⌜⌝ p (cover c) m) u) (to (lower-⌜⌝ q (cover c) m) l))

-- The zero cut.
0ᴰ : Γ ⇒ ℝᴰ
0ᴰ = ⌜ ℚ.0# ⌝ᴰ
