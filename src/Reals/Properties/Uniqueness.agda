{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- Universal properties of the reals objects (PLAN.md §3.3, M5).
--
--   DedekindReals is terminal among Archimedean ordered fields:
--     every Archimedean F has a unique OrderedField⇒ F ⇒ ℝᴰ
--     (x ↦ the cut ({q | q < x}, {q | x < q})).
--
--   CauchyReals is initial among Archimedean Cauchy-complete ordered
--   fields: a unique OrderedField⇒ ℝᶜ ⇒ F (extend ℚ ⇒ F by limits).
--
-- Hence each is unique up to unique isomorphism, and
-- Archimedean + Dedekind complete ⇒ Cauchy complete gives the canonical
-- comparison ℝᶜ ⇒ ℝᴰ (an iso exactly when ℝᴰ is a CauchyReals).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.Uniqueness
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N) renaming (zero to zeroᴺ; suc to sucᴺ)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Reals.Specification regular extensive pnno

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩)
open Cover using (Γ′; cover)
open OrderedField⇒ using (arr; ring⇒; preserves-<)

------------------------------------------------------------------------
-- The category of ordered field objects

id⇒ᴼ : ∀ {F} → OrderedField⇒ F F
id⇒ᴼ {F} = record
  { ring⇒       = id⇒
  ; preserves-< = λ p → F.<-resp-≈ (⟺ identityˡ) (⟺ identityˡ) p
  }
  where module F = OrderedField F

infixr 9 _∘⇒ᴼ_
_∘⇒ᴼ_ : ∀ {F G H} → OrderedField⇒ G H → OrderedField⇒ F G → OrderedField⇒ F H
_∘⇒ᴼ_ {H = H} g f = record
  { ring⇒       = ring⇒ g ∘⇒ ring⇒ f
  ; preserves-< = λ p → H.<-resp-≈ sym-assoc sym-assoc (preserves-< g (preserves-< f p))
  }
  where module H = OrderedField H

infix 4 _≅ᴼ_
record _≅ᴼ_ (F G : OrderedField) : Set (o ⊔ ℓ ⊔ e) where
  field
    from : OrderedField⇒ F G
    to   : OrderedField⇒ G F
    isoˡ : arr to ∘ arr from ≈ id
    isoʳ : arr from ∘ arr to ≈ id

------------------------------------------------------------------------
-- Order arithmetic

module _ (F : OrderedField) where
  private
    module F = OrderedField F
    module FH (Γ : Obj) = CommutativeRingᴬ (F.homRing Γ)

  sub-cancel : ∀ {Γ} (y a : Γ ⇒ F.Carrier) → (y F.- a) F.+ a ≈ y
  sub-cancel {Γ} y a = FH.+-assoc Γ y (F.- a) a ○ FH.+-congˡ Γ (FH.-‿inverseˡ Γ a) ○ FH.+-identityʳ Γ y

  -- x − a ≤ 1 and a < n give x < n + 1.
  below-succ : ∀ {Γ} {x a e n : Γ ⇒ F.Carrier} → x F.- a F.≤ e → e ≈ F.1# → a F.< n →
               x F.< n F.+ F.1#
  below-succ {Γ} {x} {a} {e} {n} le e≈1 a<n =
    F.<-resp-≈ (sub-cancel x a) rhs (F.+-mono-< a (F.≤-<-trans le e<))
    where
    e< : e F.< (n F.- a) F.+ F.1#
    e< = F.<-resp-≈ (FH.+-identityˡ Γ F.1# ○ ⟺ e≈1) refl (F.+-mono-< F.1# (OFP.<⇒0<- F a<n))
    rhs : ((n F.- a) F.+ F.1#) F.+ a ≈ n F.+ F.1#
    rhs = FH.+-assoc Γ _ _ _ ○ FH.+-congˡ Γ (FH.+-comm Γ F.1# a) ○ ⟺ (FH.+-assoc Γ _ _ _)
        ○ FH.+-congʳ Γ (sub-cancel n a)

------------------------------------------------------------------------

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  ----------------------------------------------------------------------
  -- Lemmas on the three axioms

  -- Approximation by rationals bounds every element by an integer.
  approximable⇒archimedean : ∀ F → IsRationallyApproximable isRationals F → IsArchimedean F
  approximable⇒archimedean F approx = record { archimedean = arch }
    where
    module F = OrderedField F
    ι = embed isRationals F

    -- x is within 1 of the rational q₀ = q 0, and q₀ is below some n.
    arch : ∀ {Γ} (x : Γ ⇒ F.Carrier) →
           Σ[ c ∈ Cover Γ ] Σ[ n ∈ Γ′ c ⇒ N ] x ∘ cover c F.< ⌜_⌝ℕ F n
    arch {Γ} x =
      let (c , q , _ , lim) = IsRationallyApproximable.approximate approx x
          q₀ = q ∘ ⟨ id , zeroᴺ ⟩
          (n , q₀<n) = Ordered.archimedean isRationals q₀
          a<n : (CommutativeRing⇒.arr ι ∘ q) ∘ ⟨ id , zeroᴺ ⟩ F.< fromℕᴿ F.commutativeRing ∘ n
          a<n = F.<-resp-≈ sym-assoc (pullˡ (fromℕᴿ-natural ι))
                  (Ordered.hom-< isRationals F ι q₀<n)
          close = Within.lower (IsLimit.converges lim id zeroᴺ)
      in c , sucᴺ n
           , F.<-resp-≈ identityʳ (⟺ (fromℕᴿ-suc {F.commutativeRing} n))
               (below-succ F close (1/[1+0] F) a<n)

  -- A regular sequence determines a cut; its value is the limit.
  archimedean-dedekind⇒cauchy : ∀ F → IsArchimedean F → IsDedekindComplete isRationals F →
                                IsCauchyComplete F
  archimedean-dedekind⇒cauchy F arch ded = {!!}

  ----------------------------------------------------------------------
  -- Dedekind reals: terminal among Archimedean ordered fields

  module _ (R : DedekindReals isRationals) where
    private
      module R = DedekindReals R

    toDedekind : ∀ F → IsArchimedean F → OrderedField⇒ F R.orderedField
    toDedekind F arch = {!!}

    -- Any two maps agree: both send x to the value of x's cut.
    toDedekind-unique : ∀ F → IsArchimedean F → (f g : OrderedField⇒ F R.orderedField) →
                        arr f ≈ arr g
    toDedekind-unique F arch f g = {!!}

  dedekind-unique : (R S : DedekindReals isRationals) →
                    DedekindReals.orderedField R ≅ᴼ DedekindReals.orderedField S
  dedekind-unique R S = record
    { from = toDedekind S R.orderedField R.isArchimedean
    ; to   = toDedekind R S.orderedField S.isArchimedean
    ; isoˡ = toDedekind-unique R R.orderedField R.isArchimedean
               (toDedekind R S.orderedField S.isArchimedean ∘⇒ᴼ toDedekind S R.orderedField R.isArchimedean)
               id⇒ᴼ
    ; isoʳ = toDedekind-unique S S.orderedField S.isArchimedean
               (toDedekind S R.orderedField R.isArchimedean ∘⇒ᴼ toDedekind R S.orderedField S.isArchimedean)
               id⇒ᴼ
    }
    where
    module R = DedekindReals R
    module S = DedekindReals S

  ----------------------------------------------------------------------
  -- Cauchy reals: initial among Archimedean Cauchy-complete ordered fields

  module _ (R : CauchyReals isRationals) where
    private
      module R = CauchyReals R

    isArchimedean : IsArchimedean R.orderedField
    isArchimedean = approximable⇒archimedean R.orderedField R.isRationallyApproximable

    fromCauchy : ∀ F → IsArchimedean F → IsCauchyComplete F → OrderedField⇒ R.orderedField F
    fromCauchy F arch cc = {!!}

    -- Any two maps agree on ℚ, hence (approximation, uniqueness of
    -- limits in an Archimedean F) everywhere.
    fromCauchy-unique : ∀ F → IsArchimedean F → (f g : OrderedField⇒ R.orderedField F) →
                        arr f ≈ arr g
    fromCauchy-unique F arch f g = {!!}

  cauchy-unique : (R S : CauchyReals isRationals) →
                  CauchyReals.orderedField R ≅ᴼ CauchyReals.orderedField S
  cauchy-unique R S = record
    { from = fromCauchy R S.orderedField S-arch S.isCauchyComplete
    ; to   = fromCauchy S R.orderedField R-arch R.isCauchyComplete
    ; isoˡ = fromCauchy-unique R R.orderedField R-arch
               (fromCauchy S R.orderedField R-arch R.isCauchyComplete ∘⇒ᴼ fromCauchy R S.orderedField S-arch S.isCauchyComplete)
               id⇒ᴼ
    ; isoʳ = fromCauchy-unique S S.orderedField S-arch
               (fromCauchy R S.orderedField S-arch S.isCauchyComplete ∘⇒ᴼ fromCauchy S R.orderedField R-arch R.isCauchyComplete)
               id⇒ᴼ
    }
    where
    module R = CauchyReals R
    module S = CauchyReals S
    R-arch = isArchimedean R
    S-arch = isArchimedean S

  ----------------------------------------------------------------------
  -- The comparison map ℝᶜ ⇒ ℝᴰ

  compare : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
            OrderedField⇒ (CauchyReals.orderedField C) (DedekindReals.orderedField D)
  compare C D = toDedekind D (CauchyReals.orderedField C) (isArchimedean C)
