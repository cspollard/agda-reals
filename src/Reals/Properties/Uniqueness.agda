{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Universal properties of the reals objects (PLAN.md §3.3, M5; HoTT
-- book §11.2–11.4; Johnstone, Elephant D4.7).
--
--   DedekindReals is terminal among Archimedean ordered fields:
--     every Archimedean F has a unique OrderedField⇒ F ⇒ ℝᴰ
--     (x ↦ the cut ({q | q < x}, {q | x < q})).
--
--   CauchyReals is initial among Archimedean Cauchy-complete ordered
--   fields: a unique OrderedField⇒ ℝᶜ ⇒ F (extend ℚ ⇒ F by limits).
--   It is enough that regular sequences of rationals converge in F
--   (IsRationallyCauchyComplete).
--
-- Hence each is unique up to unique isomorphism, and
-- Archimedean + Dedekind complete ⇒ Cauchy complete gives the canonical
-- comparison ℝᶜ ⇒ ℝᴰ (`compare`). That it is an iso exactly when ℝᴰ
-- is a CauchyReals is not proved here.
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
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Function.Bundles using (module Equivalence)
open import Reals.Properties.Density regular extensive pnno using (Dense⁺; density⁺; up; invℚ)
open import Reals.Specification regular extensive pnno
import Reals.Properties.Dedekind regular extensive pnno as Dedekind
import Reals.Properties.Cauchy regular extensive pnno as Cauchy

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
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
           Locally (λ k → Σ[ n ∈ _ ⇒ N ] x ∘ k F.< ⌜_⌝ℕ F n)
    arch {Γ} x =
      let (c ▸ (q , _ , lim)) = IsRationallyApproximable.approximate approx x
          q₀ = q ∘ ⟨ id , zeroᴺ ⟩
          (n , q₀<n) = Ordered.archimedean isRationals q₀
          a<n : (CommutativeRing⇒.arr ι ∘ q) ∘ ⟨ id , zeroᴺ ⟩ F.< fromℕᴿ F.commutativeRing ∘ n
          a<n = F.<-resp-≈ sym-assoc (pullˡ (fromℕᴿ-natural ι))
                  (Ordered.hom-< isRationals F ι q₀<n)
          close = Within.lower (IsLimit.converges lim id zeroᴺ)
      in c ▸ ( sucᴺ n
             , F.<-resp-≈ identityʳ (⟺ (fromℕᴿ-suc {F.commutativeRing} n))
                 (below-succ F close (1/[1+0] F) a<n))

  -- A regular sequence determines a cut; its value is the limit.
  archimedean-dedekind⇒cauchy : ∀ F → IsArchimedean F → IsDedekindComplete isRationals F →
                                IsCauchyComplete F
  archimedean-dedekind⇒cauchy F arch ded = Cauchy.dedekind⇒cauchy isRationals F arch ded

  ----------------------------------------------------------------------
  -- Maps into an Archimedean ordered field are unique

  -- A map of ordered fields fixes the rationals.
  fix-ℚ : ∀ F G (f : OrderedField⇒ F G) {Δ} (q : Δ ⇒ CommutativeRing.Carrier ℚ) →
          arr f ∘ ⌜_⌝ isRationals F q ≈ ⌜_⌝ isRationals G q
  fix-ℚ F G f q = sym-assoc
                ○ (IsRationals.unique isRationals (ring⇒ f ∘⇒ embed isRationals F) (embed isRationals G) ⟩∘⟨refl)

  module _ (F G : OrderedField) (arch : IsArchimedean G) where
    private
      module G = OrderedField G

    -- f h < g h holds only at initial stages: a rational q with room
    -- above it fits between f h and g h (density in G), and h is
    -- locally above q or below q + 1/(m+1) (cotransitivity in F).
    apart : ∀ (f g : OrderedField⇒ F G) {Δ} (h : Δ ⇒ OrderedField.Carrier F) →
            arr f ∘ h G.< arr g ∘ h → IsInitial Δ
    apart f g {Δ} h p = go (density⁺ isRationals G arch {x = arr f ∘ h} {y = arr g ∘ h} p)
      where
      go : Dense⁺ isRationals G (arr f ∘ h) (arr g ∘ h) → IsInitial Δ
      go (c ▸ (q , m , l , r)) = initial-local c (go₂ (OrderedField.<-cotrans F {x = ⌜_⌝ isRationals F q}
                                      {y = ⌜_⌝ isRationals F (CommutativeRing._+_ ℚ q (invℚ isRationals F m))}
                                      (up isRationals F q m) (h ∘ cover c)))
        where
        go₂ : _ → IsInitial (Γ′ c)
        go₂ (b , ql , qr) = initial-glue b
          (G.<-asym (G.<-resp-≈ (sym-assoc ○ (fix-ℚ F G f q ⟩∘⟨refl)) (sym-assoc ○ (sym-assoc ⟩∘⟨refl))
                                (preserves-< f ql))
                    (G.<-stable (e₁ b) l))
          (G.<-asym (G.<-resp-≈ (sym-assoc ○ (sym-assoc ⟩∘⟨refl)) (sym-assoc ○ (fix-ℚ F G g _ ⟩∘⟨refl))
                                (preserves-< g qr))
                    (G.<-stable (e₂ b) r))

    ⇒-unique : (f g : OrderedField⇒ F G) → arr f ≈ arr g
    ⇒-unique f g = G.#-tight λ h p →
      let (b , l , r) = Equivalence.to G.#⇔ p
      in initial-glue b (apart f g (h ∘ e₁ b) (G.<-resp-≈ assoc assoc l))
                        (apart g f (h ∘ e₂ b) (G.<-resp-≈ assoc assoc r))

  ----------------------------------------------------------------------
  -- Dedekind reals: terminal among Archimedean ordered fields

  module _ (R : DedekindReals isRationals) where
    private
      module R = DedekindReals R

    toDedekind : ∀ F → IsArchimedean F → OrderedField⇒ F R.orderedField
    toDedekind = Dedekind.toDedekind isRationals R

    toDedekind-unique : ∀ F → IsArchimedean F → (f g : OrderedField⇒ F R.orderedField) →
                        arr f ≈ arr g
    toDedekind-unique F _ = ⇒-unique F R.orderedField R.isArchimedean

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

    -- Only regular sequences of rationals need limits in F.
    fromCauchy : ∀ F → IsArchimedean F → IsRationallyCauchyComplete isRationals F →
                 OrderedField⇒ R.orderedField F
    fromCauchy F arch cc =
      Cauchy.fromCauchy isRationals R.orderedField isArchimedean R.isRationallyApproximable F arch cc

    fromCauchy-unique : ∀ F → IsArchimedean F → (f g : OrderedField⇒ R.orderedField F) →
                        arr f ≈ arr g
    fromCauchy-unique F arch = ⇒-unique R.orderedField F arch

  cauchy-unique : (R S : CauchyReals isRationals) →
                  CauchyReals.orderedField R ≅ᴼ CauchyReals.orderedField S
  cauchy-unique R S = record
    { from = fromCauchy R S.orderedField S-arch S-cc
    ; to   = fromCauchy S R.orderedField R-arch R-cc
    ; isoˡ = fromCauchy-unique R R.orderedField R-arch
               (fromCauchy S R.orderedField R-arch R-cc ∘⇒ᴼ fromCauchy R S.orderedField S-arch S-cc)
               id⇒ᴼ
    ; isoʳ = fromCauchy-unique S S.orderedField S-arch
               (fromCauchy R S.orderedField S-arch S-cc ∘⇒ᴼ fromCauchy S R.orderedField R-arch R-cc)
               id⇒ᴼ
    }
    where
    module R = CauchyReals R
    module S = CauchyReals S
    R-arch = isArchimedean R
    S-arch = isArchimedean S
    R-cc = cauchy⇒rationally isRationals R.orderedField R.isCauchyComplete
    S-cc = cauchy⇒rationally isRationals S.orderedField S.isCauchyComplete

  ----------------------------------------------------------------------
  -- The comparison map ℝᶜ ⇒ ℝᴰ

  compare : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
            OrderedField⇒ (CauchyReals.orderedField C) (DedekindReals.orderedField D)
  compare C D = toDedekind D (CauchyReals.orderedField C) (isArchimedean C)
