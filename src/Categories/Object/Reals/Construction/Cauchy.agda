{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8: the Cauchy reals, as a quotient of regular rational sequences.
--
-- Ambient structure: regular + extensive + PNNO, ∀ (HeytingSubobjects),
-- the object of rational sequences ℚ^N (SequenceObject) and effective
-- quotients; a Π-pretopos with a PNNO has all of these.
--
-- R ⊆ ℚ^N is the subobject of linearly regular sequences (∃K. |x m −
-- x n| ≤ K (1/(m+1) + 1/(n+1))), Null ⊆ R × R is "x − y converges to
-- 0", and ℝᶜ = R/Null (Cauchy/Quotient). The ring operations, the order
-- and the inverse are defined on sequences and descend along the
-- quotient (Cauchy/Quotient, Cauchy/Order). A Bishop-regular sequence x
-- (K = 1) has a class [ x ], two classes agree iff the sequences are
-- within 2/(n+1), and every element is locally such a class (lift),
-- rescaling a K-regular representative (Cauchy/Embedding).
--
-- Without choice, ℝᶜ is an Archimedean ordered field, every element is
-- a limit of rationals, and every regular sequence of rationals has a
-- limit (its class); so it is initial among Archimedean, rationally
-- Cauchy-complete ordered fields (fromCauchyᶜ, by Properties.Cauchy).
-- A sequence of reals lifts to a sequence of sequences only locally
-- over Γ × N, not over Γ, so full Cauchy completeness uses countable
-- choice (isCauchyComplete, by Properties.CountableChoice); without it
-- ℝᶜ need not be Cauchy complete (Lubarsky 2007).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Internal.Sequence as Seq
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Object.Reals.Construction.Cauchy.Sequences
import Categories.Object.Reals.Analysis.Within
import Categories.Object.Reals.Construction.Cauchy.Quotient
import Categories.Object.Reals.Construction.Cauchy.Order
import Categories.Object.Reals.Construction.Cauchy.Embedding

module Categories.Object.Reals.Construction.Cauchy
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (ℚ^N : Seq.SequenceObject regular extensive pnno (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  (quotients : Seq.EffectiveQuotients regular extensive pnno)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open Seq regular extensive pnno using (CountableChoice)
open OF regular extensive using (cartesian; OrderedField; OrderedField⇒; module CommutativeRing; CommutativeRing⇒)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
open S using (IsRegular; IsLimit; IsArchimedean; IsCauchyComplete)
open import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno using (N)
open import Categories.Object.NumberObjects cartesian pnno using (IsRationals; PositivesInvertible-⇒; fromℕᴿ)
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (s)

import Categories.Object.Reals.Properties.Cauchy regular extensive pnno as PC
import Categories.Object.Reals.Properties.Uniqueness regular extensive pnno as U
import Categories.Object.Reals.Properties.CountableChoice regular extensive pnno as CC
module AW = Categories.Object.Reals.Analysis.Within regular extensive pnno

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; _⁂_; ⟨⟩-cong₂; η) renaming (_×_ to _×ᶜ_)
open CommutativeRing⇒ using (arr)

private
  module ℚ = CommutativeRing ℚ
  Qᶜ = ℚ.Carrier
  ℚF = Ordered.orderedField isRationals
  module ℚF = OrderedField ℚF

  variable
    Γ Δ : Obj

  -- |xₙ − yₙ| ≤ 2/(n+1) at every stage (Bishop's equivalence)
  Close : (x y : Γ ×ᶜ N ⇒ Qᶜ) → Set (o ⊔ ℓ ⊔ e)
  Close {Γ} x y = ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
    S.Within ℚF (S.1/[1+_] ℚF n ℚF.+ S.1/[1+_] ℚF n) (x ∘ ⟨ g , n ⟩) (y ∘ ⟨ g , n ⟩)

  archℚ : IsArchimedean ℚF
  archℚ = record { archimedean = λ x →
    pureᴸ (proj₁ (Ordered.archimedean isRationals x) ,
           ℚF.<-resp-≈ (⟺ identityʳ) refl (proj₂ (Ordered.archimedean isRationals x))) }

  module Sq = Categories.Object.Reals.Construction.Cauchy.Sequences regular extensive pnno ℚF
  module Wi = Categories.Object.Reals.Analysis.Within regular extensive pnno ℚF
  module Qt = Categories.Object.Reals.Construction.Cauchy.Quotient regular extensive pnno heyting ℚF ℚ^N quotients
  module Or = Categories.Object.Reals.Construction.Cauchy.Order regular extensive pnno heyting ℚF ℚ^N quotients archℚ
  module Em = Categories.Object.Reals.Construction.Cauchy.Embedding regular extensive pnno heyting ℚF ℚ^N quotients archℚ
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚF.homRing Γ)

  -- Bishop regularity is 1-regularity
  lin : ∀ {x : Γ ×ᶜ N ⇒ Qᶜ} → IsRegular ℚF x → Sq.LinReg ℚF.1# x
  lin rx = Sq.mkLinReg λ {Δ} g m n →
    Wi.within-resp (⟺ (QH.*-congʳ Δ (ℚF.∘-1 g) ○ QH.*-identityˡ Δ _)) refl refl (IsRegular.modulus rx g m n)

  unlin : ∀ {x : Γ ×ᶜ N ⇒ Qᶜ} → Sq.LinReg ℚF.1# x → IsRegular ℚF x
  unlin r = record { modulus = λ {Δ} g m n →
    Wi.within-resp (QH.*-congʳ Δ (ℚF.∘-1 g) ○ QH.*-identityˡ Δ _) refl refl (Sq.linreg r g m n) }

------------------------------------------------------------------------
-- The carrier: classes of regular sequences

ℝᶜ : Obj
ℝᶜ = Qt.ℝ

-- the class of a regular sequence
[_]_ : (x : Γ ×ᶜ N ⇒ Qᶜ) → IsRegular ℚF x → Γ ⇒ ℝᶜ
[ x ] rx = Em.cls x (lin rx)

[]-≈ : ∀ {x y : Γ ×ᶜ N ⇒ Qᶜ} (rx : IsRegular ℚF x) (ry : IsRegular ℚF y) →
       ([ x ] rx ≈ [ y ] ry) ⇔ Close x y
[]-≈ {x = x} {y} rx ry = mk⇔ there back
  where
  there : [ x ] rx ≈ [ y ] ry → Close x y
  there e = Sq.null⇒close archℚ (lin rx) (lin ry) (to (Em.cls-≈ (lin rx) (lin ry)) e)
  back : Close x y → [ x ] rx ≈ [ y ] ry
  back c = from (Em.cls-≈ (lin rx) (lin ry)) (Sq.close⇒null archℚ c)

-- every element is locally a class
lift : (r : Γ ⇒ ℝᶜ) →
       Locally (λ k → Σ[ x ∈ _ ×ᶜ N ⇒ Qᶜ ] Σ[ rx ∈ IsRegular ℚF x ] [ x ] rx ≈ r ∘ k)
lift r = mapᴸ (λ k (x , rx , e) → x , unlin rx , (from (Em.cls-≈ (lin (unlin rx)) rx) (Sq.null-refl x) ○ e)) (Em.cls-lift r)

------------------------------------------------------------------------
-- The ordered field (its carrier is ℝᶜ on the nose)

orderedField : OrderedField
orderedField = Or.ℝᶜ

private
  module ℝ = OrderedField orderedField

  -- ring maps out of ℚF preserve 1/(n+1)
  hom-r : ∀ (f : CommutativeRing⇒ ℚ ℝ.commutativeRing) (n : Δ ⇒ N) →
          arr f ∘ S.1/[1+_] ℚF n ≈ S.1/[1+_] orderedField n
  hom-r {Δ} f n = sym-assoc ○ ℝ.inverse-unique (M r′ inv′) (M _ (proj₂ (S.positivesInvertible orderedField)))
    where
    r′ = proj₁ (PositivesInvertible-⇒ f (S.positivesInvertible ℚF))
    inv′ = proj₂ (PositivesInvertible-⇒ f (S.positivesInvertible ℚF))
    ι = fromℕᴿ ℝ.commutativeRing
    M : ∀ (r : N ⇒ ℝ.Carrier) → (ι ∘ s) ℝ.· r ≈ ℝ.1# → (ι ∘ s ∘ n) ℝ.· (r ∘ n) ≈ ℝ.1#
    M r p = CommutativeRingᴬ.*-congʳ (ℝ.homRing Δ) sym-assoc ○ ⟺ (ℝ.∘-· (ι ∘ s) r n) ○ (p ⟩∘⟨refl) ○ ℝ.∘-1 n

  ι-arr : arr (S.embed isRationals orderedField) ≈ Em.ιℝ
  ι-arr = IsRationals.unique isRationals (S.embed isRationals orderedField) Em.ι-hom

  idid : id ⁂ id ≈ id {Γ ×ᶜ N}
  idid = ⟨⟩-cong₂ identityˡ identityˡ ○ η

  idHom : CommutativeRing⇒ ℚ ℚ
  idHom = record
    { arr = id
    ; preserves-add = identityˡ ○ ⟺ ((refl⟩∘⟨ idid′) ○ identityʳ)
    ; preserves-mul = identityˡ ○ ⟺ ((refl⟩∘⟨ idid′) ○ identityʳ)
    ; preserves-0 = identityˡ
    ; preserves-1 = identityˡ
    }
    where
    idid′ : id ⁂ id ≈ id {Qᶜ ×ᶜ Qᶜ}
    idid′ = ⟨⟩-cong₂ identityˡ identityˡ ○ η

  embℚ-id : arr (S.embed isRationals ℚF) ≈ id
  embℚ-id = IsRationals.unique isRationals (S.embed isRationals ℚF) idHom

  regular-resp : ∀ (K : OrderedField) {x x′ : Γ ×ᶜ N ⇒ OrderedField.Carrier K} → x ≈ x′ →
                 IsRegular K x → IsRegular K x′
  regular-resp K e r = record { modulus = λ g m n →
    AW.within-resp K refl (e ⟩∘⟨refl) (e ⟩∘⟨refl) (IsRegular.modulus r g m n) }

  lim-cls : ∀ {x : Γ ×ᶜ N ⇒ Qᶜ} (r : Sq.LinReg ℚF.1# x) →
            IsLimit orderedField (S.⌜_⌝ isRationals orderedField x) (Em.cls x r)
  lim-cls r = record { converges = λ g n →
    AW.within-resp orderedField (hom-r Em.ι-hom n) (⟺ (assoc ○ (ι-arr ⟩∘⟨refl))) refl (Em.cls-limit r g n) }

  -- rational regularity, read in ℝᶜ and back
  toℝ : ∀ {x : Γ ×ᶜ N ⇒ Qᶜ} → IsRegular ℚF x → IsRegular orderedField (S.⌜_⌝ isRationals orderedField x)
  toℝ rx = PC.regular-transfer isRationals ℚF orderedField
             (regular-resp ℚF (⟺ ((embℚ-id ⟩∘⟨refl) ○ identityˡ)) rx)

  fromℝ : ∀ {x : Γ ×ᶜ N ⇒ Qᶜ} → IsRegular orderedField (S.⌜_⌝ isRationals orderedField x) → IsRegular ℚF x
  fromℝ rx = regular-resp ℚF ((embℚ-id ⟩∘⟨refl) ○ identityˡ)
               (PC.regular-transfer isRationals orderedField ℚF rx)

------------------------------------------------------------------------
-- Completeness without choice

-- a regular sequence of rationals converges to its own class
[]-limit : ∀ {x : Γ ×ᶜ N ⇒ Qᶜ} (rx : IsRegular ℚF x) →
           IsLimit orderedField (S.⌜_⌝ isRationals orderedField x) ([ x ] rx)
[]-limit rx = lim-cls (lin rx)

isApproximable : S.IsRationallyApproximable isRationals orderedField
isApproximable = record { approximate = λ z →
  mapᴸ (λ k (x , r , e) → x , toℝ (unlin r) , PC.limit-resp orderedField refl e (lim-cls r)) (Em.cls-lift z) }

isRationallyComplete : S.IsRationallyCauchyComplete isRationals orderedField
isRationallyComplete = record { limitℚ = lim }
  where
  lim : ∀ {Γ} (x : Γ ×ᶜ N ⇒ Qᶜ) → IsRegular orderedField (S.⌜_⌝ isRationals orderedField x) →
        Locally (λ k → Σ[ l ∈ _ ⇒ ℝ.Carrier ]
          IsLimit orderedField (S.⌜_⌝ isRationals orderedField x ∘ (k ⁂ id)) l)
  lim x rx = pureᴸ (_ , PC.limit-resp orderedField (⟺ ((refl⟩∘⟨ idid) ○ identityʳ)) refl ([]-limit (fromℝ rx)))

isArchimedean : IsArchimedean orderedField
isArchimedean = U.approximable⇒archimedean isRationals orderedField isApproximable

-- ℝᶜ maps into every Archimedean, rationally Cauchy-complete field
fromCauchyᶜ : ∀ (F : OrderedField) → IsArchimedean F →
              S.IsRationallyCauchyComplete isRationals F → OrderedField⇒ orderedField F
fromCauchyᶜ F archF ccF = PC.fromCauchy isRationals orderedField isArchimedean isApproximable F archF ccF

------------------------------------------------------------------------
-- Full completeness, under countable choice

isCauchyComplete : CountableChoice → IsCauchyComplete orderedField
isCauchyComplete cc =
  CC.choice⇒cauchy isRationals orderedField cc isArchimedean isApproximable isRationallyComplete

cauchyReals : CountableChoice → S.CauchyReals isRationals
cauchyReals cc = record
  { orderedField             = orderedField
  ; isCauchyComplete         = isCauchyComplete cc
  ; isRationallyApproximable = isApproximable
  }
