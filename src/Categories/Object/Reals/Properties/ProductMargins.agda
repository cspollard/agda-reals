{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The arithmetic of locating a product of cuts, as facts for
-- Categories.Internal.Proof.Named: bounds K, M of two factors, a margin
-- δ inside an interval, and a step ε so small that the corners of the
-- box (a , a + ε) × (c , c + ε) are within δ of a c.
-- Used by Properties.ProductLocated.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductMargins
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Internal.Logic regular extensive using (Locally; pureᴸ)
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
open OF regular extensive using (module OrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Properties.ProductFacts regular extensive pnno isRationals
  using (Belowⱽ; Aboveⱽ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)

private
  Qf = Ordered.orderedField isRationals
  module Q = OrderedField Qf
  module QH (Δ : Obj) = CommutativeRingᴬ (Q.homRing Δ)
  Qᶜ = Q.Carrier
open Q using (_‵+_; _‵-_; _‵·_; ‵0; ‵1)

open import Categories.Object.OrderedField.Named regular extensive Qf using (_<ⱽ_)
import Categories.Object.OrderedField.Bounds regular extensive Qf as B

------------------------------------------------------------------------
-- What the facts say

-- − K < x < K
Within : (x K : Tmⱽ Qᶜ) → Fmⱽ
Within x K = ‵0 <ⱽ (K ‵- x) ∧ⱽ ‵0 <ⱽ (x ‵+ K)

-- ε is small, and moving both sides of a box within K and M by ε
-- moves its corners by less than δ
Small : (ε K M δ : Tmⱽ Qᶜ) → Fmⱽ
Small ε K M δ = (‵0 <ⱽ ε ∧ⱽ ε <ⱽ ‵1) ∧ⱽ ε ‵· ((K ‵+ M) ‵+ ‵1) <ⱽ δ

private
  -- the same at elements
  Withinᵉ : ∀ {D} (x K : D ⇒ Qᶜ) → Set (ℓ ⊔ e)
  Withinᵉ x K = Q.0# Q.< K Q.- x × Q.0# Q.< x Q.+ K

  Smallᵉ : ∀ {D} (ε K M δ : D ⇒ Qᶜ) → Set (ℓ ⊔ e)
  Smallᵉ ε K M δ = (Q.0# Q.< ε × ε Q.< Q.1#) × ε Q.· ((K Q.+ M) Q.+ Q.1#) Q.< δ

------------------------------------------------------------------------
-- The facts, at elements from OrderedField.Bounds and then in the
-- language.
--
-- Each is one named lemma applied to its variables: a proof that uses a
-- fact goes through whatever is written inside fact, and with the
-- arithmetic there that takes up to 2 GB (LogicDSL.md §17).

private
  opaque
    radiusᵉ : ∀ {D} (lo hi : D ⇒ Qᶜ) →
      Locally (λ k → Σ[ K ∈ _ ⇒ Qᶜ ] (Q.0# Q.< K × (hi ∘ k Q.< K × Q.1# Q.- lo ∘ k Q.< K)))
    radiusᵉ lo hi =
      let (m , hi<m , lo<m) = B.ub₂ (hi ∘ id) (Q.1# Q.- lo ∘ id)
          (K , m<K , 0<K)   = B.ub₂ m Q.0#
      in pureᴸ (K , 0<K , Q.<-trans hi<m m<K , Q.<-trans lo<m m<K)

    withinᵉ : ∀ {D} (lo hi K ε a : D ⇒ Qᶜ) →
      (hi Q.< K × Q.1# Q.- lo Q.< K) × ε Q.< Q.1# × a Q.< hi × lo Q.< a Q.+ ε → Withinᵉ a K
    withinᵉ lo hi K ε a ((hi<K , lo<K) , ε<1 , a<hi , lo<a+ε) = B.squeeze a<hi lo<a+ε ε<1 hi<K lo<K

    marginᵉ : ∀ {D} (q r : D ⇒ Qᶜ) → q Q.< r →
      Locally (λ k → Σ[ δ ∈ _ ⇒ Qᶜ ] (Q.0# Q.< δ × q ∘ k Q.+ δ Q.< r ∘ k Q.- δ))
    marginᵉ q r q<r = pureᴸ (B.margin (Q.<-stable id q<r))

    small-stepᵉ : ∀ {D} (K M δ : D ⇒ Qᶜ) → Q.0# Q.< K × Q.0# Q.< M × Q.0# Q.< δ →
      Locally (λ k → Σ[ ε ∈ _ ⇒ Qᶜ ] Smallᵉ ε (K ∘ k) (M ∘ k) (δ ∘ k))
    small-stepᵉ {D} K M δ (0<K , 0<M , 0<δ) =
      let (ε , 0<ε , ε<1 , εKM<δ) =
            B.small-step (B.pos-sum (B.pos-sum (now 0<K) (now 0<M)) (OFP.0<1′ Qf)) (now 0<δ)
      in pureᴸ (ε , (0<ε , ε<1) , εKM<δ)
      where
      now : ∀ {x : D ⇒ Qᶜ} → Q.0# Q.< x → Q.0# Q.< x ∘ id
      now 0<x = Q.<-resp-≈ (Q.∘-0 id) refl (Q.<-stable id 0<x)

-- a positive bound K of hi and 1 − lo ...
radius : Lemma
radius = fact (∙ ▹ Qᶜ ▹ Qᶜ)
  (λ lo hi → ⊤ⱽ ⟹ ∃[ K ∶ Qᶜ ] (‵0 <ⱽ K ∧ⱽ (hi <ⱽ K ∧ⱽ (‵1 ‵- lo) <ⱽ K))) ≡-refl
  λ lo hi _ → radiusᵉ lo hi

-- ... bounds each a with lo − ε < a < hi
within : Lemma
within = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ lo hi K ε a → hi <ⱽ K ∧ⱽ (‵1 ‵- lo) <ⱽ K & ε <ⱽ ‵1 & a <ⱽ hi & lo <ⱽ (a ‵+ ε) ⟹ Within a K) ≡-refl
  withinᵉ

-- room δ on both sides, inside (q , r)
margin : Lemma
margin = fact (∙ ▹ Qᶜ ▹ Qᶜ)
  (λ q r → q <ⱽ r ⟹ ∃[ δ ∶ Qᶜ ] (‵0 <ⱽ δ ∧ⱽ (q ‵+ δ) <ⱽ (r ‵- δ))) ≡-refl
  marginᵉ

small-step : Lemma
small-step = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ K M δ → ‵0 <ⱽ K & ‵0 <ⱽ M & ‵0 <ⱽ δ ⟹ ∃[ ε ∶ Qᶜ ] Small ε K M δ) ≡-refl
  small-stepᵉ

-- the corners of the box (a , a + ε) × (c , c + ε) are near a c:
-- Bounds.near-lo and near-hi at the present stage
private
  opaque
    near-loᵉ : ∀ {D} (q a c ε K M δ : D ⇒ Qᶜ) →
      Q.0# Q.< K × Q.0# Q.< M × Withinᵉ a K × Withinᵉ c M × Smallᵉ ε K M δ × q Q.+ δ Q.< a Q.· c →
      (q Q.< a Q.· c × q Q.< a Q.· (c Q.+ ε)) × (q Q.< (a Q.+ ε) Q.· c × q Q.< (a Q.+ ε) Q.· (c Q.+ ε))
    near-loᵉ {D} q a c ε K M δ (0<K , 0<M , (a⁺ , a⁻) , (c⁺ , c⁻) , ((0<ε , ε<1) , gap) , q+δ<ac) =
      let ((ac , ad) , (bc , bd)) = B.near-lo 0<K 0<M a⁺ a⁻ c⁺ c⁻ 0<ε ε<1 gap id
            (Q.<-resp-≈ (QH.+-congˡ D (⟺ identityʳ)) (QH.*-cong D (⟺ identityʳ) (⟺ identityʳ)) q+δ<ac)
      in (corner identityʳ identityʳ ac , corner identityʳ end ad)
       , (corner end identityʳ bc , corner end end bd)
      where
      end : ∀ {x : D ⇒ Qᶜ} → x ∘ id Q.+ ε ∘ id ≈ x Q.+ ε
      end = QH.+-cong D identityʳ identityʳ
      corner : ∀ {x x′ y y′ : D ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → q Q.< x Q.· y → q Q.< x′ Q.· y′
      corner ex ey = Q.<-resp-≈ refl (QH.*-cong D ex ey)

    near-hiᵉ : ∀ {D} (r a c ε K M δ : D ⇒ Qᶜ) →
      Q.0# Q.< K × Q.0# Q.< M × Withinᵉ a K × Withinᵉ c M × Smallᵉ ε K M δ × a Q.· c Q.< r Q.- δ →
      (a Q.· c Q.< r × a Q.· (c Q.+ ε) Q.< r) × ((a Q.+ ε) Q.· c Q.< r × (a Q.+ ε) Q.· (c Q.+ ε) Q.< r)
    near-hiᵉ {D} r a c ε K M δ (0<K , 0<M , (a⁺ , a⁻) , (c⁺ , c⁻) , ((0<ε , ε<1) , gap) , ac<r-δ) =
      let ((ac , ad) , (bc , bd)) = B.near-hi 0<K 0<M a⁺ a⁻ c⁺ c⁻ 0<ε ε<1 gap id
            (Q.<-resp-≈ (QH.*-cong D (⟺ identityʳ) (⟺ identityʳ))
                        (QH.+-congˡ D (QH.-‿cong D (⟺ identityʳ))) ac<r-δ)
      in (corner identityʳ identityʳ ac , corner identityʳ end ad)
       , (corner end identityʳ bc , corner end end bd)
      where
      end : ∀ {x : D ⇒ Qᶜ} → x ∘ id Q.+ ε ∘ id ≈ x Q.+ ε
      end = QH.+-cong D identityʳ identityʳ
      corner : ∀ {x x′ y y′ : D ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → x Q.· y Q.< r → x′ Q.· y′ Q.< r
      corner ex ey = Q.<-resp-≈ (QH.*-cong D ex ey) refl

near-lo near-hi : Lemma
near-lo = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ q a c ε K M δ →
    ‵0 <ⱽ K & ‵0 <ⱽ M & Within a K & Within c M & Small ε K M δ & (q ‵+ δ) <ⱽ a ‵· c ⟹
    Belowⱽ q a (a ‵+ ε) c (c ‵+ ε)) ≡-refl
  near-loᵉ
near-hi = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
  (λ r a c ε K M δ →
    ‵0 <ⱽ K & ‵0 <ⱽ M & Within a K & Within c M & Small ε K M δ & a ‵· c <ⱽ (r ‵- δ) ⟹
    Aboveⱽ r a (a ‵+ ε) c (c ‵+ ε)) ≡-refl
  near-hiᵉ
