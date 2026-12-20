{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Existence-free converses for universal-property Cauchy reals, via
-- the subfield Iₐ ⊆ I of rationally approximable elements.
--
-- Avoids EffectiveQuotients completely. Given HeytingSubobjects and
-- SequenceObject ℚ, for any Archimedean, rationally Cauchy-complete
-- ordered field I:
--
--   1. The subobject Approxₛ ⊆ I (from Subfield.Base) is a subfield
--      Fₐ = Iₐ ↣ I that is rationally approximable, Archimedean, and
--      rationally Cauchy complete (choice-free!).
--   2. If I is initial in ℝℚ-Fields, initiality gives f : I ⇒ Fₐ,
--      thinness gives ιₐ ∘ f ≈ id, so every element of I factors
--      through Approxₛ (approximable-from-initialℚ, choice-free!).
--   3. Under CountableChoice, Properties.CountableChoice.choice⇒cauchy
--      upgrades Fₐ to an ℝ-Field, giving approximable-from-initial and
--      universal⇒cauchy-subfield.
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
import Categories.Object.Reals.Specification as Spec

module Categories.Object.Reals.Universal.Subfield
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
import Categories.Object.Initial as Ini
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)

open Logic regular extensive
open OF regular extensive
  using (cartesian; OrderedField; OrderedField⇒; CommutativeRing; CommutativeRing⇒;
         IsOrderedField; fromElementLaws; _∘⇒_; _∘⇒ᴼ_)
open NO cartesian pnno using (IsRationals; PositivesInvertible-⇒; fromℕᴿ)
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N; s)
open Spec regular extensive pnno
  using (Within; mkWithin; IsArchimedean; IsRegular; IsLimit; IsCauchyComplete;
         IsRationallyApproximable; IsRationallyCauchyComplete;
         CauchyReals; embed; 1/[1+_]; positivesInvertible; cauchy⇒rationally)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈)
open import Categories.Object.Reals.Properties.Uniqueness regular extensive pnno
  using (⇒-unique; approximable⇒archimedean)
open import Categories.Object.Reals.Properties.Cauchy regular extensive pnno
  using (limit-resp; regular-transfer)
import Categories.Object.Reals.Properties.CountableChoice regular extensive pnno as CC
open import Categories.Object.Reals.Properties.Category regular extensive pnno
  using (ℝ-Field; ℝ-Fields; thin)
open import Categories.Object.Reals.Universal regular extensive pnno
  using (ℝℚ-Field; ℝℚ-Fields; ℝℚ-thin; RationallyCauchyReals; RationallyCauchyRealsᵁ;
         CauchyRealsᵁ)
import Categories.Object.Reals.Universal.Subfield.Base as SB

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; swap; swap∘⟨⟩; η)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open BinaryCover using (e₁; e₂)
open CommutativeRing⇒ using (arr)

------------------------------------------------------------------------
-- Subfield construction for an Archimedean, rationally Cauchy-complete I

module SubfieldOf
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : CommutativeRing}
  (isRationals : IsRationals ℚ)
  (ℚ^N : Seq.SequenceObject regular extensive pnno (CommutativeRing.Carrier ℚ))
  (I : OrderedField)
  (archI : IsArchimedean I)
  (rcI : IsRationallyCauchyComplete isRationals I)
  where

  open SB regular extensive pnno heyting isRationals ℚ^N I archI
    using (Approxₛ; ⊩-Approx; Iₐ; ιₐ; ιₐ-mono; IsApprox;
           approx-0; approx-1; approx-neg; approx-+; approx-·; approx-inv)

  private
    module I = OrderedField I
    module IH (Γ : Obj) = CommutativeRingᴬ (I.homRing Γ)
    Qᶜ = CommutativeRing.Carrier ℚ

    variable
      Γ Δ : Obj

    -- Factor an element of I through ιₐ given an IsApprox proof.
    factor : ∀ {x : Γ ⇒ I.Carrier} → IsApprox x → x ⊩ Approxₛ
    factor ax = from (⊩-Approx _) ax

    -- Pull back an IsApprox proof from a forcing witness.
    unfactor : ∀ {x : Γ ⇒ I.Carrier} → x ⊩ Approxₛ → IsApprox x
    unfactor p = to (⊩-Approx _) p

    IsApprox-stable : ∀ {x : Γ ⇒ I.Carrier} (h : Δ ⇒ Γ) → IsApprox x → IsApprox (x ∘ h)
    IsApprox-stable h ax = unfactor (⊩-stable h (factor ax))

    -- Generic element ιₐ satisfies IsApprox.
    ιₐ-approx : IsApprox ιₐ
    ιₐ-approx = unfactor (⊩-ι Approxₛ)

    -- Cancelling the monic ιₐ.
    ιₐ-cancel : ∀ {x y : Γ ⇒ Iₐ} → ιₐ ∘ x ≈ ιₐ ∘ y → x ≈ y
    ιₐ-cancel = ιₐ-mono _ _

    -- Operations on Iₐ, defined by factoring through ιₐ.
    opaque
      p₀ : I.0# {⊤} ⊩ Approxₛ
      p₀ = factor approx-0

      p₁ : I.1# {⊤} ⊩ Approxₛ
      p₁ = factor approx-1

      p₋ : (I.- ιₐ) ⊩ Approxₛ
      p₋ = factor (approx-neg ιₐ-approx)

      p₊ : (I._+_ (ιₐ ∘ π₁) (ιₐ ∘ π₂)) ⊩ Approxₛ
      p₊ = factor (approx-+ (IsApprox-stable π₁ ιₐ-approx) (IsApprox-stable π₂ ιₐ-approx))

      p· : (I._·_ (ιₐ ∘ π₁) (ιₐ ∘ π₂)) ⊩ Approxₛ
      p· = factor (approx-· (IsApprox-stable π₁ ιₐ-approx) (IsApprox-stable π₂ ιₐ-approx))

      zeroₐ : ⊤ ⇒ Iₐ
      zeroₐ = witness p₀

      oneₐ : ⊤ ⇒ Iₐ
      oneₐ = witness p₁

      negₐ : Iₐ ⇒ Iₐ
      negₐ = witness p₋

      addₐ : Iₐ ×ᶜ Iₐ ⇒ Iₐ
      addₐ = witness p₊

      mulₐ : Iₐ ×ᶜ Iₐ ⇒ Iₐ
      mulₐ = witness p·

      ι-zero : ιₐ ∘ zeroₐ ≈ I.zero
      ι-zero = factors p₀ ○ (refl⟩∘⟨ Terminal.!-unique (Cartesian.terminal cartesian) id) ○ identityʳ

      ι-one : ιₐ ∘ oneₐ ≈ I.one
      ι-one = factors p₁ ○ (refl⟩∘⟨ Terminal.!-unique (Cartesian.terminal cartesian) id) ○ identityʳ

      ι-neg : ∀ (x : Γ ⇒ Iₐ) → ιₐ ∘ (negₐ ∘ x) ≈ I.- (ιₐ ∘ x)
      ι-neg x = pullˡ (factors p₋) ○ I.∘-- ιₐ x

      ι-add : ∀ (x y : Γ ⇒ Iₐ) → ιₐ ∘ (addₐ ∘ ⟨ x , y ⟩) ≈ (ιₐ ∘ x) I.+ (ιₐ ∘ y)
      ι-add x y = pullˡ (factors p₊) ○ I.∘-+ (ιₐ ∘ π₁) (ιₐ ∘ π₂) ⟨ x , y ⟩
                ○ IH.+-cong _ (pullʳ project₁) (pullʳ project₂)

      ι-mul : ∀ (x y : Γ ⇒ Iₐ) → ιₐ ∘ (mulₐ ∘ ⟨ x , y ⟩) ≈ (ιₐ ∘ x) I.· (ιₐ ∘ y)
      ι-mul x y = pullˡ (factors p·) ○ I.∘-· (ιₐ ∘ π₁) (ιₐ ∘ π₂) ⟨ x , y ⟩
                ○ IH.*-cong _ (pullʳ project₁) (pullʳ project₂)

    ι-0 : ∀ {Γ} → ιₐ ∘ (zeroₐ ∘ !) ≈ I.0# {Γ}
    ι-0 = pullˡ ι-zero

    ι-1 : ∀ {Γ} → ιₐ ∘ (oneₐ ∘ !) ≈ I.1# {Γ}
    ι-1 = pullˡ ι-one

    Rₐ : CommutativeRing
    Rₐ = record
      { Carrier = Iₐ
      ; isCommutativeRing = fromElementLaws addₐ mulₐ zeroₐ oneₐ negₐ (record
        { +-assoc      = λ {Γ} x y z → ιₐ-cancel (ι-add _ _ ○ IH.+-congʳ Γ (ι-add _ _)
                                    ○ IH.+-assoc Γ _ _ _ ○ ⟺ (ι-add _ _ ○ IH.+-congˡ Γ (ι-add _ _)))
        ; +-comm       = λ {Γ} x y → ιₐ-cancel (ι-add _ _ ○ IH.+-comm Γ _ _ ○ ⟺ (ι-add _ _))
        ; +-identityˡ  = λ {Γ} x → ιₐ-cancel (ι-add _ _ ○ IH.+-congʳ Γ (ι-0 {Γ}) ○ IH.+-identityˡ Γ _)
        ; +-identityʳ  = λ {Γ} x → ιₐ-cancel (ι-add _ _ ○ IH.+-congˡ Γ (ι-0 {Γ}) ○ IH.+-identityʳ Γ _)
        ; -‿inverseˡ   = λ {Γ} x → ιₐ-cancel (ι-add _ _ ○ IH.+-congʳ Γ (ι-neg _) ○ IH.-‿inverseˡ Γ _ ○ ⟺ (ι-0 {Γ}))
        ; -‿inverseʳ   = λ {Γ} x → ιₐ-cancel (ι-add _ _ ○ IH.+-congˡ Γ (ι-neg _) ○ IH.-‿inverseʳ Γ _ ○ ⟺ (ι-0 {Γ}))
        ; ·-assoc      = λ {Γ} x y z → ιₐ-cancel (ι-mul _ _ ○ IH.*-congʳ Γ (ι-mul _ _)
                                    ○ IH.*-assoc Γ _ _ _ ○ ⟺ (ι-mul _ _ ○ IH.*-congˡ Γ (ι-mul _ _)))
        ; ·-comm       = λ {Γ} x y → ιₐ-cancel (ι-mul _ _ ○ IH.*-comm Γ _ _ ○ ⟺ (ι-mul _ _))
        ; ·-identityˡ  = λ {Γ} x → ιₐ-cancel (ι-mul _ _ ○ IH.*-congʳ Γ (ι-1 {Γ}) ○ IH.*-identityˡ Γ _)
        ; ·-identityʳ  = λ {Γ} x → ιₐ-cancel (ι-mul _ _ ○ IH.*-congˡ Γ (ι-1 {Γ}) ○ IH.*-identityʳ Γ _)
        ; distribˡ     = λ {Γ} x y z → ιₐ-cancel (ι-mul _ _ ○ IH.*-congˡ Γ (ι-add _ _) ○ IH.distribˡ Γ _ _ _
                                    ○ ⟺ (ι-add _ _ ○ IH.+-cong Γ (ι-mul _ _) (ι-mul _ _)))
        })
      }

    module Rₐ = CommutativeRing Rₐ

    <ₛₐ : Sub (Iₐ ×ᶜ Iₐ)
    <ₛₐ = (ιₐ ⁂ ιₐ) ^* I.<ₛ

    module Rel = OF.Relations regular extensive Rₐ <ₛₐ

    <ₐ⇔ : ∀ {x y : Γ ⇒ Iₐ} → (x Rel.< y) ⇔ ((ιₐ ∘ x) I.< (ιₐ ∘ y))
    <ₐ⇔ = mk⇔ (λ p → ⊩-resp-≈ ⁂∘⟨⟩ (to (⊩-^* (ιₐ ⁂ ιₐ) {I.<ₛ}) p))
              (λ q → from (⊩-^* (ιₐ ⁂ ιₐ) {I.<ₛ}) (⊩-resp-≈ (⟺ ⁂∘⟨⟩) q))

    ≤ₐ⇔ : ∀ {x y : Γ ⇒ Iₐ} → (x Rel.≤ y) ⇔ ((ιₐ ∘ x) I.≤ (ιₐ ∘ y))
    ≤ₐ⇔ {Γ} {x} {y} = mk⇔
      (λ (Rel.mk≤ f) → I.mk≤ λ g p → f g (from <ₐ⇔ (I.<-resp-≈ assoc assoc p)))
      (λ (I.mk≤ f) → Rel.mk≤ λ g p → f g (I.<-resp-≈ sym-assoc sym-assoc (to <ₐ⇔ p)))

    #ₐ⇔ : ∀ {x y : Γ ⇒ Iₐ} → (x Rel.# y) ⇔ ((ιₐ ∘ x) I.# (ιₐ ∘ y))
    #ₐ⇔ {x = x} {y} = mk⇔
      (λ p → let (c , l , r) = to (⊩-∨ {a = ⟨ x , y ⟩} {<ₛₐ} {swap ^* <ₛₐ}) p
             in glue⟨⟩ {φ = I.#ₛ} c
                  (I.#-inl (I.<-resp-≈ sym-assoc sym-assoc (to <ₐ⇔ (⊩-resp-≈ ⟨⟩∘ l))))
                  (I.#-inr (I.<-resp-≈ sym-assoc sym-assoc (to <ₐ⇔
                    (⊩-resp-≈ (sym-assoc ○ (swap∘⟨⟩ ⟩∘⟨refl) ○ ⟨⟩∘)
                      (to (⊩-^* {a = ⟨ x , y ⟩ ∘ e₂ c} _ {<ₛₐ}) r))))))
      (λ p → let (c , l , r) = to I.#⇔ p
             in glue⟨⟩ {φ = Rel.#ₛ} c
                  (Rel.#-inl (from <ₐ⇔ (I.<-resp-≈ assoc assoc l)))
                  (Rel.#-inr (from <ₐ⇔ (I.<-resp-≈ assoc assoc r))))

    orderedField-struct : IsOrderedField Rₐ
    orderedField-struct = record
      { isPseudoOrder = record
        { <ₛ        = <ₛₐ
        ; <-asym    = λ p q → I.<-asym (to <ₐ⇔ p) (to <ₐ⇔ q)
        ; <-cotrans = λ {Γ} {x} {y} p z →
            let (c , l , r) = I.<-cotrans (to <ₐ⇔ p) (ιₐ ∘ z)
            in c , from <ₐ⇔ (I.<-resp-≈ assoc assoc l) , from <ₐ⇔ (I.<-resp-≈ assoc assoc r)
        ; ≤-antisym = λ {Γ} {x} {y} p q → ιₐ-cancel (I.≤-antisym (to ≤ₐ⇔ p) (to ≤ₐ⇔ q))
        }
      ; 0<1          = from <ₐ⇔ (I.<-resp-≈ (⟺ (ι-0 {⊤})) (⟺ (ι-1 {⊤})) I.0<1)
      ; +-mono-<     = λ z p → from <ₐ⇔ (I.<-resp-≈ (⟺ (ι-add _ z)) (⟺ (ι-add _ z)) (I.+-mono-< (ιₐ ∘ z) (to <ₐ⇔ p)))
      ; ·-pos        = λ {Γ} {x} {y} p q → from <ₐ⇔ (I.<-resp-≈ (⟺ (ι-0 {Γ})) (⟺ (ι-mul x y))
                                 (I.·-pos (I.<-resp-≈ (ι-0 {Γ}) refl (to <ₐ⇔ p))
                                          (I.<-resp-≈ (ι-0 {Γ}) refl (to <ₐ⇔ q))))
      ; #⇒invertible = λ {Γ} {x} p → inv-pf {Γ} {x} p
      ; invertible⇒# = λ {Γ} {x} {y} xy=1 →
          from #ₐ⇔ (⊩-resp-≈ (⟨⟩-cong₂ refl (⟺ (ι-0 {Γ})))
            (I.invertible⇒# (⟺ (ι-mul x y) ○ (refl⟩∘⟨ xy=1) ○ (ι-1 {Γ}))))
      }
      where
      inv-pf : ∀ {Γ} {x : Γ ⇒ Iₐ} → x Rel.# Rₐ.0# →
               Locally (λ k → Σ[ y ∈ _ ⇒ Iₐ ] (x ∘ k) Rₐ.· y ≈ Rₐ.1#)
      inv-pf {Γ} {x} p = pureᴸ (witness py , eq)
        where
        x#0 : (ιₐ ∘ x) I.# I.0#
        x#0 = ⊩-resp-≈ (⟨⟩-cong₂ refl (ι-0 {Γ})) (to #ₐ⇔ p)
        inv-x = I.inverse x#0
        y = proj₁ inv-x
        xy=1 = proj₂ inv-x
        py : y ⊩ Approxₛ
        py = factor (approx-inv x#0 xy=1 (unfactor (mk⊩ x refl)))
        eq : (x ∘ id) Rₐ.· witness py ≈ Rₐ.1#
        eq = ιₐ-cancel (ι-mul (x ∘ id) (witness py)
                        ○ IH.*-cong Γ (refl⟩∘⟨ identityʳ) (factors py)
                        ○ xy=1
                        ○ ⟺ (ι-1 {Γ}))

  Fₐ : OrderedField
  Fₐ = record { commutativeRing = Rₐ ; isOrderedField = orderedField-struct }

  private
    module Fₐ = OrderedField Fₐ

  -- The inclusion ιₐ as a homomorphism of ordered fields.
  ι⇒ : OrderedField⇒ Fₐ I
  ι⇒ = record
    { ring⇒ = record
      { arr           = ιₐ
      ; preserves-add = begin
          ιₐ ∘ addₐ                         ≈˘⟨ refl⟩∘⟨ identityʳ ⟩
          ιₐ ∘ (addₐ ∘ id)                  ≈˘⟨ refl⟩∘⟨ (refl⟩∘⟨ η) ⟩
          ιₐ ∘ (addₐ ∘ ⟨ π₁ , π₂ ⟩)         ≈⟨ ι-add π₁ π₂ ⟩
          (ιₐ ∘ π₁) I.+ (ιₐ ∘ π₂)           ≈˘⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟩
          I.add ∘ ((ιₐ ⁂ ιₐ) ∘ ⟨ π₁ , π₂ ⟩) ≈⟨ refl⟩∘⟨ (refl⟩∘⟨ η) ⟩
          I.add ∘ ((ιₐ ⁂ ιₐ) ∘ id)          ≈⟨ refl⟩∘⟨ identityʳ ⟩
          I.add ∘ (ιₐ ⁂ ιₐ)                 ∎
      ; preserves-mul = begin
          ιₐ ∘ mulₐ                         ≈˘⟨ refl⟩∘⟨ identityʳ ⟩
          ιₐ ∘ (mulₐ ∘ id)                  ≈˘⟨ refl⟩∘⟨ (refl⟩∘⟨ η) ⟩
          ιₐ ∘ (mulₐ ∘ ⟨ π₁ , π₂ ⟩)         ≈⟨ ι-mul π₁ π₂ ⟩
          (ιₐ ∘ π₁) I.· (ιₐ ∘ π₂)           ≈˘⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟩
          I.mul ∘ ((ιₐ ⁂ ιₐ) ∘ ⟨ π₁ , π₂ ⟩) ≈⟨ refl⟩∘⟨ (refl⟩∘⟨ η) ⟩
          I.mul ∘ ((ιₐ ⁂ ιₐ) ∘ id)          ≈⟨ refl⟩∘⟨ identityʳ ⟩
          I.mul ∘ (ιₐ ⁂ ιₐ)                 ∎
      ; preserves-0   = ι-zero
      ; preserves-1   = ι-one
      }
    ; preserves-< = to <ₐ⇔
    }

  private
    -- ιₐ preserves ⌜ q ⌝.
    ι-⌜⌝ : ∀ (q : Γ ⇒ Qᶜ) → ιₐ ∘ (arr (embed isRationals Fₐ) ∘ q) ≈ arr (embed isRationals I) ∘ q
    ι-⌜⌝ q = sym-assoc ○ (IsRationals.unique isRationals (OrderedField⇒.ring⇒ ι⇒ ∘⇒ embed isRationals Fₐ) (embed isRationals I) ⟩∘⟨refl)

    -- ιₐ preserves 1/(n+1).
    ι-1/ : ∀ (n : Γ ⇒ N) → ιₐ ∘ 1/[1+_] Fₐ n ≈ 1/[1+_] I n
    ι-1/ {Γ} n = sym-assoc ○ I.inverse-unique (M inv′) (M (proj₂ (positivesInvertible I)))
      where
      r′ = proj₁ (PositivesInvertible-⇒ (OrderedField⇒.ring⇒ ι⇒) (positivesInvertible Fₐ))
      inv′ = proj₂ (PositivesInvertible-⇒ (OrderedField⇒.ring⇒ ι⇒) (positivesInvertible Fₐ))
      ιℕ = fromℕᴿ I.commutativeRing
      M : ∀ {r : N ⇒ I.Carrier} → (ιℕ ∘ s) I.· r ≈ I.1# → (ιℕ ∘ s ∘ n) I.· (r ∘ n) ≈ I.1#
      M {r} p = IH.*-congʳ Γ sym-assoc ○ ⟺ (I.∘-· (ιℕ ∘ s) r n) ○ (p ⟩∘⟨refl) ○ I.∘-1 n

    -- ιₐ reflects Within (hence limits and regularity!).
    reflects-within : ∀ {ε a b : Γ ⇒ Fₐ.Carrier} → Within I (ιₐ ∘ ε) (ιₐ ∘ a) (ιₐ ∘ b) → Within Fₐ ε a b
    reflects-within {ε = ε} {a} {b} (mkWithin u l) = mkWithin
      (from ≤ₐ⇔ (≤-resp-≈ I (⟺ (ι-add a (Fₐ.- b) ○ IH.+-congˡ _ (ι-neg b))) refl u))
      (from ≤ₐ⇔ (≤-resp-≈ I (⟺ (ι-add b (Fₐ.- a) ○ IH.+-congˡ _ (ι-neg a))) refl l))

    reflects-limit : ∀ {q : Γ ×ᶜ N ⇒ Qᶜ} {l : Γ ⇒ Fₐ.Carrier} →
                     IsLimit I (arr (embed isRationals I) ∘ q) (ιₐ ∘ l) →
                     IsLimit Fₐ (arr (embed isRationals Fₐ) ∘ q) l
    reflects-limit {q = q} lim = record { converges = λ g n →
      reflects-within (within-resp-I (⟺ (ι-1/ n)) (begin
        (arr (embed isRationals I) ∘ q) ∘ ⟨ g , n ⟩           ≈⟨ assoc ⟩
        arr (embed isRationals I) ∘ (q ∘ ⟨ g , n ⟩)           ≈˘⟨ ι-⌜⌝ (q ∘ ⟨ g , n ⟩) ⟩
        ιₐ ∘ (arr (embed isRationals Fₐ) ∘ (q ∘ ⟨ g , n ⟩))   ≈⟨ refl⟩∘⟨ sym-assoc ⟩
        ιₐ ∘ ((arr (embed isRationals Fₐ) ∘ q) ∘ ⟨ g , n ⟩)   ∎)
                        assoc
                        (IsLimit.converges lim g n)) }
      where
      open import Categories.Object.Reals.Analysis.Within regular extensive pnno I using () renaming (within-resp to within-resp-I)

  -- Every element of Fₐ is rationally approximable.
  isApproximableₐ : IsRationallyApproximable isRationals Fₐ
  isApproximableₐ = record { approximate = λ x →
    mapᴸ (λ k (q , reg , lim) →
            q , regular-transfer isRationals I Fₐ reg
              , reflects-limit (limit-resp I refl assoc lim))
         (unfactor (mk⊩ x refl)) }

  -- Fₐ is Archimedean (from rational approximability).
  isArchimedeanₐ : IsArchimedean Fₐ
  isArchimedeanₐ = approximable⇒archimedean isRationals Fₐ isApproximableₐ

  -- Choice-free: Fₐ is rationally Cauchy complete!
  isRationallyCompleteₐ : IsRationallyCauchyComplete isRationals Fₐ
  isRationallyCompleteₐ = record { limitℚ = λ {Γ} q rq →
    let rqI = regular-transfer isRationals Fₐ I rq
    in mapᴸ (λ {Δ} k (l , lim) →
         let pl : l ⊩ Approxₛ
             pl = factor (pureᴸ (q ∘ (k ⁂ id) , regular-transfer-k k rqI , lim-eq k lim))
             lₐ = witness pl
         in lₐ , limit-resp Fₐ sym-assoc refl (reflects-limit (limit-resp I assoc (⟺ (factors pl)) lim)))
         (IsRationallyCauchyComplete.limitℚ rcI q rqI) }
    where
    open import Categories.Object.Reals.Analysis.Within regular extensive pnno I using () renaming (within-resp to within-resp-I)
    regular-transfer-k : ∀ {Γ Δ} (k : Δ ⇒ Γ) {q : Γ ×ᶜ N ⇒ Qᶜ} →
                         IsRegular I (arr (embed isRationals I) ∘ q) →
                         IsRegular I (arr (embed isRationals I) ∘ (q ∘ (k ⁂ id)))
    regular-transfer-k {Γ} {Δ} k {q} r = record { modulus = λ {E} g m n →
      within-resp-I refl (eq g m) (eq g n) (IsRegular.modulus r (k ∘ g) m n) }
      where
      eq : ∀ {E} (g : E ⇒ Δ) (m : E ⇒ N) →
           (arr (embed isRationals I) ∘ q) ∘ ⟨ k ∘ g , m ⟩ ≈
           (arr (embed isRationals I) ∘ (q ∘ (k ⁂ id))) ∘ ⟨ g , m ⟩
      eq g m = begin
        (arr (embed isRationals I) ∘ q) ∘ ⟨ k ∘ g , m ⟩           ≈˘⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ ⟩
        (arr (embed isRationals I) ∘ q) ∘ ⟨ k ∘ g , id ∘ m ⟩      ≈˘⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟩
        (arr (embed isRationals I) ∘ q) ∘ ((k ⁂ id) ∘ ⟨ g , m ⟩)  ≈⟨ sym-assoc ⟩
        ((arr (embed isRationals I) ∘ q) ∘ (k ⁂ id)) ∘ ⟨ g , m ⟩  ≈⟨ assoc ⟩∘⟨refl ⟩
        (arr (embed isRationals I) ∘ (q ∘ (k ⁂ id))) ∘ ⟨ g , m ⟩ ∎
    lim-eq : ∀ {Γ Δ} (k : Δ ⇒ Γ) {q : Γ ×ᶜ N ⇒ Qᶜ} {l : Δ ⇒ I.Carrier} →
             IsLimit I ((arr (embed isRationals I) ∘ q) ∘ (k ⁂ id)) l →
             IsLimit I (arr (embed isRationals I) ∘ (q ∘ (k ⁂ id))) (l ∘ id)
    lim-eq k lim = record { converges = λ g n →
      within-resp-I refl (assoc ⟩∘⟨refl) (⟺ identityʳ ⟩∘⟨refl) (IsLimit.converges lim g n) }

  Fₐℚ : ℝℚ-Field isRationals
  Fₐℚ = record
    { orderedField               = Fₐ
    ; isArchimedean              = isArchimedeanₐ
    ; isRationallyCauchyComplete = isRationallyCompleteₐ
    }

  -- Under CountableChoice, Fₐ upgrades to a full ℝ-Field in 1 line.
  Fₐℝ : Seq.CountableChoice regular extensive pnno → ℝ-Field
  Fₐℝ cc = record
    { orderedField     = Fₐ
    ; isArchimedean    = isArchimedeanₐ
    ; isCauchyComplete = CC.choice⇒cauchy isRationals Fₐ cc isArchimedeanₐ
                           isApproximableₐ isRationallyCompleteₐ
    }

  -- Any section f : I ⇒ Fₐ forces every element of I to be rationally approximable.
  section⇒approximable : OrderedField⇒ I Fₐ → IsRationallyApproximable isRationals I
  section⇒approximable f = record { approximate = λ x →
    let f-sec : ιₐ ∘ OrderedField⇒.arr f ≈ id
        f-sec = ⇒-unique isRationals I I archI (ι⇒ ∘⇒ᴼ f) (OF.id⇒ᴼ regular extensive)
        eq : ιₐ ∘ (OrderedField⇒.arr f ∘ x) ≈ x
        eq = sym-assoc ○ (f-sec ⟩∘⟨refl) ○ identityˡ
    in unfactor (mk⊩ (OrderedField⇒.arr f ∘ x) eq) }

------------------------------------------------------------------------
-- Headline theorems

module _ (heyting : Logic.HeytingSubobjects regular extensive)
         {ℚ : CommutativeRing} (isRationals : IsRationals ℚ)
         (ℚ^N : Seq.SequenceObject regular extensive pnno (CommutativeRing.Carrier ℚ)) where

  -- Choice-free: an initial object of ℝℚ-Fields is rationally approximable.
  approximable-from-initialℚ :
    (U : RationallyCauchyRealsᵁ isRationals) →
    IsRationallyApproximable isRationals (RationallyCauchyRealsᵁ.orderedField U)
  approximable-from-initialℚ U =
    S.section⇒approximable (Ini.IsInitial.! (RationallyCauchyRealsᵁ.isInitial U) {S.Fₐℚ})
    where
    module S = SubfieldOf heyting isRationals ℚ^N
                 (RationallyCauchyRealsᵁ.orderedField U)
                 (RationallyCauchyRealsᵁ.isArchimedean U)
                 (RationallyCauchyRealsᵁ.isRationallyCauchyComplete U)

  -- Choice-free: an initial object of ℝℚ-Fields is a RationallyCauchyReals.
  universal⇒rationallyCauchy-subfield :
    RationallyCauchyRealsᵁ isRationals →
    RationallyCauchyReals isRationals
  universal⇒rationallyCauchy-subfield U = record
    { orderedField               = RationallyCauchyRealsᵁ.orderedField U
    ; isRationallyCauchyComplete = RationallyCauchyRealsᵁ.isRationallyCauchyComplete U
    ; isRationallyApproximable   = approximable-from-initialℚ U
    }

  -- With CountableChoice: an initial object of ℝ-Fields is rationally approximable.
  approximable-from-initial :
    Seq.CountableChoice regular extensive pnno →
    (U : CauchyRealsᵁ isRationals) →
    IsRationallyApproximable isRationals (CauchyRealsᵁ.orderedField U)
  approximable-from-initial cc U =
    S.section⇒approximable (Ini.IsInitial.! (CauchyRealsᵁ.isInitial U) {S.Fₐℝ cc})
    where
    module S = SubfieldOf heyting isRationals ℚ^N
                 (CauchyRealsᵁ.orderedField U)
                 (CauchyRealsᵁ.isArchimedean U)
                 (cauchy⇒rationally isRationals
                   (CauchyRealsᵁ.orderedField U)
                   (CauchyRealsᵁ.isCauchyComplete U))

  -- With CountableChoice: an initial object of ℝ-Fields is a CauchyReals.
  universal⇒cauchy-subfield :
    Seq.CountableChoice regular extensive pnno →
    CauchyRealsᵁ isRationals →
    CauchyReals isRationals
  universal⇒cauchy-subfield cc U = record
    { orderedField             = CauchyRealsᵁ.orderedField U
    ; isCauchyComplete         = CauchyRealsᵁ.isCauchyComplete U
    ; isRationallyApproximable = approximable-from-initial cc U
    }
