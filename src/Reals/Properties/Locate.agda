{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cuts are arbitrarily narrow (M7): for 0 < δ, locally there is a ∈ L
-- with a + δ ∈ U.
--
-- Classically: walk up from a₀ ∈ L in steps of σ, 0 < σ < δ. If
-- x = a₀ + n σ ∈ L, locatedness at x + σ < x + δ gives x + σ ∈ L (take
-- another step) or x + δ ∈ U (done, with a = x). Some a₀ + n σ lies
-- above b₀ ∈ U (Archimedean), so the walk cannot stay in L. Internally
-- the walk is induction on the PNNO (Internal.Induction) for the formula
-- "done ∨ a₀ + n σ ∈ L" over the parameters (γ, δ, σ, a₀) with
-- a₀ ∈ L and σ < δ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Locate
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; ∘-suc) renaming (zero to zeroᴺ; suc to sucᴺ)
open NO cartesian pnno using (fromℕᴿ; fromℕᴿ-zero; fromℕᴿ-suc)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  fromℕ : N ⇒ Qᶜ
  fromℕ = fromℕᴿ ℚ

------------------------------------------------------------------------
-- The formula "∃ a. a ∈ L ∧ a + δ ∈ U" in (γ, δ).

module _ {Γ} (L U : Sub (Γ ×ᶜ Qᶜ)) where
  GapL GapU Gap-body : Sub ((Γ ×ᶜ Qᶜ) ×ᶜ Qᶜ)
  GapL = ⟨ π₁ ∘ π₁ , π₂ ⟩ ^* L
  GapU = ⟨ π₁ ∘ π₁ , π₂ ℚ.+ π₂ ∘ π₁ ⟩ ^* U
  Gap-body = GapL ∧ₛ GapU

  opaque
    Gapₛ : Sub (Γ ×ᶜ Qᶜ)
    Gapₛ = ∃ₛ π₁ Gap-body

    Gap-intro : ∀ {Δ} (g : Δ ⇒ Γ) (δ a : Δ ⇒ Qᶜ) →
                ⟨ g , a ⟩ ⊩ L → ⟨ g , a ℚ.+ δ ⟩ ⊩ U → ⟨ g , δ ⟩ ⊩ Gapₛ
    Gap-intro {Δ} g δ a l u =
      ⊩-resp-≈ {φ = Gapₛ} project₁ (⊩-∃-intro π₁ {φ = Gap-body} {b = b}
        (from (⊩-∧ {a = b} {φ = GapL} {ψ = GapU})
          ( from (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ⟩ {L}) (⊩-resp-≈ {φ = L} (⟺ eqL) l)
          , from (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ℚ.+ π₂ ∘ π₁ ⟩ {U}) (⊩-resp-≈ {φ = U} (⟺ eqU) u))))
      where
      b : Δ ⇒ (Γ ×ᶜ Qᶜ) ×ᶜ Qᶜ
      b = ⟨ ⟨ g , δ ⟩ , a ⟩
      p₁₁ : (π₁ ∘ π₁) ∘ b ≈ g
      p₁₁ = pullʳ project₁ ○ project₁
      eqL : ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ b ≈ ⟨ g , a ⟩
      eqL = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ project₂
      eqU : ⟨ π₁ ∘ π₁ , π₂ ℚ.+ π₂ ∘ π₁ ⟩ ∘ b ≈ ⟨ g , a ℚ.+ δ ⟩
      eqU = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ (ℚ.∘-+ π₂ (π₂ ∘ π₁) b ○ QH.+-cong Δ project₂ (pullʳ project₁ ○ project₂))

    Gap-elim : ∀ {Δ} (g : Δ ⇒ Γ) (δ : Δ ⇒ Qᶜ) → ⟨ g , δ ⟩ ⊩ Gapₛ →
               Σ[ c ∈ Cover Δ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
                 (⟨ g ∘ cover c , a ⟩ ⊩ L × ⟨ g ∘ cover c , a ℚ.+ δ ∘ cover c ⟩ ⊩ U)
    Gap-elim {Δ} g δ h = go (to (⊩-∃ {a = ⟨ g , δ ⟩} π₁ {Gap-body}) h)
      where
      go : (Σ[ c ∈ Cover Δ ] Σ[ b ∈ Γ′ c ⇒ (Γ ×ᶜ Qᶜ) ×ᶜ Qᶜ ]
              (π₁ ∘ b ≈ ⟨ g , δ ⟩ ∘ cover c × b ⊩ Gap-body)) →
           Σ[ c ∈ Cover Δ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ g ∘ cover c , a ⟩ ⊩ L × ⟨ g ∘ cover c , a ℚ.+ δ ∘ cover c ⟩ ⊩ U)
      go (c , b , eq , m) =
          c , π₂ ∘ b
        , ⊩-resp-≈ {φ = L} eqL (to (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ⟩ {L}) (proj₁ lu))
        , ⊩-resp-≈ {φ = U} eqU (to (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ℚ.+ π₂ ∘ π₁ ⟩ {U}) (proj₂ lu))
        where
        lu : b ⊩ GapL × b ⊩ GapU
        lu = to (⊩-∧ {a = b} {φ = GapL} {ψ = GapU}) m
        p₁₁ : (π₁ ∘ π₁) ∘ b ≈ g ∘ cover c
        p₁₁ = pullʳ eq ○ pullˡ project₁
        p₂₁ : (π₂ ∘ π₁) ∘ b ≈ δ ∘ cover c
        p₂₁ = pullʳ eq ○ pullˡ project₂
        eqL : ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ b ≈ ⟨ g ∘ cover c , π₂ ∘ b ⟩
        eqL = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ refl
        eqU : ⟨ π₁ ∘ π₁ , π₂ ℚ.+ π₂ ∘ π₁ ⟩ ∘ b ≈ ⟨ g ∘ cover c , π₂ ∘ b ℚ.+ δ ∘ cover c ⟩
        eqU = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ (ℚ.∘-+ π₂ (π₂ ∘ π₁) b ○ QH.+-cong _ refl p₂₁)

------------------------------------------------------------------------
-- The walk.

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module IC = S.IsCut ic

    -- parameters ((γ , δ) , (σ , a₀))
    X : Obj
    X = (Γ ×ᶜ Qᶜ) ×ᶜ (Qᶜ ×ᶜ Qᶜ)
    γX : X ⇒ Γ
    γX = π₁ ∘ π₁
    δX σX aX : X ⇒ Qᶜ
    δX = π₂ ∘ π₁
    σX = π₁ ∘ π₂
    aX = π₂ ∘ π₂

    -- a₀ ∈ L and σ < δ
    HypL HypS : Sub X
    HypL = ⟨ γX , aX ⟩ ^* L
    HypS = ⟨ σX , δX ⟩ ^* ℚo.<ₛ

    Hyp : Sub X
    Hyp = HypL ∧ₛ HypS

    A : Obj
    A = domₛ Hyp
    γ : A ⇒ Γ
    γ = γX ∘ ιₛ Hyp
    δᴬ σ a₀ : A ⇒ Qᶜ
    δᴬ  = δX ∘ ιₛ Hyp
    σ  = σX ∘ ιₛ Hyp
    a₀ = aX ∘ ιₛ Hyp

    -- a₀ + n σ
    pt : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → D ⇒ Qᶜ
    pt k n = a₀ ∘ k ℚ.+ (fromℕ ∘ n) ℚ.· (σ ∘ k)

    PG PM Pₛ : Sub (A ×ᶜ N)
    PG = ⟨ γ ∘ π₁ , δᴬ ∘ π₁ ⟩ ^* Gapₛ L U
    PM = ⟨ γ ∘ π₁ , pt π₁ π₂ ⟩ ^* L
    Pₛ = PG ∨ₛ PM

    -- the hypotheses at a stage
    hyp : ∀ {D} (k : D ⇒ A) → ⟨ γ ∘ k , a₀ ∘ k ⟩ ⊩ L × σ ∘ k ℚo.< δᴬ ∘ k
    hyp k =
        ⊩-resp-≈ {φ = L} eq₁ (to (⊩-^* {a = ιₛ Hyp ∘ k} ⟨ γX , aX ⟩ {L}) (proj₁ ls))
      , ⊩-resp-≈ {φ = ℚo.<ₛ} eq₂ (to (⊩-^* {a = ιₛ Hyp ∘ k} ⟨ σX , δX ⟩ {ℚo.<ₛ}) (proj₂ ls))
      where
      ls : ιₛ Hyp ∘ k ⊩ HypL × ιₛ Hyp ∘ k ⊩ HypS
      ls = to (⊩-∧ {a = ιₛ Hyp ∘ k} {φ = HypL} {ψ = HypS}) (⊩-stable {φ = Hyp} k (⊩-ι Hyp))
      eq₁ : ⟨ γX , aX ⟩ ∘ (ιₛ Hyp ∘ k) ≈ ⟨ γ ∘ k , a₀ ∘ k ⟩
      eq₁ = ⟨⟩∘ ○ ⟨⟩-cong₂ sym-assoc sym-assoc
      eq₂ : ⟨ σX , δX ⟩ ∘ (ιₛ Hyp ∘ k) ≈ ⟨ σ ∘ k , δᴬ ∘ k ⟩
      eq₂ = ⟨⟩∘ ○ ⟨⟩-cong₂ sym-assoc sym-assoc

    pt-∘ : ∀ {D E} (k : D ⇒ A) (n : D ⇒ N) (h : E ⇒ D) → pt k n ∘ h ≈ pt (k ∘ h) (n ∘ h)
    pt-∘ k n h = ℚ.∘-+ _ _ h ○ QH.+-cong _ assoc (ℚ.∘-· _ _ h ○ QH.*-cong _ assoc assoc)

    pt-zero : ∀ {D} (k : D ⇒ A) → pt k zeroᴺ ≈ a₀ ∘ k
    pt-zero {D} k = QH.+-congˡ D (QH.*-congʳ D (fromℕᴿ-zero {R = ℚ}) ○ QH.zeroˡ D (σ ∘ k))
                  ○ QH.+-identityʳ D (a₀ ∘ k)

    pt-suc : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → pt k (sucᴺ n) ≈ pt k n ℚ.+ σ ∘ k
    pt-suc {D} k n =
        QH.+-congˡ D (QH.*-congʳ D (fromℕᴿ-suc {R = ℚ} n)
                      ○ QH.distribʳ D (σ ∘ k) (fromℕ ∘ n) ℚ.1#
                      ○ QH.+-congˡ D (QH.*-identityˡ D (σ ∘ k)))
      ○ QH.sym D (QH.+-assoc D (a₀ ∘ k) ((fromℕ ∘ n) ℚ.· (σ ∘ k)) (σ ∘ k))

    P-gap : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ γ ∘ k , δᴬ ∘ k ⟩ ⊩ Gapₛ L U → ⟨ k , n ⟩ ⊩ Pₛ
    P-gap k n p = ⊩-∨₁ {a = ⟨ k , n ⟩} {φ = PG} {ψ = PM}
      (from (⊩-^* {a = ⟨ k , n ⟩} ⟨ γ ∘ π₁ , δᴬ ∘ π₁ ⟩ {Gapₛ L U}) (⊩-resp-≈ {φ = Gapₛ L U} (⟺ eq) p))
      where
      eq : ⟨ γ ∘ π₁ , δᴬ ∘ π₁ ⟩ ∘ ⟨ k , n ⟩ ≈ ⟨ γ ∘ k , δᴬ ∘ k ⟩
      eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₁)

    P-mem : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ γ ∘ k , pt k n ⟩ ⊩ L → ⟨ k , n ⟩ ⊩ Pₛ
    P-mem k n p = ⊩-∨₂ {a = ⟨ k , n ⟩} {φ = PG} {ψ = PM}
      (from (⊩-^* {a = ⟨ k , n ⟩} ⟨ γ ∘ π₁ , pt π₁ π₂ ⟩ {L}) (⊩-resp-≈ {φ = L} (⟺ eq) p))
      where
      eq : ⟨ γ ∘ π₁ , pt π₁ π₂ ⟩ ∘ ⟨ k , n ⟩ ≈ ⟨ γ ∘ k , pt k n ⟩
      eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁)
             (pt-∘ π₁ π₂ ⟨ k , n ⟩ ○ QH.+-cong _ (refl⟩∘⟨ project₁)
               (QH.*-cong _ (refl⟩∘⟨ project₂) (refl⟩∘⟨ project₁)))

    P-elim : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ k , n ⟩ ⊩ Pₛ →
             Σ[ b ∈ BinaryCover D ]
               (⟨ γ ∘ (k ∘ e₁ b) , δᴬ ∘ (k ∘ e₁ b) ⟩ ⊩ Gapₛ L U ×
                ⟨ γ ∘ (k ∘ e₂ b) , pt (k ∘ e₂ b) (n ∘ e₂ b) ⟩ ⊩ L)
    P-elim {D} k n p = go (to (⊩-∨ {a = ⟨ k , n ⟩} {φ = PG} {ψ = PM}) p)
      where
      eqG : ∀ b → ⟨ γ ∘ π₁ , δᴬ ∘ π₁ ⟩ ∘ ⟨ k ∘ e₁ b , n ∘ e₁ b ⟩ ≈ ⟨ γ ∘ (k ∘ e₁ b) , δᴬ ∘ (k ∘ e₁ b) ⟩
      eqG b = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₁)
      eqM : ∀ b → ⟨ γ ∘ π₁ , pt π₁ π₂ ⟩ ∘ ⟨ k ∘ e₂ b , n ∘ e₂ b ⟩ ≈ ⟨ γ ∘ (k ∘ e₂ b) , pt (k ∘ e₂ b) (n ∘ e₂ b) ⟩
      eqM b = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁)
             (pt-∘ π₁ π₂ _ ○ QH.+-cong _ (refl⟩∘⟨ project₁)
               (QH.*-cong _ (refl⟩∘⟨ project₂) (refl⟩∘⟨ project₁)))
      go : (Σ[ b ∈ BinaryCover D ] (⟨ k , n ⟩ ∘ e₁ b ⊩ PG × ⟨ k , n ⟩ ∘ e₂ b ⊩ PM)) →
           Σ[ b ∈ BinaryCover D ]
             (⟨ γ ∘ (k ∘ e₁ b) , δᴬ ∘ (k ∘ e₁ b) ⟩ ⊩ Gapₛ L U ×
              ⟨ γ ∘ (k ∘ e₂ b) , pt (k ∘ e₂ b) (n ∘ e₂ b) ⟩ ⊩ L)
      go (b , l , r) = b
        , ⊩-resp-≈ {φ = Gapₛ L U} (refl⟩∘⟨ ⟨⟩∘ ○ eqG b)
            (to (⊩-^* {a = ⟨ k , n ⟩ ∘ e₁ b} ⟨ γ ∘ π₁ , δᴬ ∘ π₁ ⟩ {Gapₛ L U}) l)
        , ⊩-resp-≈ {φ = L} (refl⟩∘⟨ ⟨⟩∘ ○ eqM b)
            (to (⊩-^* {a = ⟨ k , n ⟩ ∘ e₂ b} ⟨ γ ∘ π₁ , pt π₁ π₂ ⟩ {L}) r)

    base : ∀ {D} (k : D ⇒ A) → ⟨ k , zeroᴺ ⟩ ⊩ Pₛ
    base k = P-mem k zeroᴺ (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ refl (⟺ (pt-zero k))) (proj₁ (hyp k)))

    -- one step from a point in L
    step-mem : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ γ ∘ k , pt k n ⟩ ⊩ L → ⟨ k , sucᴺ n ⟩ ⊩ Pₛ
    step-mem {D} k n m = go (IC.located (γ ∘ k) lt)
      where
      lt : pt k n ℚ.+ σ ∘ k ℚo.< pt k n ℚ.+ δᴬ ∘ k
      lt = OFP.+-monoˡ-< Qf (pt k n) (proj₂ (hyp k))
      eqL : ∀ (b : BinaryCover D) → (pt k n ℚ.+ σ ∘ k) ∘ e₁ b ≈ pt (k ∘ e₁ b) (sucᴺ n ∘ e₁ b)
      eqL b = ⟺ (pt-suc k n ⟩∘⟨refl) ○ pt-∘ k (sucᴺ n) (e₁ b)
      eqU : ∀ (b : BinaryCover D) → (pt k n ℚ.+ δᴬ ∘ k) ∘ e₂ b ≈ pt k n ∘ e₂ b ℚ.+ δᴬ ∘ (k ∘ e₂ b)
      eqU b = ℚ.∘-+ _ _ (e₂ b) ○ QH.+-congˡ _ assoc
      go : Σ[ b ∈ BinaryCover D ]
             (⟨ (γ ∘ k) ∘ e₁ b , (pt k n ℚ.+ σ ∘ k) ∘ e₁ b ⟩ ⊩ L ×
              ⟨ (γ ∘ k) ∘ e₂ b , (pt k n ℚ.+ δᴬ ∘ k) ∘ e₂ b ⟩ ⊩ U) →
           ⟨ k , sucᴺ n ⟩ ⊩ Pₛ
      go (b , l , u) = Cuts.glue⟨⟩ {x = k} {y = sucᴺ n} {φ = Pₛ} b
        (P-mem (k ∘ e₁ b) (sucᴺ n ∘ e₁ b) (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ assoc (eqL b)) l))
        (P-gap (k ∘ e₂ b) (sucᴺ n ∘ e₂ b)
          (Gap-intro L U (γ ∘ (k ∘ e₂ b)) (δᴬ ∘ (k ∘ e₂ b)) (pt k n ∘ e₂ b)
            (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ assoc refl) (Cuts.⊩-later {φ = L} (e₂ b) m))
            (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ assoc (eqU b)) u)))

    stepP : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ k , n ⟩ ⊩ Pₛ → ⟨ k , sucᴺ n ⟩ ⊩ Pₛ
    stepP {D} k n p = go (P-elim k n p)
      where
      go : Σ[ b ∈ BinaryCover D ]
             (⟨ γ ∘ (k ∘ e₁ b) , δᴬ ∘ (k ∘ e₁ b) ⟩ ⊩ Gapₛ L U ×
              ⟨ γ ∘ (k ∘ e₂ b) , pt (k ∘ e₂ b) (n ∘ e₂ b) ⟩ ⊩ L) →
           ⟨ k , sucᴺ n ⟩ ⊩ Pₛ
      go (b , g , m) = Cuts.glue⟨⟩ {x = k} {y = sucᴺ n} {φ = Pₛ} b
        (P-gap (k ∘ e₁ b) (sucᴺ n ∘ e₁ b) g)
        (⊩-resp-≈ {φ = Pₛ} (⟨⟩-cong₂ refl (⟺ (∘-suc n (e₂ b)))) (step-mem (k ∘ e₂ b) (n ∘ e₂ b) m))

    walk : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ k , n ⟩ ⊩ Pₛ
    walk = N-ind-⊩ Pₛ base stepP

  ----------------------------------------------------------------------
  -- The walk ends: a ∈ L, b ∈ U, 0 < δ ⇒ ∃ a′. a′ ∈ L ∧ a′ + δ ∈ U.

  narrow : ∀ {D} (g : D ⇒ Γ) {δ′ a b : D ⇒ Qᶜ} → ℚ.0# ℚo.< δ′ →
           ⟨ g , a ⟩ ⊩ L → ⟨ g , b ⟩ ⊩ U → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
  narrow {D} g {δ′} {a} {b} 0<δ l u = go₁ (OFP.dense Qf 0<δ)
    where
    go₁ : Σ[ σ′ ∈ D ⇒ Qᶜ ] (ℚ.0# ℚo.< σ′ × σ′ ℚo.< δ′) → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
    go₁ (σ′ , 0<σ , σ<δ) = go₂ (ℚo.inverse (ℚo.#-inr 0<σ))
      where
      go₂ : Σ[ s ∈ D ⇒ Qᶜ ] σ′ ℚ.· s ≈ ℚ.1# → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
      go₂ (s , σs) = go₃ (Ordered.archimedean isRationals ((b ℚ.- a) ℚ.· s))
        where
        u₀ : D ⇒ X
        u₀ = ⟨ ⟨ g , δ′ ⟩ , ⟨ σ′ , a ⟩ ⟩
        eL : ⟨ γX , aX ⟩ ∘ u₀ ≈ ⟨ g , a ⟩
        eL = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁ ○ project₁) (pullʳ project₂ ○ project₂)
        eS : ⟨ σX , δX ⟩ ∘ u₀ ≈ ⟨ σ′ , δ′ ⟩
        eS = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₂ ○ project₁) (pullʳ project₁ ○ project₂)
        hyp₀ : u₀ ⊩ Hyp
        hyp₀ = from (⊩-∧ {a = u₀} {φ = HypL} {ψ = HypS})
          ( from (⊩-^* {a = u₀} ⟨ γX , aX ⟩ {L}) (⊩-resp-≈ {φ = L} (⟺ eL) l)
          , from (⊩-^* {a = u₀} ⟨ σX , δX ⟩ {ℚo.<ₛ}) (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ eS) σ<δ))
        k : D ⇒ A
        k = witness hyp₀
        on : ∀ {Y} (f : X ⇒ Y) → (f ∘ ιₛ Hyp) ∘ k ≈ f ∘ u₀
        on f = pullʳ (factors hyp₀)
        eγ : γ ∘ k ≈ g
        eγ = on γX ○ pullʳ project₁ ○ project₁
        eσ : σ ∘ k ≈ σ′
        eσ = on σX ○ pullʳ project₂ ○ project₁
        ea : a₀ ∘ k ≈ a
        ea = on aX ○ pullʳ project₂ ○ project₂
        eδ : δᴬ ∘ k ≈ δ′
        eδ = on δX ○ pullʳ project₁ ○ project₂
        go₃ : Σ[ n ∈ D ⇒ N ] (b ℚ.- a) ℚ.· s ℚo.< fromℕ ∘ n → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
        go₃ (n , arch) = go₄ (P-elim k n (walk k n))
          where
          cancel : ((b ℚ.- a) ℚ.· s) ℚ.· σ′ ≈ b ℚ.- a
          cancel = QH.*-assoc D (b ℚ.- a) s σ′ ○ QH.*-congˡ D (QH.*-comm D s σ′ ○ σs)
                 ○ QH.*-identityʳ D (b ℚ.- a)
          shift : a ℚ.+ (b ℚ.- a) ≈ b
          shift = QH.+-congˡ D (QH.+-comm D b (ℚ.- a)) ○ QH.sym D (QH.+-assoc D a (ℚ.- a) b)
                ○ QH.+-congʳ D (QH.-‿inverseʳ D a) ○ QH.+-identityˡ D b
          b<pt : b ℚo.< pt k n
          b<pt = ℚo.<-resp-≈ shift (QH.+-cong D (QH.sym D ea) (QH.*-congˡ D (QH.sym D eσ)))
                   (OFP.+-monoˡ-< Qf a (ℚo.<-resp-≈ cancel refl (OFP.·-monoʳ-< Qf 0<σ arch)))
          go₄ : Σ[ bc ∈ BinaryCover D ]
                  (⟨ γ ∘ (k ∘ e₁ bc) , δᴬ ∘ (k ∘ e₁ bc) ⟩ ⊩ Gapₛ L U ×
                   ⟨ γ ∘ (k ∘ e₂ bc) , pt (k ∘ e₂ bc) (n ∘ e₂ bc) ⟩ ⊩ L) →
                ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
          go₄ (bc , gap , m) = Cuts.glue⟨⟩ {x = g} {y = δ′} {φ = Gapₛ L U} bc
            (⊩-resp-≈ {φ = Gapₛ L U} (⟨⟩-cong₂ (sym-assoc ○ (eγ ⟩∘⟨refl)) (sym-assoc ○ (eδ ⟩∘⟨refl))) gap)
            (⊩-initial {φ = Gapₛ L U} (ℚo.<-asym
              (Cuts.L<U ic (γ ∘ (k ∘ e₂ bc)) m
                (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ pushγ refl) (Cuts.⊩-later {φ = U} (e₂ bc) u)))
              (ℚo.<-resp-≈ refl (pt-∘ k n (e₂ bc)) (ℚo.<-stable (e₂ bc) b<pt))))
            where
            pushγ : g ∘ e₂ bc ≈ γ ∘ (k ∘ e₂ bc)
            pushγ = ⟺ (sym-assoc ○ (eγ ⟩∘⟨refl))

  ----------------------------------------------------------------------
  -- Without given inhabitants: L and U are inhabited locally.

  private
    at-stage : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} →
               (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ φ) →
               ∀ {D} (g : D ⇒ Γ) → Σ[ d ∈ Cover D ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ g ∘ cover d , q ⟩ ⊩ φ
    at-stage {φ} (c , q , m) {D} g = go (pullback-cover c g)
      where
      go : Σ[ d ∈ Cover D ] Σ[ k ∈ Γ′ d ⇒ Γ′ c ] g ∘ cover d ≈ cover c ∘ k →
           Σ[ d ∈ Cover D ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ g ∘ cover d , q ⟩ ⊩ φ
      go (d , k , eq) = d , q ∘ k , ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ eq) refl) (Cuts.⊩-later {φ = φ} k m)

  locate : ∀ {D} (g : D ⇒ Γ) {δ′ : D ⇒ Qᶜ} → ℚ.0# ℚo.< δ′ → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
  locate {D} g {δ′} 0<δ = goL (at-stage IC.inhabitedL g)
    where
    pos : ∀ {E} (h : E ⇒ D) → ℚ.0# ℚo.< δ′ ∘ h
    pos h = ℚo.<-resp-≈ (ℚ.∘-0 h) refl (ℚo.<-stable h 0<δ)
    goL : Σ[ d ∈ Cover D ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ g ∘ cover d , q ⟩ ⊩ L → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
    goL (d₁ , a , l) = ⊩-local {a = ⟨ g , δ′ ⟩} {φ = Gapₛ L U} d₁
      (⊩-resp-≈ {φ = Gapₛ L U} (⟺ ⟨⟩∘) (goU (at-stage IC.inhabitedU (g ∘ cover d₁))))
      where
      goU : Σ[ d ∈ Cover (Γ′ d₁) ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ (g ∘ cover d₁) ∘ cover d , q ⟩ ⊩ U →
            ⟨ g ∘ cover d₁ , δ′ ∘ cover d₁ ⟩ ⊩ Gapₛ L U
      goU (d₂ , b , u) = ⊩-local {a = ⟨ g ∘ cover d₁ , δ′ ∘ cover d₁ ⟩} {φ = Gapₛ L U} d₂
        (⊩-resp-≈ {φ = Gapₛ L U} (⟨⟩-cong₂ refl sym-assoc ○ ⟺ ⟨⟩∘)
          (narrow ((g ∘ cover d₁) ∘ cover d₂) (pos (cover d₁ ∘ cover d₂))
            (Cuts.⊩-later {φ = L} (cover d₂) l) u))
