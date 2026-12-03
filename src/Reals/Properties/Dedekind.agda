{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Dedekind reals are terminal among Archimedean ordered fields
-- (Johnstone, Elephant D4.7; Troelstra–van Dalen 5.5; HoTT book
-- §11.2).
--
-- For an Archimedean F and Dedekind reals R, x : Γ ⇒ F has an image
-- v : Γ ⇒ R: the same rationals lie below (and above) x and v. The
-- cut of x has a value locally; values are unique (density in R), so
-- the value descends along the cover. The generic part (images respect
-- +, ·, <, and assemble into a map) lives in Images.agda.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.Dedekind
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Algebra.Properties.Ring as RingProperties
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N) renaming (suc to sucᴺ)
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver
open import Categories.Object.NumberObjects cartesian pnno
open import Reals.Specification regular extensive pnno
open import Reals.Properties.Density regular extensive pnno
  using (Dense; density; Dense⁺; density⁺; up; invℚ; add-sub)
open import Reals.Properties.Images regular extensive pnno
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂; _⁂_; ⁂∘⟨⟩; η) renaming (_×_ to _×ᶜ_)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)
open Cover using (Γ′; cover)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open Terminal (Cartesian.terminal cartesian) using (!; !-unique₂)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)
open CommutativeRing⇒ using (arr)
------------------------------------------------------------------------
-- The cut of an element; its value is an image

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ)
         (R : DedekindReals isRationals) (F : OrderedField) (arch : IsArchimedean F) where
  private
    module R = DedekindReals R
    module F = OrderedField F
    module ℚ = CommutativeRing ℚ
    RF = R.orderedField
  open Map isRationals F arch RF R.isArchimedean

  ----------------------------------------------------------------------
  -- The cut of x

  Lₓ Uₓ : ∀ {Γ} → Γ ⇒ F.Carrier → Sub (Γ ×ᶜ Qᶜ)
  Lₓ x = ⟨ arr (embed isRationals F) ∘ π₂ , x ∘ π₁ ⟩ ^* F.<ₛ
  Uₓ x = ⟨ x ∘ π₁ , arr (embed isRationals F) ∘ π₂ ⟩ ^* F.<ₛ

  ⊩-Lₓ : ∀ {Γ Δ} {x : Γ ⇒ F.Carrier} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lₓ x ⇔ ⌜ q ⌝F F.< x ∘ g
  ⊩-Lₓ {x = x} g q = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {F.<ₛ}) p))
                          (λ p → from (⊩-^* _ {F.<ₛ}) (⊩-resp-≈ (⟺ eq) p))
    where
    eq : ⟨ arr (embed isRationals F) ∘ π₂ , x ∘ π₁ ⟩ ∘ ⟨ g , q ⟩ ≈ ⟨ ⌜ q ⌝F , x ∘ g ⟩
    eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₂) (pullʳ project₁)

  ⊩-Uₓ : ∀ {Γ Δ} {x : Γ ⇒ F.Carrier} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Uₓ x ⇔ x ∘ g F.< ⌜ q ⌝F
  ⊩-Uₓ {x = x} g q = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {F.<ₛ}) p))
                          (λ p → from (⊩-^* _ {F.<ₛ}) (⊩-resp-≈ (⟺ eq) p))
    where
    eq : ⟨ x ∘ π₁ , arr (embed isRationals F) ∘ π₂ ⟩ ∘ ⟨ g , q ⟩ ≈ ⟨ x ∘ g , ⌜ q ⌝F ⟩
    eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₂)

  cutₓ : ∀ {Γ} (x : Γ ⇒ F.Carrier) → IsCut isRationals (Lₓ x) (Uₓ x)
  cutₓ {Γ} x = record
    { inhabitedL = inhL
    ; inhabitedU = inhU
    ; roundedL   = rL
    ; roundedU   = rU
    ; disjoint   = λ g q pl pu → F.<-asym (to (⊩-Lₓ g q) pl) (to (⊩-Uₓ g q) pu)
    ; located    = loc
    }
    where
    inhL : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Lₓ x
    inhL =
      let (c , n , p) = IsArchimedean.archimedean arch (F.- x)
      in c , ℚ.- (ιQ ∘ n)
           , from (⊩-Lₓ (cover c) _)
               (F.<-resp-≈ (⟺ (arr-neg E _ ○ HF.-‿cong _ (nat n))) refl
                 (neg-swap (F.<-resp-≈ (F.∘-- x (cover c)) refl p)))

    inhU : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Uₓ x
    inhU =
      let (c , n , p) = IsArchimedean.archimedean arch x
      in c , ιQ ∘ n , from (⊩-Uₓ (cover c) _) (F.<-resp-≈ refl (⟺ (nat n)) p)

    rL : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
         ⟨ g , q ⟩ ⊩ Lₓ x ⇔ (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ Lₓ x))
    rL {Δ} g q = mk⇔ (λ p → go (density⁺ isRationals F arch {x = ⌜ q ⌝F} {y = x ∘ g} (to (⊩-Lₓ g q) p))) back
      where
      go : Dense⁺ isRationals F ⌜ q ⌝F (x ∘ g) →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ Lₓ x)
      go (c , q′ , m , l , r) =
        c , q ∘ cover c ℚ.+ inv m , ℚ-up (q ∘ cover c) m
          , from (⊩-Lₓ (g ∘ cover c) _)
              (F.<-resp-≈ (⟺ (arr-+ E _ _)) assoc
                (F.<-trans (F.+-mono-< ⌜ inv m ⌝F (F.<-resp-≈ assoc refl l))
                           (F.<-resp-≈ (arr-+ E _ _) refl r)))
      back : (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ Lₓ x)) →
             ⟨ g , q ⟩ ⊩ Lₓ x
      back (c , r , q<r , pr) = from (⊩-Lₓ g q) (<-local F c
        (F.<-resp-≈ sym-assoc sym-assoc
          (F.<-trans (Ordered.hom-< isRationals F E q<r) (to (⊩-Lₓ (g ∘ cover c) r) pr))))

    rU : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
         ⟨ g , q ⟩ ⊩ Uₓ x ⇔ (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ Uₓ x))
    rU {Δ} g q = mk⇔ (λ p → go (density⁺ isRationals F arch {x = x ∘ g} {y = ⌜ q ⌝F} (to (⊩-Uₓ g q) p))) back
      where
      go : Dense⁺ isRationals F (x ∘ g) ⌜ q ⌝F →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ Uₓ x)
      go (c , q′ , m , l , r) =
        c , r₀ , Qo.<-resp-≈ refl sub-add (ℚ-up r₀ m)
          , from (⊩-Uₓ (g ∘ cover c) _)
              (F.<-resp-≈ assoc (⟺ ⌜r₀⌝)
                (F.<-trans l (F.<-resp-≈ (add-sub F _ _) refl
                  (F.+-mono-< (F.- ⌜ inv m ⌝F) (F.<-resp-≈ (arr-+ E _ _) assoc r)))))
        where
        Δ′ = Γ′ c
        r₀ = q ∘ cover c ℚ.- inv m
        sub-add : r₀ ℚ.+ inv m ≈ q ∘ cover c
        sub-add = HQ.+-assoc Δ′ _ _ _ ○ HQ.+-congˡ Δ′ (HQ.-‿inverseˡ Δ′ _) ○ HQ.+-identityʳ Δ′ _
        ⌜r₀⌝ : ⌜ r₀ ⌝F ≈ ⌜ q ∘ cover c ⌝F F.- ⌜ inv m ⌝F
        ⌜r₀⌝ = arr-+ E _ _ ○ HF.+-congˡ Δ′ (arr-neg E _)
      back : (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ Uₓ x)) →
             ⟨ g , q ⟩ ⊩ Uₓ x
      back (c , r , r<q , pr) = from (⊩-Uₓ g q) (<-local F c
        (F.<-resp-≈ sym-assoc sym-assoc
          (F.<-trans (to (⊩-Uₓ (g ∘ cover c) r) pr) (Ordered.hom-< isRationals F E r<q))))

    loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q Qo.< r →
          Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ Lₓ x × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ Uₓ x)
    loc {Δ} g {q} {r} q<r = go (F.<-cotrans {x = ⌜ q ⌝F} {y = ⌜ r ⌝F} (Ordered.hom-< isRationals F E q<r) (x ∘ g))
      where
      go : Σ[ b ∈ BinaryCover Δ ] (⌜ q ⌝F ∘ e₁ b F.< (x ∘ g) ∘ e₁ b × (x ∘ g) ∘ e₂ b F.< ⌜ r ⌝F ∘ e₂ b) →
           Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ Lₓ x × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ Uₓ x)
      go (b , l , u) = b , from (⊩-Lₓ {x = x} (g ∘ e₁ b) (q ∘ e₁ b)) (F.<-resp-≈ assoc assoc l)
                         , from (⊩-Uₓ {x = x} (g ∘ e₂ b) (r ∘ e₂ b)) (F.<-resp-≈ assoc assoc u)

  -- Locally, the value of the cut is an image.
  image-on-cover : ∀ {Γ} (x : Γ ⇒ F.Carrier) → Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ] IsImage (x ∘ cover c) v
  image-on-cover {Γ} x = go (IsDedekindComplete.value R.isDedekindComplete (Lₓ x) (Uₓ x) (cutₓ x))
    where
    ⊩-⁂ : ∀ {Γ′ Δ} {φ : Sub (Γ ×ᶜ Qᶜ)} (k : Γ′ ⇒ Γ) (g : Δ ⇒ Γ′) (q : Δ ⇒ Qᶜ) →
          ⟨ g , q ⟩ ⊩ (k ⁂ id) ^* φ ⇔ ⟨ k ∘ g , q ⟩ ⊩ φ
    ⊩-⁂ {φ = φ} k g q = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {φ}) p))
                             (λ p → from (⊩-^* _ {φ}) (⊩-resp-≈ (⟺ eq) p))
      where
      eq : (k ⁂ id) ∘ ⟨ g , q ⟩ ≈ ⟨ k ∘ g , q ⟩
      eq = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

    go : Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ]
           IsCutValue isRationals RF ((cover c ⁂ id) ^* Lₓ x) ((cover c ⁂ id) ^* Uₓ x) v →
         Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ] IsImage (x ∘ cover c) v
    go (c , v , cv) = c , v , record
      { below = λ g q → mk⇔
          (λ p → to (IsCutValue.lower cv g q)
                    (from (⊩-⁂ (cover c) g q) (from (⊩-Lₓ (cover c ∘ g) q) (F.<-resp-≈ refl assoc p))))
          (λ p → F.<-resp-≈ refl sym-assoc
                    (to (⊩-Lₓ (cover c ∘ g) q) (to (⊩-⁂ (cover c) g q) (from (IsCutValue.lower cv g q) p))))
      ; above = λ g q → mk⇔
          (λ p → to (IsCutValue.upper cv g q)
                    (from (⊩-⁂ (cover c) g q) (from (⊩-Uₓ (cover c ∘ g) q) (F.<-resp-≈ assoc refl p))))
          (λ p → F.<-resp-≈ sym-assoc refl
                    (to (⊩-Uₓ (cover c ∘ g) q) (to (⊩-⁂ (cover c) g q) (from (IsCutValue.upper cv g q) p))))
      }


  toDedekind : OrderedField⇒ F RF
  toDedekind = fromImages image-on-cover
