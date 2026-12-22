{-# OPTIONS --without-K --safe #-}

-- Experiment: DensityDo's `scaled` written in the proof language.  The
-- arithmetic is in three lemmas, each proved once for any environment;
-- `scaled` itself only chains them.

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module ProofScaled
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.List.Base using ([]; _∷_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Theory.Semantics.Core regular extensive using (⊨⇒entails)
open import Categories.Internal.Do.Regular regular extensive using (_⊪_; proved; proof)
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Internal.NaturalNumbers.Recursion cartesian pnno
  using (N; s) renaming (suc to sucᴺ)
open import Categories.Object.Reals.Specification regular extensive pnno
open import ProofLang regular extensive
import DensityDo regular extensive pnno as D

open Category 𝒞
open HomReasoning

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (F : OrderedField)
         (arch : IsArchimedean F) where
  private
    module F = OrderedField F
    module H (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    module Q = CommutativeRing ℚ
    C = F.Carrier
    Qᶜ = Q.Carrier
    ι = fromℕᴿ F.commutativeRing
    rQ = proj₁ (IsRationals.invertible isRationals)

  ----------------------------------------------------------------------
  -- Terms

    ‵ι = ‵⌜_⌝ℕ F

    -- x (m + 1)
    _‵×suc_ : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ N → Tmᶠ Ξ C
    x ‵×suc m = x F.‵· ‵ι (s ⊚ m)

    -- n₁ − n₂
    diff : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ C
    diff n₁ n₂ = ‵ι n₁ F.‵- ‵ι n₂

    ‵inv : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ Qᶜ
    ‵inv m = rQ ⊚ m

    -- (n₁ − n₂) / (m + 1)
    ‵frac : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ Qᶜ
    ‵frac n₁ n₂ m = ((fromℕᴿ ℚ ⊚ n₁) Q.‵- (fromℕᴿ ℚ ⊚ n₂)) Q.‵· ‵inv m

    -- x < q and q + 2/(m+1) < y
    splits : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ N → Fm Ξ
    splits x y q m =
         F._‵<_ x (‵⌜_⌝ isRationals F q)
      ∧ᶠ F._‵<_ (‵⌜_⌝ isRationals F (q Q.‵+ ‵inv m Q.‵+ ‵inv m)) y

    room : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    room a b = F._‵<_ (a F.‵+ F.‵1 F.‵+ F.‵1) b

    room4 : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    room4 a b = F._‵<_ (a F.‵+ F.‵1 F.‵+ F.‵1 F.‵+ F.‵1 F.‵+ F.‵1) b

  ----------------------------------------------------------------------
  -- Lemmas

  private
    lem : ∀ {Θ} (a c : Fm Θ) → (∀ {Δ} (ρ : Env Δ Θ) → ρ ⊨ a → ρ ⊨ c) → Lemma
    lem {Θ} a c h = lemma Θ a c (⊨⇒entails a c h)

  -- a + 4 < b ⊢ a + 2 < b − 2
  shrink : Lemma
  shrink = lem {∙ ▹ C ▹ C} (room4 (var 0) (var 1)) (room (var 0) (var 1 F.‵- F.‵1 F.‵- F.‵1))
    λ { {Δ} ((_ , a) , b) h →
        F.<-resp-≈ (H.+-congʳ Δ (OFP.add-sub F _ _) ○ OFP.add-sub F _ _) Equiv.refl
          (F.+-mono-< (F.- F.1#) (F.+-mono-< (F.- F.1#) h)) }

  -- a + 2 < b ⊢ ∃ n₁ n₂. a < n₁ − n₂ < b
  between : Lemma
  between = lem {∙ ▹ C ▹ C} (room (var 0) (var 1)) (D.betweenᶠ F)
    λ { ((_ , a) , b) h → proof (D.between-ℕ F arch a b (proved h)) }

  -- x (m+1) < n₁ − n₂ < y (m+1) − 2 ⊢ (n₁ − n₂)/(m+1) splits x and y
  divide : Lemma
  divide = lem {∙ ▹ C ▹ C ▹ N ▹ N ▹ N}
    (  F._‵<_ (var 0 ‵×suc var 2) (diff (var 3) (var 4))
    ∧ᶠ F._‵<_ (diff (var 3) (var 4)) ((var 1 ‵×suc var 2) F.‵- F.‵1 F.‵- F.‵1))
    (splits (var 0) (var 1) (‵frac (var 3) (var 4) (var 2)) (var 2))
    λ { {Δ} (((((_ , x) , y) , m) , n₁) , n₂) (l , r) →
        D.divide isRationals F n₁ n₂ m l
          (F.<-resp-≈ Equiv.refl (H.+-congʳ Δ (OFP.sub-add F _ _) ○ OFP.sub-add F _ _)
            (F.+-mono-< F.1# (F.+-mono-< F.1# r))) }

  ----------------------------------------------------------------------
  -- scaled

  Γ₀ : Ctx
  Γ₀ = ∙ ▹ C ▹ C ▹ N

  dense : Fm Γ₀
  dense = ∃ᶠ[ q ∶ Qᶜ ] ∃ᶠ[ m ∶ N ] splits (var 0) (var 1) q m

  -- x (m+1) + 4 < y (m+1) ⊢ ∃ q m′. x < q ∧ q + 2/(m′+1) < y
  scaled : Proof Γ₀ (room4 (var 0 ‵×suc var 2) (var 1 ‵×suc var 2) ∷ []) dense
  scaled =
    let x = var 0 ; y = var 1 ; m = var 2
        a = x ‵×suc m
        b = y ‵×suc m
    in
    use shrink ((_ , a) , b) (hyp 0) (
    use between ((_ , a) , b F.‵- F.‵1 F.‵- F.‵1) (hyp 1) (
    obtain (hyp 2) let n₁ = var 3 in
    obtain (hyp 3) let n₂ = var 4 in
    use divide (((((_ , x) , y) , m) , n₁) , n₂) (hyp 4) (
    done (give (‵frac n₁ n₂ m) (give m (hyp 5))))))

  -- It gives exactly the statement DensityDo proves.
  scaled-sound : ∀ {Δ} (x y : Δ ⇒ C) (m : Δ ⇒ N) →
                 x F.· (ι ∘ sucᴺ m) F.+ F.1# F.+ F.1# F.+ F.1# F.+ F.1# F.< y F.· (ι ∘ sucᴺ m) →
                 D.Dense⁺⁺ isRationals F x y
  scaled-sound x y m g = proved (soundness scaled (((_ , x) , y) , m) (g , tt))
