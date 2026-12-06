{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Countable choice upgrades rational Cauchy completeness to Cauchy
-- completeness (M8).
--
-- Let F be Archimedean, rationally approximable (every element is a
-- limit of a regular sequence of rationals, locally) and rationally
-- Cauchy complete (regular sequences of rationals have limits). Given a
-- regular sequence x of elements of F, each xₙ is a limit of rationals
-- locally over Γ × N; countable choice picks these approximations
-- uniformly in n, locally over Γ. Taking zₙ within 1/(2n+2) of x₂ₙ₊₁
-- gives a regular sequence of rationals,
--
--   |zₘ − zₙ| ≤ 2/(2m+2) + 2/(2n+2) = 1/(m+1) + 1/(n+1),
--
-- whose limit l is the limit of x: |xₙ − l| ≤ 1/(n+1) + 1/(j+1) for
-- every j (route through z at a late index), so |xₙ − l| ≤ 1/(n+1)
-- (within-slack, Archimedean).
--
-- Countable choice also gives rational approximability itself, for any
-- Archimedean F (choice⇒approximable): at stage Γ × N, density gives a
-- rational within 1/(n+1) of x locally, and choice makes the
-- approximations a sequence, locally over Γ. So under countable choice
-- every Dedekind reals object is a Cauchy reals object.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.CountableChoice
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (F : OF.OrderedField regular extensive)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Sequence regular extensive pnno using (CountableChoice)
open OF regular extensive using (cartesian; module CommutativeRing; module CommutativeRing⇒)
open import Categories.Object.Reals.Specification regular extensive pnno
  using (Within; IsArchimedean; IsRegular; IsLimit; IsCauchyComplete; IsRationallyApproximable;
         IsRationallyCauchyComplete; embed)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
  using (1/[1+_]; r-pos; within-trans; within-sym; within-resp; within-stable)
open import Categories.Object.Reals.Properties.Density regular extensive pnno using (density)
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (r-odd; within-slack)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⁂∘⟨⟩; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open CommutativeRing⇒ using (arr)
open OF.OrderedField F

private
  Qᶜ = CommutativeRing.Carrier ℚ
  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F
  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  ⌜_⌝ : ∀ {Γ} → Γ ⇒ Qᶜ → Γ ⇒ Carrier
  ⌜ q ⌝ = arr (embed isRationals F) ∘ q

  -- the odd index 2n + 1
  O : ∀ {Γ} → Γ ⇒ N → Γ ⇒ N
  O n = ℕ.suc (n ℕ.+ n)

  -- ((a + b) + b) + c, with 2·b = c, 2·c = r: a + r
  slack-eq : ∀ {Γ} (a : Γ ⇒ Carrier) (j : Γ ⇒ N) →
             ((a + 1/[1+ O (O j) ]) + 1/[1+ O (O j) ]) + 1/[1+ O j ] ≈ a + 1/[1+ j ]
  slack-eq {Γ} a j =
      solve 3 (λ a b c → ((a :+ b) :+ b) :+ c := a :+ ((b :+ b) :+ c)) refl a _ _
    ○ H.+-congˡ Γ (H.+-congʳ Γ (r-odd (O j)) ○ r-odd j)
    where open RS Γ

  -- (a + (a + b)) + b, with 2·a = r m, 2·b = r n
  reg-eq : ∀ {Γ} (m n : Γ ⇒ N) →
           (1/[1+ O m ] + (1/[1+ O m ] + 1/[1+ O n ])) + 1/[1+ O n ] ≈ 1/[1+ m ] + 1/[1+ n ]
  reg-eq {Γ} m n =
      solve 2 (λ a b → (a :+ (a :+ b)) :+ b := (a :+ a) :+ (b :+ b)) refl _ _
    ○ H.+-cong Γ (r-odd m) (r-odd n)
    where open RS Γ

module _ (cc : CountableChoice) (arch : IsArchimedean F)
         (approx : IsRationallyApproximable isRationals F)
         (rc : IsRationallyCauchyComplete isRationals F) where

  private
    module Lim {Γ} (x : Γ ×ᶜ N ⇒ Carrier) (rx : IsRegular F x) where

      -- each xₙ is a limit of rationals, locally over Γ × N
      A = IsRationallyApproximable.approximate approx x
      c = Locally.cov A
      y = proj₁ (Locally.val A)
      Ly = proj₂ (proj₂ (Locally.val A))

      -- a choice of approximations, uniform in n
      module Step {Δ} (k : Δ ⇒ Γ) (σ : Δ ×ᶜ N ⇒ Γ′ c) (cσ : cover c ∘ σ ≈ k ⁂ id) where

        oᵢ : Δ ×ᶜ N ⇒ N
        oᵢ = O π₂

        z : Δ ×ᶜ N ⇒ Qᶜ
        z = y ∘ ⟨ σ ∘ ⟨ π₁ , oᵢ ⟩ , oᵢ ⟩

        o-at : ∀ {E} (h : E ⇒ Δ) (n : E ⇒ N) → oᵢ ∘ ⟨ h , n ⟩ ≈ O n
        o-at h n = pullʳ (ℕ.∘-+ π₂ π₂ _ ○ ℕ.+-cong project₂ project₂)

        z-at : ∀ {E} (h : E ⇒ Δ) (n : E ⇒ N) → z ∘ ⟨ h , n ⟩ ≈ y ∘ ⟨ σ ∘ ⟨ h , O n ⟩ , O n ⟩
        z-at h n = assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (o-at h n))))
                                                    (o-at h n)))

        -- zₙ is within 1/(2n+2) of x₂ₙ₊₁
        approx-at : ∀ {E} (h : E ⇒ Δ) (n : E ⇒ N) →
                    W 1/[1+ O n ] (⌜ z ⌝ ∘ ⟨ h , n ⟩) (x ∘ ⟨ k ∘ h , O n ⟩)
        approx-at h n =
          within-resp refl (assoc ○ (refl⟩∘⟨ ⟺ (z-at h n)) ○ sym-assoc)
            (assoc ○ (refl⟩∘⟨ (sym-assoc ○ (cσ ⟩∘⟨refl) ○ ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)))
            (IsLimit.converges Ly (σ ∘ ⟨ h , O n ⟩) (O n))

        rz : IsRegular F ⌜ z ⌝
        rz = record { modulus = λ {E} h m n →
          within-resp (reg-eq m n) refl refl
            (within-trans (within-trans (approx-at h m) (IsRegular.modulus rx (k ∘ h) (O m) (O n)))
                          (within-sym (approx-at h n))) }

        -- the limit of z is a limit of x
        is-limit : ∀ {D} (k′ : D ⇒ Δ) (l : D ⇒ Carrier) → IsLimit F (⌜ z ⌝ ∘ (k′ ⁂ id)) l →
                   IsLimit F (x ∘ ((k ∘ k′) ⁂ id)) l
        is-limit k′ l Lz = record { converges = λ g n →
          within-resp refl (⟺ (pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ assoc identityˡ))) refl
            (within-slack arch λ {E} h j →
               within-resp (slack-eq _ j ○ H.+-congʳ E (⟺ assoc))
                           (⟺ (pullʳ ⟨⟩∘)) (⟺ assoc)
                 (within-trans
                   (within-trans
                     (within-resp refl refl (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)
                       (IsRegular.modulus rx ((k ∘ k′ ∘ g) ∘ h) (n ∘ h) (O (O j))))
                     (within-sym (approx-at ((k′ ∘ g) ∘ h) (O j))))
                   (within-resp refl (pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc identityˡ)) refl
                     (IsLimit.converges Lz (g ∘ h) (O j))))) }

        result : Locally (λ k′ → Σ[ l ∈ _ ⇒ Carrier ] IsLimit F (x ∘ ((k ∘ k′) ⁂ id)) l)
        result = mapᴸ (λ k′ (l , Lz) → l , is-limit k′ l Lz)
                      (IsRationallyCauchyComplete.limitℚ rc z rz)

      limit : Locally (λ k → Σ[ l ∈ _ ⇒ Carrier ] IsLimit F (x ∘ (k ⁂ id)) l)
      limit = cc c >>=ᴸ λ k (σ , cσ) → Step.result k σ cσ

  -- Under countable choice, an Archimedean, rationally approximable,
  -- rationally Cauchy-complete field is Cauchy complete.
  choice⇒cauchy : IsCauchyComplete F
  choice⇒cauchy = record { limit = λ x rx → Lim.limit x rx }

------------------------------------------------------------------------
-- Countable choice ⇒ rational approximability

module _ (cc : CountableChoice) (arch : IsArchimedean F) where

  private
    -- a < b < a + ε, so b is within ε of a
    close : ∀ {Γ} {a b ε : Γ ⇒ Carrier} → a < b → b < a + ε → 0# < ε → W ε b a
    close {Γ} {a} {b} {ε} l u ε>0 = record
      { upper = <⇒≤ (<-resp-≈ refl (solve 2 (λ a e → (a :+ e) :- a := e) refl a ε) (+-mono-< (- a) u))
      ; lower = <⇒≤ (<-trans (<-resp-≈ refl (H.-‿inverseʳ Γ b) (+-mono-< (- b) l)) ε>0)
      }
      where open RS Γ

    -- Opaque: unfolding the witness into density's proof exhausts the heap.
    opaque
      -- at stage Γ × N, locally a rational within 1/(n+1) of x
      near : ∀ {Γ} (x : Γ ⇒ Carrier) →
             Locally (λ {Δ} (k : Δ ⇒ Γ ×ᶜ N) → Σ[ q ∈ Δ ⇒ Qᶜ ] W 1/[1+ π₂ ∘ k ] ⌜ q ⌝ (x ∘ π₁ ∘ k))
      near {Γ} x = mapᴸ (λ k (q , l , u) →
                          q , close (<-resp-≈ assoc refl l)
                                    (<-resp-≈ refl (∘-+ _ _ k ○ H.+-cong _ assoc assoc) u)
                                    (r-pos (π₂ ∘ k)))
                        (density isRationals F arch lt)
        where
        lt : x ∘ π₁ < x ∘ π₁ + 1/[1+ π₂ ]
        lt = <-resp-≈ (H.+-identityʳ _ _) refl (OFP.+-monoˡ-< F (x ∘ π₁) (r-pos π₂))

    module Approx {Γ} (x : Γ ⇒ Carrier) where
      A = near x
      c = Locally.cov A
      y = proj₁ (Locally.val A)
      Wy = proj₂ (Locally.val A)

      module Step {Δ} (k : Δ ⇒ Γ) (σ : Δ ×ᶜ N ⇒ Γ′ c) (cσ : cover c ∘ σ ≈ k ⁂ id) where

        z : Δ ×ᶜ N ⇒ Qᶜ
        z = y ∘ σ

        approx-at : ∀ {E} (h : E ⇒ Δ) (n : E ⇒ N) → W 1/[1+ n ] (⌜ z ⌝ ∘ ⟨ h , n ⟩) (x ∘ k ∘ h)
        approx-at h n =
          within-resp (assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ cσ′) ○ project₂)))
                      (assoc ○ (refl⟩∘⟨ sym-assoc) ○ sym-assoc)
                      (assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ cσ′) ○ project₁)))
            (within-stable (σ ∘ ⟨ h , n ⟩) Wy)
          where
          cσ′ : cover c ∘ σ ∘ ⟨ h , n ⟩ ≈ ⟨ k ∘ h , n ⟩
          cσ′ = sym-assoc ○ (cσ ⟩∘⟨refl) ○ ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

        result : Σ[ q ∈ Δ ×ᶜ N ⇒ Qᶜ ] (IsRegular F ⌜ q ⌝ × IsLimit F ⌜ q ⌝ (x ∘ k))
        result = z
               , record { modulus = λ h m n → within-trans (approx-at h m) (within-sym (approx-at h n)) }
               , record { converges = λ h n → within-resp refl refl (⟺ assoc) (approx-at h n) }

  choice⇒approximable : IsRationallyApproximable isRationals F
  choice⇒approximable = record { approximate = λ x →
    mapᴸ (λ k (σ , cσ) → Approx.Step.result x k σ cσ) (cc (Approx.c x)) }
