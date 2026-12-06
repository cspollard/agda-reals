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

module Categories.Object.Reals.Properties.Locate
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Data.Unit.Polymorphic.Base using (tt)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; ‵⟨_,_⟩; _⊚_)
import Categories.Internal.Formula as Formula
open Formula regular extensive
  using (∙; _▹_; Fm; Var; var; ∃ⁿ; _∧ᶠ_; _∨ᶠ_; _∈ᶠ_; ⟦_⟧ᶠ; sound; Env; _⊨_; _⟨_⟩ᵗ; ⟪_⟫; ρ⟪_⟫; ⟪⟫-holds; ⟪⟫-intro; ⟪⟫-β)
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; ∘-suc) renaming (zero to zeroᴺ; suc to sucᴺ)
open NO cartesian pnno using (fromℕᴿ; fromℕᴿ-zero; fromℕᴿ-suc)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
import Categories.Object.Reals.Properties.Cuts regular extensive pnno isRationals as Cuts

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)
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
  private
    γ : Var 0
    γ = var 0
    d : Var 1
    d = var 1

  Gapᶠ : Fm (∙ ▹ Γ ▹ Qᶜ)
  Gapᶠ = ∃ᶠ[ a ∶ Qᶜ ] ‵⟨ γ , a ⟩ ∈ᶠ L ∧ᶠ ‵⟨ γ , a ℚ.‵+ d ⟩ ∈ᶠ U

  opaque
    Gapₛ : Sub (Γ ×ᶜ Qᶜ)
    Gapₛ = ⟦ Gapᶠ ⟧ᶠ

    Gap-intro : ∀ {Δ} (g : Δ ⇒ Γ) (δ a : Δ ⇒ Qᶜ) →
                ⟨ g , a ⟩ ⊩ L → ⟨ g , a ℚ.+ δ ⟩ ⊩ U → ⟨ g , δ ⟩ ⊩ Gapₛ
    Gap-intro {Δ} g δ a l u = from (sound Gapᶠ ((tt , g) , δ)) (pureᴸ (a
      , ⊩-resp-≈ {φ = L} (⟨⟩-cong₂ (⟺ identityʳ) refl) l
      , ⊩-resp-≈ {φ = U} (⟨⟩-cong₂ (⟺ identityʳ) (QH.+-congˡ Δ (⟺ identityʳ))) u))

    Gap-elim : ∀ {Δ} (g : Δ ⇒ Γ) (δ : Δ ⇒ Qᶜ) → ⟨ g , δ ⟩ ⊩ Gapₛ →
               Locally (λ k → Σ[ a ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , a ⟩ ⊩ L × ⟨ g ∘ k , a ℚ.+ δ ∘ k ⟩ ⊩ U))
    Gap-elim g δ h = to (sound Gapᶠ ((tt , g) , δ)) h

------------------------------------------------------------------------
-- The walk.

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    module IC = S.IsCut ic

    -- The parameters (γ, δ, σ, a₀) with a₀ ∈ L and σ < δ, as a named
    -- context: A = ⟪ Hypᶠ ⟫, and γ, δᴬ, σ, a₀ are its variables.
    γᵛ : Var 0
    γᵛ = var 0
    δᵛ : Var 1
    δᵛ = var 1
    σᵛ : Var 2
    σᵛ = var 2
    aᵛ : Var 3
    aᵛ = var 3

    Hypᶠ : Fm (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    Hypᶠ = ‵⟨ γᵛ , aᵛ ⟩ ∈ᶠ L ∧ᶠ σᵛ ℚo.‵< δᵛ

    A : Obj
    A = ⟪ Hypᶠ ⟫
    γ : A ⇒ Γ
    γ = γᵛ ⟨ ρ⟪ Hypᶠ ⟫ ⟩ᵗ
    δᴬ σ a₀ : A ⇒ Qᶜ
    δᴬ = δᵛ ⟨ ρ⟪ Hypᶠ ⟫ ⟩ᵗ
    σ  = σᵛ ⟨ ρ⟪ Hypᶠ ⟫ ⟩ᵗ
    a₀ = aᵛ ⟨ ρ⟪ Hypᶠ ⟫ ⟩ᵗ

    -- a₀ + n σ
    pt : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → D ⇒ Qᶜ
    pt k n = a₀ ∘ k ℚ.+ (fromℕ ∘ n) ℚ.· (σ ∘ k)

    -- "done ∨ a₀ + n σ ∈ L", in the context (k : A) (n : N).
    kᵛ : Var 0
    kᵛ = var 0
    nᵛ : Var 1
    nᵛ = var 1

    PGᶠ PMᶠ Pᶠ : Fm (∙ ▹ A ▹ N)
    PGᶠ = ‵⟨ γ ⊚ kᵛ , δᴬ ⊚ kᵛ ⟩ ∈ᶠ Gapₛ L U
    PMᶠ = ‵⟨ γ ⊚ kᵛ , (a₀ ⊚ kᵛ) ℚ.‵+ (fromℕ ⊚ nᵛ) ℚ.‵· (σ ⊚ kᵛ) ⟩ ∈ᶠ L
    Pᶠ  = PGᶠ ∨ᶠ PMᶠ

    Pₛ : Sub (A ×ᶜ N)
    Pₛ = ⟦ Pᶠ ⟧ᶠ

    -- the hypotheses at a stage
    hyp : ∀ {D} (k : D ⇒ A) → ⟨ γ ∘ k , a₀ ∘ k ⟩ ⊩ L × σ ∘ k ℚo.< δᴬ ∘ k
    hyp k = ⟪⟫-holds Hypᶠ k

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
    P-gap k n p = ⊩-∨₁ {a = ⟨ k , n ⟩} {φ = ⟦ PGᶠ ⟧ᶠ} {ψ = ⟦ PMᶠ ⟧ᶠ} (from (sound PGᶠ ((tt , k) , n)) p)

    P-mem : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ γ ∘ k , pt k n ⟩ ⊩ L → ⟨ k , n ⟩ ⊩ Pₛ
    P-mem k n p = ⊩-∨₂ {a = ⟨ k , n ⟩} {φ = ⟦ PGᶠ ⟧ᶠ} {ψ = ⟦ PMᶠ ⟧ᶠ} (from (sound PMᶠ ((tt , k) , n)) p)

    P-elim : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ k , n ⟩ ⊩ Pₛ →
             Σ[ b ∈ BinaryCover D ]
               (⟨ γ ∘ (k ∘ e₁ b) , δᴬ ∘ (k ∘ e₁ b) ⟩ ⊩ Gapₛ L U ×
                ⟨ γ ∘ (k ∘ e₂ b) , pt (k ∘ e₂ b) (n ∘ e₂ b) ⟩ ⊩ L)
    P-elim k n p = to (sound Pᶠ ((tt , k) , n)) p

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
      go (b , l , u) = glue⟨⟩ {φ = Pₛ} {x = k} {y = sucᴺ n} b
        (P-mem (k ∘ e₁ b) (sucᴺ n ∘ e₁ b) (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ assoc (eqL b)) l))
        (P-gap (k ∘ e₂ b) (sucᴺ n ∘ e₂ b)
          (Gap-intro L U (γ ∘ (k ∘ e₂ b)) (δᴬ ∘ (k ∘ e₂ b)) (pt k n ∘ e₂ b)
            (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ assoc refl) (⊩-later {φ = L} (e₂ b) m))
            (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ assoc (eqU b)) u)))

    stepP : ∀ {D} (k : D ⇒ A) (n : D ⇒ N) → ⟨ k , n ⟩ ⊩ Pₛ → ⟨ k , sucᴺ n ⟩ ⊩ Pₛ
    stepP {D} k n p = go (P-elim k n p)
      where
      go : Σ[ b ∈ BinaryCover D ]
             (⟨ γ ∘ (k ∘ e₁ b) , δᴬ ∘ (k ∘ e₁ b) ⟩ ⊩ Gapₛ L U ×
              ⟨ γ ∘ (k ∘ e₂ b) , pt (k ∘ e₂ b) (n ∘ e₂ b) ⟩ ⊩ L) →
           ⟨ k , sucᴺ n ⟩ ⊩ Pₛ
      go (b , g , m) = glue⟨⟩ {φ = Pₛ} {x = k} {y = sucᴺ n} b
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
        ρ₀ : Env D (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
        ρ₀ = (((tt , g) , δ′) , σ′) , a
        h₀ : ρ₀ ⊨ Hypᶠ
        h₀ = l , σ<δ
        k : D ⇒ A
        k = ⟪⟫-intro Hypᶠ ρ₀ h₀
        eγ : γ ∘ k ≈ g
        eγ = ⟪⟫-β Hypᶠ ρ₀ h₀ γᵛ
        eσ : σ ∘ k ≈ σ′
        eσ = ⟪⟫-β Hypᶠ ρ₀ h₀ σᵛ
        ea : a₀ ∘ k ≈ a
        ea = ⟪⟫-β Hypᶠ ρ₀ h₀ aᵛ
        eδ : δᴬ ∘ k ≈ δ′
        eδ = ⟪⟫-β Hypᶠ ρ₀ h₀ δᵛ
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
          go₄ (bc , gap , m) = glue⟨⟩ {φ = Gapₛ L U} {x = g} {y = δ′} bc
            (⊩-resp-≈ {φ = Gapₛ L U} (⟨⟩-cong₂ (sym-assoc ○ (eγ ⟩∘⟨refl)) (sym-assoc ○ (eδ ⟩∘⟨refl))) gap)
            (⊩-initial {φ = Gapₛ L U} (ℚo.<-asym
              (Cuts.L<U ic (γ ∘ (k ∘ e₂ bc)) m
                (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ pushγ refl) (⊩-later {φ = U} (e₂ bc) u)))
              (ℚo.<-resp-≈ refl (pt-∘ k n (e₂ bc)) (ℚo.<-stable (e₂ bc) b<pt))))
            where
            pushγ : g ∘ e₂ bc ≈ γ ∘ (k ∘ e₂ bc)
            pushγ = ⟺ (sym-assoc ○ (eγ ⟩∘⟨refl))

  ----------------------------------------------------------------------
  -- Without given inhabitants: L and U are inhabited locally.

  locate : ∀ {D} (g : D ⇒ Γ) {δ′ : D ⇒ Qᶜ} → ℚ.0# ℚo.< δ′ → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
  locate {D} g {δ′} 0<δ = goL (Cuts.inhabited-at IC.inhabitedL g)
    where
    pos : ∀ {E} (h : E ⇒ D) → ℚ.0# ℚo.< δ′ ∘ h
    pos h = ℚo.<-resp-≈ (ℚ.∘-0 h) refl (ℚo.<-stable h 0<δ)
    goL : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ g ∘ k , q ⟩ ⊩ L) → ⟨ g , δ′ ⟩ ⊩ Gapₛ L U
    goL (d₁ ▸ (a , l)) = ⊩-local {a = ⟨ g , δ′ ⟩} {φ = Gapₛ L U} d₁
      (⊩-resp-≈ {φ = Gapₛ L U} (⟺ ⟨⟩∘) (goU (Cuts.inhabited-at IC.inhabitedU (g ∘ cover d₁))))
      where
      goU : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ (g ∘ cover d₁) ∘ k , q ⟩ ⊩ U) →
            ⟨ g ∘ cover d₁ , δ′ ∘ cover d₁ ⟩ ⊩ Gapₛ L U
      goU (d₂ ▸ (b , u)) = ⊩-local {a = ⟨ g ∘ cover d₁ , δ′ ∘ cover d₁ ⟩} {φ = Gapₛ L U} d₂
        (⊩-resp-≈ {φ = Gapₛ L U} (⟨⟩-cong₂ refl sym-assoc ○ ⟺ ⟨⟩∘)
          (narrow ((g ∘ cover d₁) ∘ cover d₂) (pos (cover d₁ ∘ cover d₂))
            (⊩-later {φ = L} (cover d₂) l) u))
