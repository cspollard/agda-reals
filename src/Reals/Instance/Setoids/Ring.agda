{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A commutative ring on a setoid (stdlib) is a commutative ring object
-- in Setoids: the operations are setoid maps, and the laws hold
-- pointwise. Elements Γ ⇒ R are families of ring elements.
------------------------------------------------------------------------

open import Level using (Level)

module Reals.Instance.Setoids.Ring (ℓ : Level) where

open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)

𝒮 : Category _ _ _
𝒮 = Setoids ℓ ℓ

cartesian : Cartesian 𝒮
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete (Setoids-Regular ℓ))

open import Categories.Object.CommutativeRing cartesian public
open import Categories.Category.BinaryProducts 𝒮 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒮 using (module Terminal)

open Category 𝒮 using (_⇒_)
open BinaryProducts (Cartesian.products cartesian) using () renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤)

module _ (𝓡 : CommutativeRingᴬ ℓ ℓ) where
  private
    module 𝓡 = CommutativeRingᴬ 𝓡
    R = 𝓡.setoid
    open 𝓡 using (Carrier; _≈_)

  -- The pointwise operations are opaque copies of 𝓡's. Then (x + y) ⟨$⟩ γ
  -- reduces to plus (x ⟨$⟩ γ) (y ⟨$⟩ γ) and stops: for a concrete 𝓡
  -- (Bishop's reals) conversion would otherwise unfold + down to ℚ
  -- normalisation (a minute and the heap for one pointwise step). Use
  -- plus-≈ and friends to get back to 𝓡's operations.
  opaque
    plus times : Carrier → Carrier → Carrier
    plus = 𝓡._+_
    times = 𝓡._*_

    negate : Carrier → Carrier
    negate = 𝓡.-_

    plus-≈ : ∀ a b → plus a b ≈ a 𝓡.+ b
    plus-≈ _ _ = 𝓡.refl

    times-≈ : ∀ a b → times a b ≈ a 𝓡.* b
    times-≈ _ _ = 𝓡.refl

    negate-≈ : ∀ a → negate a ≈ 𝓡.- a
    negate-≈ _ = 𝓡.refl

    plus-cong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → plus a b ≈ plus a′ b′
    plus-cong = 𝓡.+-cong

    times-cong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → times a b ≈ times a′ b′
    times-cong = 𝓡.*-cong

    negate-cong : ∀ {a a′} → a ≈ a′ → negate a ≈ negate a′
    negate-cong = 𝓡.-‿cong

  addₛ mulₛ : R ×ᶜ R ⇒ R
  addₛ = record { to = λ p → plus (proj₁ p) (proj₂ p) ; cong = λ (p , q) → plus-cong p q }
  mulₛ = record { to = λ p → times (proj₁ p) (proj₂ p) ; cong = λ (p , q) → times-cong p q }

  zeroₛ oneₛ : ⊤ ⇒ R
  zeroₛ = record { to = λ _ → 𝓡.0# ; cong = λ _ → 𝓡.refl }
  oneₛ  = record { to = λ _ → 𝓡.1# ; cong = λ _ → 𝓡.refl }

  negₛ : R ⇒ R
  negₛ = record { to = negate ; cong = negate-cong }

  opaque
    unfolding plus times negate

    laws : ElementLaws addₛ mulₛ zeroₛ oneₛ negₛ
    laws = record
      { +-assoc     = λ x y z {γ} → 𝓡.+-assoc (x ⟨$⟩ γ) (y ⟨$⟩ γ) (z ⟨$⟩ γ)
      ; +-identityˡ = λ x {γ} → 𝓡.+-identityˡ (x ⟨$⟩ γ)
      ; +-identityʳ = λ x {γ} → 𝓡.+-identityʳ (x ⟨$⟩ γ)
      ; -‿inverseˡ  = λ x {γ} → 𝓡.-‿inverseˡ (x ⟨$⟩ γ)
      ; -‿inverseʳ  = λ x {γ} → 𝓡.-‿inverseʳ (x ⟨$⟩ γ)
      ; ·-assoc     = λ x y z {γ} → 𝓡.*-assoc (x ⟨$⟩ γ) (y ⟨$⟩ γ) (z ⟨$⟩ γ)
      ; ·-identityˡ = λ x {γ} → 𝓡.*-identityˡ (x ⟨$⟩ γ)
      ; ·-identityʳ = λ x {γ} → 𝓡.*-identityʳ (x ⟨$⟩ γ)
      ; +-comm      = λ x y {γ} → 𝓡.+-comm (x ⟨$⟩ γ) (y ⟨$⟩ γ)
      ; ·-comm      = λ x y {γ} → 𝓡.*-comm (x ⟨$⟩ γ) (y ⟨$⟩ γ)
      ; distribˡ    = λ x y z {γ} → 𝓡.distribˡ (x ⟨$⟩ γ) (y ⟨$⟩ γ) (z ⟨$⟩ γ)
      }

  -- The ring object.
  ringObject : CommutativeRing
  ringObject = record
    { Carrier           = R
    ; isCommutativeRing = fromElementLaws addₛ mulₛ zeroₛ oneₛ negₛ laws
    }
