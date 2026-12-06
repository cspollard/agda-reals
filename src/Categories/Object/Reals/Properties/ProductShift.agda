{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product formula moved along a map of stages, congruence in the
-- factors (pointwise equivalence of the four parts), and commutativity
-- (M7). Proved once for a generic placement
-- `rel` of q against the corner products, then for L× and U×.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductShift
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; ‵⟨_,_⟩)
open import Categories.Internal.Formula regular extensive using (Tmᶠ; Env; _⟨_⟩ᵗ)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (Box; box; Corners; module Formula)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier

  -- φ′ at a stage of Δ is φ along h
  _≅[_]_ : ∀ {Γ Δ} → Sub (Δ ×ᶜ Qᶜ) → Δ ⇒ Γ → Sub (Γ ×ᶜ Qᶜ) → Set _
  _≅[_]_ {Δ = Δ} φ′ h φ = ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ φ

  -- φ and ψ have the same members at every stage
  _≅_ : ∀ {Γ} → Sub (Γ ×ᶜ Qᶜ) → Sub (Γ ×ᶜ Qᶜ) → Set _
  _≅_ {Γ} φ ψ = ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ g , s ⟩ ⊩ ψ

  ≅id : ∀ {Γ} {φ ψ : Sub (Γ ×ᶜ Qᶜ)} → φ ≅ ψ → φ ≅[ id ] ψ
  ≅id {ψ = ψ} e g s = mk⇔ (λ m → ⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ (⟺ identityˡ) refl) (to (e g s) m))
                         (λ m → from (e g s) (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ identityˡ refl) m))

module Generic
  (rel : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ)
  (rel-cong : ∀ {W} {x x′ y y′ : W ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → rel x y ≈ rel x′ y′)
  (relᵗ : ∀ {Ξ} → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ (Qᶜ ×ᶜ Qᶜ))
  (rel-sound : ∀ {Ξ Δ} (s t : Tmᶠ Ξ Qᶜ) (ρ : Env Δ Ξ) → relᵗ s t ⟨ ρ ⟩ᵗ ≈ rel (s ⟨ ρ ⟩ᵗ) (t ⟨ ρ ⟩ᵗ))
  where

  module F {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) = Formula L₁ U₁ L₂ U₂ rel rel-cong relᵗ rel-sound

  M : ∀ {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) → Sub (Γ ×ᶜ Qᶜ)
  M L₁ U₁ L₂ U₂ = F.Mulₛ L₁ U₁ L₂ U₂

  module _ {Γ Δ} (h : Δ ⇒ Γ) {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)} {L₁′ U₁′ L₂′ U₂′ : Sub (Δ ×ᶜ Qᶜ)}
    (e₁ : L₁′ ≅[ h ] L₁) (e₂ : U₁′ ≅[ h ] U₁) (e₃ : L₂′ ≅[ h ] L₂) (e₄ : U₂′ ≅[ h ] U₂) where

    private
      fwd : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
            ⟨ g , s ⟩ ⊩ M L₁′ U₁′ L₂′ U₂′ → ⟨ h ∘ g , s ⟩ ⊩ M L₁ U₁ L₂ U₂
      fwd {D} g s m = go (F.Mul-elim L₁′ U₁′ L₂′ U₂′ g s m)
        where
        go : Σ[ c ∈ Cover D ] Σ[ B ∈ Box L₁′ U₁′ L₂′ U₂′ (g ∘ cover c) ]
               Corners (F.R L₁′ U₁′ L₂′ U₂′) (s ∘ cover c) B →
             ⟨ h ∘ g , s ⟩ ⊩ M L₁ U₁ L₂ U₂
        go (c , box a b x d a∈ b∈ x∈ d∈ , cs) =
          ⊩-local {a = ⟨ h ∘ g , s ⟩} {φ = M L₁ U₁ L₂ U₂} c
            (⊩-resp-≈ {φ = M L₁ U₁ L₂ U₂} (⟨⟩-cong₂ sym-assoc refl ○ ⟺ ⟨⟩∘)
              (F.Mul-intro L₁ U₁ L₂ U₂ (h ∘ (g ∘ cover c)) (s ∘ cover c)
                (box a b x d (to (e₁ _ a) a∈) (to (e₂ _ b) b∈) (to (e₃ _ x) x∈) (to (e₄ _ d) d∈))
                cs))

      bwd : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
            ⟨ h ∘ g , s ⟩ ⊩ M L₁ U₁ L₂ U₂ → ⟨ g , s ⟩ ⊩ M L₁′ U₁′ L₂′ U₂′
      bwd {D} g s m = go (F.Mul-elim L₁ U₁ L₂ U₂ (h ∘ g) s m)
        where
        as : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} (c : Cover D) {y : Γ′ c ⇒ Qᶜ} → ⟨ (h ∘ g) ∘ cover c , y ⟩ ⊩ φ → ⟨ h ∘ (g ∘ cover c) , y ⟩ ⊩ φ
        as {φ} _ = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ assoc refl)
        go : Σ[ c ∈ Cover D ] Σ[ B ∈ Box L₁ U₁ L₂ U₂ ((h ∘ g) ∘ cover c) ]
               Corners (F.R L₁ U₁ L₂ U₂) (s ∘ cover c) B →
             ⟨ g , s ⟩ ⊩ M L₁′ U₁′ L₂′ U₂′
        go (c , box a b x d a∈ b∈ x∈ d∈ , cs) =
          ⊩-local {a = ⟨ g , s ⟩} {φ = M L₁′ U₁′ L₂′ U₂′} c
            (⊩-resp-≈ {φ = M L₁′ U₁′ L₂′ U₂′} (⟺ ⟨⟩∘)
              (F.Mul-intro L₁′ U₁′ L₂′ U₂′ (g ∘ cover c) (s ∘ cover c)
                (box a b x d (from (e₁ _ a) (as {φ = L₁} c a∈)) (from (e₂ _ b) (as {φ = U₁} c b∈))
                             (from (e₃ _ x) (as {φ = L₂} c x∈)) (from (e₄ _ d) (as {φ = U₂} c d∈)))
                cs))

    shift : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) →
            ⟨ g , s ⟩ ⊩ M L₁′ U₁′ L₂′ U₂′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ M L₁ U₁ L₂ U₂
    shift g s = mk⇔ (fwd g s) (bwd g s)

  cong : ∀ {Γ} {L₁ U₁ L₂ U₂ L₁′ U₁′ L₂′ U₂′ : Sub (Γ ×ᶜ Qᶜ)} →
         L₁ ≅ L₁′ → U₁ ≅ U₁′ → L₂ ≅ L₂′ → U₂ ≅ U₂′ →
         ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ M L₁ U₁ L₂ U₂ ⇔ ⟨ g , s ⟩ ⊩ M L₁′ U₁′ L₂′ U₂′
  cong {L₁′ = L₁′} {U₁′} {L₂′} {U₂′} e₁ e₂ e₃ e₄ g s =
    mk⇔ (λ m → ⊩-resp-≈ {φ = M L₁′ U₁′ L₂′ U₂′} (⟨⟩-cong₂ identityˡ refl) (to (sh g s) m))
        (λ m → from (sh g s) (⊩-resp-≈ {φ = M L₁′ U₁′ L₂′ U₂′} (⟨⟩-cong₂ (⟺ identityˡ) refl) m))
    where
    sh = shift id (≅id e₁) (≅id e₂) (≅id e₃) (≅id e₄)

  comm : ∀ {Γ} (L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)) {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
         ⟨ g , q ⟩ ⊩ M L₁ U₁ L₂ U₂ → ⟨ g , q ⟩ ⊩ M L₂ U₂ L₁ U₁
  comm L₁ U₁ L₂ U₂ {Δ} g q m = go (F.Mul-elim L₁ U₁ L₂ U₂ g q m)
    where
    R = F.R L₁ U₁ L₂ U₂
    sw : ∀ {D} {p : D ⇒ Qᶜ} (y z : D ⇒ Qᶜ) → R p (y ℚ.· z) → R p (z ℚ.· y)
    sw {D} y z = ⊩-resp-≈ {φ = ℚo.<ₛ} (rel-cong refl (QH.*-comm D y z))
    go : Σ[ c ∈ Cover Δ ] Σ[ B ∈ Box L₁ U₁ L₂ U₂ (g ∘ cover c) ] Corners R (q ∘ cover c) B →
         ⟨ g , q ⟩ ⊩ M L₂ U₂ L₁ U₁
    go (c , box a b x d a∈ b∈ x∈ d∈ , (rac , rad) , (rbc , rbd)) =
      ⊩-local {a = ⟨ g , q ⟩} {φ = M L₂ U₂ L₁ U₁} c
        (⊩-resp-≈ {φ = M L₂ U₂ L₁ U₁} (⟺ ⟨⟩∘)
          (F.Mul-intro L₂ U₂ L₁ U₁ (g ∘ cover c) (q ∘ cover c) (box x d a b x∈ d∈ a∈ b∈)
            ((sw a x rac , sw b x rbc) , (sw a d rad , sw b d rbd))))

private
  lo hi : ∀ {W} → W ⇒ Qᶜ → W ⇒ Qᶜ → W ⇒ Qᶜ ×ᶜ Qᶜ
  lo x y = ⟨ x , y ⟩
  hi x y = ⟨ y , x ⟩

module Lo = Generic lo (λ p q → ⟨⟩-cong₂ p q) ‵⟨_,_⟩ (λ _ _ _ → refl)
module Up = Generic hi (λ p q → ⟨⟩-cong₂ q p) (λ s t → ‵⟨ t , s ⟩) (λ _ _ _ → refl)
