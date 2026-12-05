{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The formula "∃ u. u ∈ φ ∧ ρ(q, u)" in (γ, q), for φ a family of
-- subsets of ℚ over Γ and ρ a relation on ℚ, with introduction and
-- elimination at generalised elements; its roundedness for the
-- relations q < u and ρ>(q, u) ⇔ u < q of a lower and an upper cut
-- (`Wit-roundedL`, `Wit-roundedU`); and the two relations used by
-- the inverse of a positive cut (M7):
--
--   ρ⁻L (q, u) ⇔ q · u < 1,      ρ⁻U (q, l) ⇔ 0 < l ∧ 1 < q · l.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Witness
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Data.Unit.Polymorphic.Base using (tt)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; ‵⟨_,_⟩)
import Categories.Internal.Formula as Formula
open Formula regular extensive using (∙; _▹_; Fm; Var; var; ∃ⁿ; _∧ᶠ_; _∈ᶠ_; ⟦_⟧ᶠ; sound)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.OrderedField.Properties regular extensive as OFP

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
  Qo = Ordered.orderedField isRationals
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier

------------------------------------------------------------------------
-- ∃ u. u ∈ φ ∧ ρ(q, u)

module _ {Γ} (φ : Sub (Γ ×ᶜ Qᶜ)) (ρ : Sub (Qᶜ ×ᶜ Qᶜ)) where
  private
    γ : Var 0
    γ = var 0
    q : Var 1
    q = var 1

  Witᶠ : Fm (∙ ▹ Γ ▹ Qᶜ)
  Witᶠ = ∃ᶠ[ u ∶ Qᶜ ] ‵⟨ γ , u ⟩ ∈ᶠ φ ∧ᶠ ‵⟨ q , u ⟩ ∈ᶠ ρ

  opaque
    Witₛ : Sub (Γ ×ᶜ Qᶜ)
    Witₛ = ⟦ Witᶠ ⟧ᶠ

    Wit-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q u : Δ ⇒ Qᶜ) →
                ⟨ g , u ⟩ ⊩ φ → ⟨ q , u ⟩ ⊩ ρ → ⟨ g , q ⟩ ⊩ Witₛ
    Wit-intro g q u l m = from (sound Witᶠ ((tt , g) , q)) (pureᴸ (u
      , ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ identityʳ) refl) l
      , ⊩-resp-≈ {φ = ρ} (⟨⟩-cong₂ (⟺ identityʳ) refl) m))

    Wit-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Witₛ →
               Locally (λ k → Σ[ u ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , u ⟩ ⊩ φ × ⟨ q ∘ k , u ⟩ ⊩ ρ))
    Wit-elim g q h = let (c ▸ (u , l , m)) = to (sound Witᶠ ((tt , g) , q)) h in c ▸ (u , l , m)

------------------------------------------------------------------------
-- Roundedness of Witₛ φ ρ, for a relation R on the first argument of
-- ρ: ρ is closed under R-predecessors and can be moved R-up locally.

module _ {Γ} {φ : Sub (Γ ×ᶜ Qᶜ)} {ρ : Sub (Qᶜ ×ᶜ Qᶜ)}
  (R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e))
  (R-stable : ∀ {D E} {x y : D ⇒ Qᶜ} (h : E ⇒ D) → R x y → R (x ∘ h) (y ∘ h))
  (shrink : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ φ → ⟨ q , u ⟩ ⊩ ρ →
            Σ[ r ∈ D ⇒ Qᶜ ] (R q r × ⟨ r , u ⟩ ⊩ ρ))
  (closed : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ φ → ⟨ r , u ⟩ ⊩ ρ → R q r →
            ⟨ q , u ⟩ ⊩ ρ)
  where
  private
    Rnd : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Set (o ⊔ ℓ ⊔ e)
    Rnd {Δ} g q = Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R (q ∘ k) r × ⟨ g ∘ k , r ⟩ ⊩ Witₛ φ ρ))

    up : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Witₛ φ ρ → Rnd g q
    up {Δ} g q m = go (Wit-elim φ ρ g q m)
      where
      go : Locally (λ k → Σ[ u ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , u ⟩ ⊩ φ × ⟨ q ∘ k , u ⟩ ⊩ ρ)) →
           Rnd g q
      go (c ▸ (u , u∈ , ρu)) = go′ (shrink (g ∘ cover c) u∈ ρu)
        where
        go′ : Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (R (q ∘ cover c) r × ⟨ r , u ⟩ ⊩ ρ) → Rnd g q
        go′ (r , qr , ρr) = c ▸ (r , qr , Wit-intro φ ρ (g ∘ cover c) r u u∈ ρr)

    down : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Rnd g q → ⟨ g , q ⟩ ⊩ Witₛ φ ρ
    down {Δ} g q (c ▸ (r , qr , m)) =
      ⊩-local {a = ⟨ g , q ⟩} {φ = Witₛ φ ρ} c
        (⊩-resp-≈ {φ = Witₛ φ ρ} (⟺ ⟨⟩∘) (go (Wit-elim φ ρ (g ∘ C) r m)))
      where
      C = cover c
      go : Locally (λ k → Σ[ u ∈ _ ⇒ Qᶜ ] (⟨ (g ∘ C) ∘ k , u ⟩ ⊩ φ × ⟨ r ∘ k , u ⟩ ⊩ ρ)) →
           ⟨ g ∘ C , q ∘ C ⟩ ⊩ Witₛ φ ρ
      go (d ▸ (u , u∈ , ρu)) =
        ⊩-local {a = ⟨ g ∘ C , q ∘ C ⟩} {φ = Witₛ φ ρ} d
          (⊩-resp-≈ {φ = Witₛ φ ρ} (⟺ ⟨⟩∘)
            (Wit-intro φ ρ ((g ∘ C) ∘ D) ((q ∘ C) ∘ D) u u∈
              (closed ((g ∘ C) ∘ D) u∈ ρu (R-stable D qr))))
        where
        D = cover d

  Wit-rounded : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Witₛ φ ρ ⇔ Rnd g q
  Wit-rounded g q = mk⇔ (up g q) (down g q)

------------------------------------------------------------------------
-- The two witness relations of a lower and an upper cut: q < u, and
-- ρ>(q, u) ⇔ u < q. Witₛ φ for either is rounded, whatever φ is.

ρ> : Sub (Qᶜ ×ᶜ Qᶜ)
ρ> = ⟨ π₂ , π₁ ⟩ ^* ℚo.<ₛ

⊩-ρ> : ∀ {Δ} (q u : Δ ⇒ Qᶜ) → ⟨ q , u ⟩ ⊩ ρ> ⇔ u ℚo.< q
⊩-ρ> q u = mk⇔ (λ m → ⊩-resp-≈ {φ = ℚo.<ₛ} eq (to (⊩-^* ⟨ π₂ , π₁ ⟩ {ℚo.<ₛ}) m))
               (λ m → from (⊩-^* ⟨ π₂ , π₁ ⟩ {ℚo.<ₛ}) (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ eq) m))
  where
  eq : ⟨ π₂ , π₁ ⟩ ∘ ⟨ q , u ⟩ ≈ ⟨ u , q ⟩
  eq = ⟨⟩∘ ○ ⟨⟩-cong₂ project₂ project₁

_>′_ : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
a >′ b = b ℚo.< a

module _ {Γ} (φ : Sub (Γ ×ᶜ Qᶜ)) where
  Wit-roundedL : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
                 ⟨ g , q ⟩ ⊩ Witₛ φ ℚo.<ₛ ⇔
                 Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k ℚo.< r × ⟨ g ∘ k , r ⟩ ⊩ Witₛ φ ℚo.<ₛ))
  Wit-roundedL = Wit-rounded {φ = φ} {ρ = ℚo.<ₛ} ℚo._<_ (λ h → ℚo.<-stable h)
    (λ g _ ρu → OFP.dense Qo ρu) (λ g _ ρr q<r → ℚo.<-trans q<r ρr)

  Wit-roundedU : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
                 ⟨ g , q ⟩ ⊩ Witₛ φ ρ> ⇔
                 Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r ℚo.< q ∘ k × ⟨ g ∘ k , r ⟩ ⊩ Witₛ φ ρ>))
  Wit-roundedU = Wit-rounded {φ = φ} {ρ = ρ>} _>′_ (λ h → ℚo.<-stable h) shrink closed
    where
    shrink : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ φ → ⟨ q , u ⟩ ⊩ ρ> →
             Σ[ r ∈ D ⇒ Qᶜ ] (q >′ r × ⟨ r , u ⟩ ⊩ ρ>)
    shrink g {q} {u} _ ρu =
      let (m , u<m , m<q) = OFP.dense Qo (to (⊩-ρ> q u) ρu) in m , m<q , from (⊩-ρ> m u) u<m
    closed : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ φ → ⟨ r , u ⟩ ⊩ ρ> → q >′ r →
             ⟨ q , u ⟩ ⊩ ρ>
    closed g {q} {r} {u} _ ρr r<q = from (⊩-ρ> q u) (ℚo.<-trans (to (⊩-ρ> r u) ρr) r<q)

------------------------------------------------------------------------
-- Locatedness "q ∈ φ ∨ r ∈ ψ" as a formula: it is local and glues
-- along binary covers, and yields the binary cover IsCut asks for.

module _ {Γ} (φ ψ : Sub (Γ ×ᶜ Qᶜ)) where
  Locₛ : Sub (Γ ×ᶜ (Qᶜ ×ᶜ Qᶜ))
  Locₛ = ⟨ π₁ , π₁ ∘ π₂ ⟩ ^* φ ∨ₛ ⟨ π₁ , π₂ ∘ π₂ ⟩ ^* ψ

  Loc : ∀ {Δ} (g : Δ ⇒ Γ) (q r : Δ ⇒ Qᶜ) → Set (ℓ ⊔ e)
  Loc g q r = ⟨ g , ⟨ q , r ⟩ ⟩ ⊩ Locₛ

  private
    eq₁ : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} → ⟨ π₁ , π₁ ∘ π₂ ⟩ ∘ ⟨ g , ⟨ q , r ⟩ ⟩ ≈ ⟨ g , q ⟩
    eq₁ = ⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂ ○ project₁)
    eq₂ : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} → ⟨ π₁ , π₂ ∘ π₂ ⟩ ∘ ⟨ g , ⟨ q , r ⟩ ⟩ ≈ ⟨ g , r ⟩
    eq₂ = ⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂ ○ project₂)

  Loc-inl : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} → ⟨ g , q ⟩ ⊩ φ → Loc g q r
  Loc-inl {g = g} {q} {r} m =
    ⊩-∨₁ {φ = ⟨ π₁ , π₁ ∘ π₂ ⟩ ^* φ} {⟨ π₁ , π₂ ∘ π₂ ⟩ ^* ψ}
      (from (⊩-^* {a = ⟨ g , ⟨ q , r ⟩ ⟩} ⟨ π₁ , π₁ ∘ π₂ ⟩ {φ}) (⊩-resp-≈ {φ = φ} (⟺ eq₁) m))

  Loc-inr : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} → ⟨ g , r ⟩ ⊩ ψ → Loc g q r
  Loc-inr {g = g} {q} {r} m =
    ⊩-∨₂ {φ = ⟨ π₁ , π₁ ∘ π₂ ⟩ ^* φ} {⟨ π₁ , π₂ ∘ π₂ ⟩ ^* ψ}
      (from (⊩-^* {a = ⟨ g , ⟨ q , r ⟩ ⟩} ⟨ π₁ , π₂ ∘ π₂ ⟩ {ψ}) (⊩-resp-≈ {φ = ψ} (⟺ eq₂) m))

  Loc-local : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} (c : Cover Δ) →
              Loc (g ∘ cover c) (q ∘ cover c) (r ∘ cover c) → Loc g q r
  Loc-local {g = g} {q} {r} c m =
    ⊩-local {a = ⟨ g , ⟨ q , r ⟩ ⟩} {φ = Locₛ} c
      (⊩-resp-≈ {φ = Locₛ} (⟺ (⟨⟩∘ ○ ⟨⟩-cong₂ refl ⟨⟩∘)) m)

  Loc-glue : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} (b : BinaryCover Δ) →
             Loc (g ∘ e₁ b) (q ∘ e₁ b) (r ∘ e₁ b) → Loc (g ∘ e₂ b) (q ∘ e₂ b) (r ∘ e₂ b) → Loc g q r
  Loc-glue {g = g} {q} {r} b m₁ m₂ = glue⟨⟩ {φ = Locₛ} b
    (⊩-resp-≈ {φ = Locₛ} (⟨⟩-cong₂ refl (⟺ ⟨⟩∘)) m₁)
    (⊩-resp-≈ {φ = Locₛ} (⟨⟩-cong₂ refl (⟺ ⟨⟩∘)) m₂)

  Loc-out : ∀ {Δ} {g : Δ ⇒ Γ} {q r : Δ ⇒ Qᶜ} → Loc g q r →
            Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ φ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ ψ)
  Loc-out {g = g} {q} {r} m = go (to (⊩-∨ {a = a} {⟨ π₁ , π₁ ∘ π₂ ⟩ ^* φ} {⟨ π₁ , π₂ ∘ π₂ ⟩ ^* ψ}) m)
    where
    a = ⟨ g , ⟨ q , r ⟩ ⟩
    go : Σ[ b ∈ BinaryCover _ ] (a ∘ e₁ b ⊩ ⟨ π₁ , π₁ ∘ π₂ ⟩ ^* φ × a ∘ e₂ b ⊩ ⟨ π₁ , π₂ ∘ π₂ ⟩ ^* ψ) →
         Σ[ b ∈ BinaryCover _ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ φ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ ψ)
    go (b , l , u) =
        b
      , ⊩-resp-≈ {φ = φ} (pullˡ eq₁ ○ ⟨⟩∘) (to (⊩-^* {a = a ∘ e₁ b} ⟨ π₁ , π₁ ∘ π₂ ⟩ {φ}) l)
      , ⊩-resp-≈ {φ = ψ} (pullˡ eq₂ ○ ⟨⟩∘) (to (⊩-^* {a = a ∘ e₂ b} ⟨ π₁ , π₂ ∘ π₂ ⟩ {ψ}) u)

------------------------------------------------------------------------
-- The relations for the inverse

private
  -- the product of the components at ⟨ q , u ⟩
  prod : ∀ {Δ} (q u : Δ ⇒ Qᶜ) → (π₁ ℚ.· π₂) ∘ ⟨ q , u ⟩ ≈ q ℚ.· u
  prod {Δ} q u = ℚ.∘-· π₁ π₂ ⟨ q , u ⟩ ○ QH.*-cong Δ project₁ project₂

  pull< : ∀ {Δ} (f : Qᶜ ×ᶜ Qᶜ ⇒ Qᶜ ×ᶜ Qᶜ) {a : Δ ⇒ Qᶜ ×ᶜ Qᶜ} {s t : Δ ⇒ Qᶜ} →
          f ∘ a ≈ ⟨ s , t ⟩ → a ⊩ f ^* ℚo.<ₛ ⇔ s ℚo.< t
  pull< f {a} eq = mk⇔
    (λ m → ⊩-resp-≈ {φ = ℚo.<ₛ} eq (to (⊩-^* {a = a} f {ℚo.<ₛ}) m))
    (λ m → from (⊩-^* {a = a} f {ℚo.<ₛ}) (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ eq) m))

ρ⁻L ρ⁻U-pos ρ⁻U-big ρ⁻U : Sub (Qᶜ ×ᶜ Qᶜ)
ρ⁻L = ⟨ π₁ ℚ.· π₂ , ℚ.1# ⟩ ^* ℚo.<ₛ
ρ⁻U-pos = ⟨ ℚ.0# , π₂ ⟩ ^* ℚo.<ₛ
ρ⁻U-big = ⟨ ℚ.1# , π₁ ℚ.· π₂ ⟩ ^* ℚo.<ₛ
ρ⁻U = ρ⁻U-pos ∧ₛ ρ⁻U-big

⊩-ρ⁻L : ∀ {Δ} (q u : Δ ⇒ Qᶜ) → ⟨ q , u ⟩ ⊩ ρ⁻L ⇔ q ℚ.· u ℚo.< ℚ.1#
⊩-ρ⁻L q u = pull< ⟨ π₁ ℚ.· π₂ , ℚ.1# ⟩ (⟨⟩∘ ○ ⟨⟩-cong₂ (prod q u) (ℚ.∘-1 ⟨ q , u ⟩))

⊩-ρ⁻U : ∀ {Δ} (q l : Δ ⇒ Qᶜ) → ⟨ q , l ⟩ ⊩ ρ⁻U ⇔ (ℚ.0# ℚo.< l × ℚ.1# ℚo.< q ℚ.· l)
⊩-ρ⁻U q l = mk⇔
  (λ m → let (p , b) = to (⊩-∧ {a = ⟨ q , l ⟩} {φ = ρ⁻U-pos} {ψ = ρ⁻U-big}) m
         in to P p , to B b)
  (λ (p , b) → from (⊩-∧ {a = ⟨ q , l ⟩} {φ = ρ⁻U-pos} {ψ = ρ⁻U-big}) (from P p , from B b))
  where
  P = pull< ⟨ ℚ.0# , π₂ ⟩ {a = ⟨ q , l ⟩} (⟨⟩∘ ○ ⟨⟩-cong₂ (ℚ.∘-0 ⟨ q , l ⟩) project₂)
  B = pull< ⟨ ℚ.1# , π₁ ℚ.· π₂ ⟩ {a = ⟨ q , l ⟩} (⟨⟩∘ ○ ⟨⟩-cong₂ (ℚ.∘-1 ⟨ q , l ⟩) (prod q l))
