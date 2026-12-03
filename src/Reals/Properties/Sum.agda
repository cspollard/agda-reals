{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The sum of two cuts (M7; HoTT book §11.2.1):
--
--   L₊ = { q | ∃ r. r ∈ L₁ ∧ q − r ∈ L₂ },   U₊ = { q | ∃ r. r ∈ U₁ ∧ q − r ∈ U₂ }
--
-- is a cut. Locatedness uses Locate: for q < r pick 0 < ε < r − q and
-- a ∈ L₁ with a + ε ∈ U₁; then q − a < r − (a + ε), and locatedness of
-- the second cut there decides q ∈ L₊ or r ∈ U₊.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Sum
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Locate regular extensive pnno isRationals using (Gap-elim; locate)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open Cuts using (_⊙ᵇ_)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  ----------------------------------------------------------------------
  -- Ring facts

  ∘-− : ∀ {D E} (x y : D ⇒ Qᶜ) (h : E ⇒ D) → (x ℚ.- y) ∘ h ≈ x ∘ h ℚ.- y ∘ h
  ∘-− {E = E} x y h = ℚ.∘-+ x (ℚ.- y) h ○ QH.+-congˡ E (ℚ.∘-- y h)

  -- a + (b − a) ≈ b
  shift : ∀ {D} (a b : D ⇒ Qᶜ) → a ℚ.+ (b ℚ.- a) ≈ b
  shift {D} a b = QH.+-congˡ D (QH.+-comm D b (ℚ.- a)) ○ QH.sym D (QH.+-assoc D a (ℚ.- a) b)
                ○ QH.+-congʳ D (QH.-‿inverseʳ D a) ○ QH.+-identityˡ D b

  -- r + s ≈ q ⇒ q − r ≈ s
  diff : ∀ {D} {r s q : D ⇒ Qᶜ} → r ℚ.+ s ≈ q → q ℚ.- r ≈ s
  diff {D} {r} {s} {q} eq =
      QH.+-congʳ D (QH.sym D eq ○ QH.+-comm D r s) ○ QH.+-assoc D s r (ℚ.- r)
    ○ QH.+-congˡ D (QH.-‿inverseʳ D r) ○ QH.+-identityʳ D s

  -- (y − x) + x ≈ y
  cancelʳ : ∀ {D} (y x : D ⇒ Qᶜ) → (y ℚ.- x) ℚ.+ x ≈ y
  cancelʳ {D} y x = QH.+-assoc D y (ℚ.- x) x ○ QH.+-congˡ D (QH.-‿inverseˡ D x) ○ QH.+-identityʳ D y

  -- a < b, c < d ⇒ a + c < b + d
  +-mono₂ : ∀ {D} {a b c d : D ⇒ Qᶜ} → a ℚo.< b → c ℚo.< d → a ℚ.+ c ℚo.< b ℚ.+ d
  +-mono₂ {b = b} {c = c} p q = ℚo.<-trans (ℚo.+-mono-< c p) (OFP.+-monoˡ-< Qf b q)

------------------------------------------------------------------------
-- The formula "∃ r. r ∈ φ ∧ q − r ∈ ψ" in (γ, q).

module _ {Γ} (φ ψ : Sub (Γ ×ᶜ Qᶜ)) where
  SumL SumR Sum-body : Sub ((Γ ×ᶜ Qᶜ) ×ᶜ Qᶜ)
  SumL = ⟨ π₁ ∘ π₁ , π₂ ⟩ ^* φ
  SumR = ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℚ.- π₂ ⟩ ^* ψ
  Sum-body = SumL ∧ₛ SumR

  opaque
    Sumₛ : Sub (Γ ×ᶜ Qᶜ)
    Sumₛ = ∃ₛ π₁ Sum-body

    Sum-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q r : Δ ⇒ Qᶜ) →
                ⟨ g , r ⟩ ⊩ φ → ⟨ g , q ℚ.- r ⟩ ⊩ ψ → ⟨ g , q ⟩ ⊩ Sumₛ
    Sum-intro {Δ} g q r l m =
      ⊩-resp-≈ {φ = Sumₛ} project₁ (⊩-∃-intro π₁ {φ = Sum-body} {b = b}
        (from (⊩-∧ {a = b} {φ = SumL} {ψ = SumR})
          ( from (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ⟩ {φ}) (⊩-resp-≈ {φ = φ} (⟺ eqL) l)
          , from (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℚ.- π₂ ⟩ {ψ}) (⊩-resp-≈ {φ = ψ} (⟺ eqR) m))))
      where
      b : Δ ⇒ (Γ ×ᶜ Qᶜ) ×ᶜ Qᶜ
      b = ⟨ ⟨ g , q ⟩ , r ⟩
      p₁₁ : (π₁ ∘ π₁) ∘ b ≈ g
      p₁₁ = pullʳ project₁ ○ project₁
      eqL : ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ b ≈ ⟨ g , r ⟩
      eqL = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ project₂
      eqR : ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℚ.- π₂ ⟩ ∘ b ≈ ⟨ g , q ℚ.- r ⟩
      eqR = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁
              (∘-− (π₂ ∘ π₁) π₂ b ○ QH.+-cong Δ (pullʳ project₁ ○ project₂) (QH.-‿cong Δ project₂))

    Sum-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Sumₛ →
               Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
                 (⟨ g ∘ cover c , r ⟩ ⊩ φ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ ψ)
    Sum-elim {Δ} g q h = go (to (⊩-∃ {a = ⟨ g , q ⟩} π₁ {Sum-body}) h)
      where
      go : (Σ[ c ∈ Cover Δ ] Σ[ b ∈ Γ′ c ⇒ (Γ ×ᶜ Qᶜ) ×ᶜ Qᶜ ]
              (π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ cover c × b ⊩ Sum-body)) →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ g ∘ cover c , r ⟩ ⊩ φ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ ψ)
      go (c , b , eq , m) =
          c , π₂ ∘ b
        , ⊩-resp-≈ {φ = φ} eqL (to (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ⟩ {φ}) (proj₁ lm))
        , ⊩-resp-≈ {φ = ψ} eqR (to (⊩-^* {a = b} ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℚ.- π₂ ⟩ {ψ}) (proj₂ lm))
        where
        lm : b ⊩ SumL × b ⊩ SumR
        lm = to (⊩-∧ {a = b} {φ = SumL} {ψ = SumR}) m
        p₁₁ : (π₁ ∘ π₁) ∘ b ≈ g ∘ cover c
        p₁₁ = pullʳ eq ○ pullˡ project₁
        p₂₁ : (π₂ ∘ π₁) ∘ b ≈ q ∘ cover c
        p₂₁ = pullʳ eq ○ pullˡ project₂
        eqL : ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ b ≈ ⟨ g ∘ cover c , π₂ ∘ b ⟩
        eqL = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ refl
        eqR : ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℚ.- π₂ ⟩ ∘ b ≈ ⟨ g ∘ cover c , q ∘ cover c ℚ.- π₂ ∘ b ⟩
        eqR = ⟨⟩∘ ○ ⟨⟩-cong₂ p₁₁ (∘-− (π₂ ∘ π₁) π₂ b ○ QH.+-congʳ _ p₂₁)

  Sum-intro′ : ∀ {Δ} (g : Δ ⇒ Γ) {q r s : Δ ⇒ Qᶜ} →
               ⟨ g , r ⟩ ⊩ φ → ⟨ g , s ⟩ ⊩ ψ → r ℚ.+ s ≈ q → ⟨ g , q ⟩ ⊩ Sumₛ
  Sum-intro′ g {q} {r} l m eq =
    Sum-intro g q r l (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ refl (⟺ (diff eq))) m)

------------------------------------------------------------------------
-- Roundedness, for either direction R of the order: if ψ is closed
-- under R-predecessors and rounded, so is the sum.

module _ {Γ} {φ ψ : Sub (Γ ×ᶜ Qᶜ)}
  (R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e))
  (R-resp : ∀ {D} {x x′ y y′ : D ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → R x y → R x′ y′)
  (R-+ : ∀ {D} (z : D ⇒ Qᶜ) {x y : D ⇒ Qᶜ} → R x y → R (z ℚ.+ x) (z ℚ.+ y))
  (R-stable : ∀ {D E} {x y : D ⇒ Qᶜ} (h : E ⇒ D) → R x y → R (x ∘ h) (y ∘ h))
  (rounded : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ ψ →
             Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (R (q ∘ cover c) r × ⟨ g ∘ cover c , r ⟩ ⊩ ψ))
  (closed : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → ⟨ g , r ⟩ ⊩ ψ → R q r → ⟨ g , q ⟩ ⊩ ψ)
  where
  private
    Rnd : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Set (o ⊔ ℓ ⊔ e)
    Rnd {Δ} g q = Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (R (q ∘ cover c) r × ⟨ g ∘ cover c , r ⟩ ⊩ Sumₛ φ ψ)

    up : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Sumₛ φ ψ → Rnd g q
    up {Δ} g q m = go₁ (Sum-elim φ ψ g q m)
      where
      go₁ : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
              (⟨ g ∘ cover c , r ⟩ ⊩ φ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ ψ) → Rnd g q
      go₁ (c , r , l₁ , l₂) = go₂ (rounded (g ∘ cover c) (q ∘ cover c ℚ.- r) l₂)
        where
        C = cover c
        go₂ : Σ[ d ∈ Cover (Γ′ c) ] Σ[ t ∈ Γ′ d ⇒ Qᶜ ]
                (R ((q ∘ C ℚ.- r) ∘ cover d) t × ⟨ (g ∘ C) ∘ cover d , t ⟩ ⊩ ψ) → Rnd g q
        go₂ (d , t , lt , l₂′) =
            c ⊙ d , r ∘ D ℚ.+ t
          , R-resp eq refl (R-+ (r ∘ D) lt)
          , ⊩-resp-≈ {φ = Sumₛ φ ψ} (⟨⟩-cong₂ assoc refl)
              (Sum-intro′ φ ψ ((g ∘ C) ∘ D) (Cuts.⊩-later {φ = φ} D l₁) l₂′ refl)
          where
          D = cover d
          eq : r ∘ D ℚ.+ (q ∘ C ℚ.- r) ∘ D ≈ q ∘ (C ∘ D)
          eq = QH.+-congˡ _ (∘-− (q ∘ C) r D) ○ shift (r ∘ D) ((q ∘ C) ∘ D) ○ assoc

    down : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Rnd g q → ⟨ g , q ⟩ ⊩ Sumₛ φ ψ
    down {Δ} g q (c , q′ , lt , m) =
      ⊩-local {a = ⟨ g , q ⟩} {φ = Sumₛ φ ψ} c
        (⊩-resp-≈ {φ = Sumₛ φ ψ} (⟺ ⟨⟩∘) (go (Sum-elim φ ψ (g ∘ C) q′ m)))
      where
      C = cover c
      go : Σ[ d ∈ Cover (Γ′ c) ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ]
             (⟨ (g ∘ C) ∘ cover d , r ⟩ ⊩ φ × ⟨ (g ∘ C) ∘ cover d , q′ ∘ cover d ℚ.- r ⟩ ⊩ ψ) →
           ⟨ g ∘ C , q ∘ C ⟩ ⊩ Sumₛ φ ψ
      go (d , r , l₁ , l₂) =
        ⊩-local {a = ⟨ g ∘ C , q ∘ C ⟩} {φ = Sumₛ φ ψ} d
          (⊩-resp-≈ {φ = Sumₛ φ ψ} (⟺ ⟨⟩∘)
            (Sum-intro φ ψ ((g ∘ C) ∘ D) ((q ∘ C) ∘ D) r l₁ (closed ((g ∘ C) ∘ D) l₂ lt′)))
        where
        D = cover d
        lt′ : R ((q ∘ C) ∘ D ℚ.- r) (q′ ∘ D ℚ.- r)
        lt′ = R-resp (QH.+-comm _ (ℚ.- r) ((q ∘ C) ∘ D)) (QH.+-comm _ (ℚ.- r) (q′ ∘ D))
                (R-+ (ℚ.- r) (R-stable D lt))

  Sum-rounded : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Sumₛ φ ψ ⇔ Rnd g q
  Sum-rounded g q = mk⇔ (up g q) (down g q)

------------------------------------------------------------------------
-- Inhabitedness

Sum-inhabited : ∀ {Γ} {φ ψ : Sub (Γ ×ᶜ Qᶜ)} →
                (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ φ) →
                (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ ψ) →
                Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Sumₛ φ ψ
Sum-inhabited {φ = φ} {ψ} (c , r , m₁) h₂ = go (Cuts.inhabited-at h₂ (cover c))
  where
  go : Σ[ d ∈ Cover (Γ′ c) ] Σ[ s ∈ Γ′ d ⇒ Qᶜ ] ⟨ cover c ∘ cover d , s ⟩ ⊩ ψ →
       Σ[ c′ ∈ Cover _ ] Σ[ q ∈ Γ′ c′ ⇒ Qᶜ ] ⟨ cover c′ , q ⟩ ⊩ Sumₛ φ ψ
  go (d , s , m₂) =
    c ⊙ d , r ∘ cover d ℚ.+ s ,
    Sum-intro′ φ ψ (cover c ∘ cover d) (Cuts.⊩-later {φ = φ} (cover d) m₁) m₂ refl

------------------------------------------------------------------------
-- The sum of two cuts is a cut.

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where
  private
    module IC₁ = S.IsCut ic₁
    module IC₂ = S.IsCut ic₂

  L₊ U₊ : Sub (Γ ×ᶜ Qᶜ)
  L₊ = Sumₛ L₁ L₂
  U₊ = Sumₛ U₁ U₂

  private
    disjoint₊ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L₊ → ⟨ g , q ⟩ ⊩ U₊ → IsInitial Δ
    disjoint₊ {Δ} g q l u = go₁ (Sum-elim L₁ L₂ g q l)
      where
      go₁ : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
              (⟨ g ∘ cover c , r ⟩ ⊩ L₁ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ L₂) → IsInitial Δ
      go₁ (c , r , l₁ , l₂) =
        initial-local c (go₂ (Sum-elim U₁ U₂ (g ∘ C) (q ∘ C) (Cuts.⊩-later {φ = U₊} C u)))
        where
        C = cover c
        go₂ : Σ[ d ∈ Cover (Γ′ c) ] Σ[ r′ ∈ Γ′ d ⇒ Qᶜ ]
                (⟨ (g ∘ C) ∘ cover d , r′ ⟩ ⊩ U₁ × ⟨ (g ∘ C) ∘ cover d , (q ∘ C) ∘ cover d ℚ.- r′ ⟩ ⊩ U₂) →
              IsInitial (Γ′ c)
        go₂ (d , r′ , u₁ , u₂) = initial-local d (ℚo.<-irrefl (ℚo.<-resp-≈ eq₁ eq₂ (+-mono₂ lt₁ lt₂)))
          where
          D = cover d
          lt₁ : r ∘ D ℚo.< r′
          lt₁ = Cuts.L<U ic₁ ((g ∘ C) ∘ D) (Cuts.⊩-later {φ = L₁} D l₁) u₁
          lt₂ : (q ∘ C ℚ.- r) ∘ D ℚo.< (q ∘ C) ∘ D ℚ.- r′
          lt₂ = Cuts.L<U ic₂ ((g ∘ C) ∘ D) (Cuts.⊩-later {φ = L₂} D l₂) u₂
          eq₁ : r ∘ D ℚ.+ (q ∘ C ℚ.- r) ∘ D ≈ (q ∘ C) ∘ D
          eq₁ = QH.+-congˡ _ (∘-− (q ∘ C) r D) ○ shift (r ∘ D) ((q ∘ C) ∘ D)
          eq₂ : r′ ℚ.+ ((q ∘ C) ∘ D ℚ.- r′) ≈ (q ∘ C) ∘ D
          eq₂ = shift r′ ((q ∘ C) ∘ D)

    located₊ : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q ℚo.< r →
               Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ L₊ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U₊)
    located₊ {Δ} g {q} {r} q<r = go₁ (OFP.dense Qf (OFP.<⇒0<- Qf q<r))
      where
      Res : Set (o ⊔ ℓ ⊔ e)
      Res = Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ L₊ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U₊)
      go₁ : Σ[ ε ∈ Δ ⇒ Qᶜ ] (ℚ.0# ℚo.< ε × ε ℚo.< r ℚ.- q) → Res
      go₁ (ε , 0<ε , ε<) = go₂ (Gap-elim L₁ U₁ g ε (locate ic₁ g 0<ε))
        where
        go₂ : Σ[ c ∈ Cover Δ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
                (⟨ g ∘ cover c , a ⟩ ⊩ L₁ × ⟨ g ∘ cover c , a ℚ.+ ε ∘ cover c ⟩ ⊩ U₁) → Res
        go₂ (c , a , l₁ , u₁) = go₃ (IC₂.located (g ∘ C) lt)
          where
          C = cover c
          x y ε′ : Γ′ c ⇒ Qᶜ
          x = q ∘ C
          y = r ∘ C
          ε′ = ε ∘ C
          -- x < y − ε, so x − a < (y − ε) − a
          x<y-ε : x ℚo.< y ℚ.- ε′
          x<y-ε = ℚo.<-resp-≈ (diff refl) refl (ℚo.+-mono-< (ℚ.- ε′)
                    (ℚo.<-resp-≈ refl (cancelʳ y x) (ℚo.+-mono-< x
                      (ℚo.<-resp-≈ refl (∘-− r q C) (ℚo.<-stable C ε<)))))
          lt : x ℚ.- a ℚo.< (y ℚ.- ε′) ℚ.- a
          lt = ℚo.+-mono-< (ℚ.- a) x<y-ε
          -- (a + ε) + ((y − ε) − a) ≈ y
          split : (a ℚ.+ ε′) ℚ.+ ((y ℚ.- ε′) ℚ.- a) ≈ y
          split = QH.+-congˡ _ (QH.+-comm _ (y ℚ.- ε′) (ℚ.- a))
                ○ QH.sym _ (QH.+-assoc _ (a ℚ.+ ε′) (ℚ.- a) (y ℚ.- ε′))
                ○ QH.+-congʳ _ (diff refl) ○ shift ε′ y
          go₃ : Σ[ b ∈ BinaryCover (Γ′ c) ]
                  (⟨ (g ∘ C) ∘ e₁ b , (x ℚ.- a) ∘ e₁ b ⟩ ⊩ L₂ ×
                   ⟨ (g ∘ C) ∘ e₂ b , ((y ℚ.- ε′) ℚ.- a) ∘ e₂ b ⟩ ⊩ U₂) → Res
          go₃ (b , l₂ , u₂) =
              c ⊙ᵇ b
            , ⊩-resp-≈ {φ = L₊} (⟨⟩-cong₂ assoc assoc)
                (Sum-intro L₁ L₂ ((g ∘ C) ∘ e₁ b) (x ∘ e₁ b) (a ∘ e₁ b)
                  (Cuts.⊩-later {φ = L₁} (e₁ b) l₁)
                  (⊩-resp-≈ {φ = L₂} (⟨⟩-cong₂ refl (∘-− x a (e₁ b))) l₂))
            , ⊩-resp-≈ {φ = U₊} (⟨⟩-cong₂ assoc assoc)
                (Sum-intro′ U₁ U₂ ((g ∘ C) ∘ e₂ b)
                  (Cuts.⊩-later {φ = U₁} (e₂ b) u₁) u₂
                  (⟺ (ℚ.∘-+ (a ℚ.+ ε′) ((y ℚ.- ε′) ℚ.- a) (e₂ b)) ○ (split ⟩∘⟨refl)))

    _<′_ _>′_ : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
    a <′ b = a ℚo.< b
    a >′ b = b ℚo.< a

  IsCut-+ : S.IsCut isRationals L₊ U₊
  IsCut-+ = record
    { inhabitedL = Sum-inhabited IC₁.inhabitedL IC₂.inhabitedL
    ; inhabitedU = Sum-inhabited IC₁.inhabitedU IC₂.inhabitedU
    ; roundedL   = Sum-rounded {φ = L₁} {ψ = L₂} _<′_ ℚo.<-resp-≈ (λ z → OFP.+-monoˡ-< Qf z) (λ h → ℚo.<-stable h)
                     (λ g q → to (IC₂.roundedL g q)) (Cuts.L-down ic₂)
    ; roundedU   = Sum-rounded {φ = U₁} {ψ = U₂} _>′_ (λ ex ey → ℚo.<-resp-≈ ey ex)
                     (λ z → OFP.+-monoˡ-< Qf z) (λ h → ℚo.<-stable h)
                     (λ g q → to (IC₂.roundedU g q)) (λ g u lt → Cuts.U-up ic₂ g u lt)
    ; disjoint   = disjoint₊
    ; located    = located₊
    }

------------------------------------------------------------------------
-- Moving the summands along a map, and commutativity.

module _ {Γ Δ} (h : Δ ⇒ Γ) {φ ψ : Sub (Γ ×ᶜ Qᶜ)} {φ′ ψ′ : Sub (Δ ×ᶜ Qᶜ)}
  (eφ : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ φ)
  (eψ : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ ψ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ ψ)
  where
  private
    fwd : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′ → ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ
    fwd {D} g s m = go (Sum-elim φ′ ψ′ g s m)
      where
      go : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ g ∘ cover c , r ⟩ ⊩ φ′ × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ ψ′) →
           ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ
      go (c , r , l , k) = ⊩-local {a = ⟨ h ∘ g , s ⟩} {φ = Sumₛ φ ψ} c
        (⊩-resp-≈ {φ = Sumₛ φ ψ} (⟨⟩-cong₂ sym-assoc refl ○ ⟺ ⟨⟩∘)
          (Sum-intro φ ψ (h ∘ (g ∘ cover c)) (s ∘ cover c) r
            (to (eφ (g ∘ cover c) r) l) (to (eψ (g ∘ cover c) (s ∘ cover c ℚ.- r)) k)))

    bwd : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
    bwd {D} g s m = go (Sum-elim φ ψ (h ∘ g) s m)
      where
      go : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ (h ∘ g) ∘ cover c , r ⟩ ⊩ φ × ⟨ (h ∘ g) ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ ψ) →
           ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
      go (c , r , l , k) = ⊩-local {a = ⟨ g , s ⟩} {φ = Sumₛ φ′ ψ′} c
        (⊩-resp-≈ {φ = Sumₛ φ′ ψ′} (⟺ ⟨⟩∘)
          (Sum-intro φ′ ψ′ (g ∘ cover c) (s ∘ cover c) r
            (from (eφ (g ∘ cover c) r) (⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ assoc refl) l))
            (from (eψ (g ∘ cover c) (s ∘ cover c ℚ.- r)) (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ assoc refl) k))))

  Sum-shift : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ
  Sum-shift g s = mk⇔ (fwd g s) (bwd g s)

Sum-comm : ∀ {Γ} (φ ψ : Sub (Γ ×ᶜ Qᶜ)) {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
           ⟨ g , q ⟩ ⊩ Sumₛ φ ψ → ⟨ g , q ⟩ ⊩ Sumₛ ψ φ
Sum-comm φ ψ {Δ} g q m = go (Sum-elim φ ψ g q m)
  where
  go : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
         (⟨ g ∘ cover c , r ⟩ ⊩ φ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ ψ) →
       ⟨ g , q ⟩ ⊩ Sumₛ ψ φ
  go (c , r , l , k) = ⊩-local {a = ⟨ g , q ⟩} {φ = Sumₛ ψ φ} c
    (⊩-resp-≈ {φ = Sumₛ ψ φ} (⟺ ⟨⟩∘)
      (Sum-intro′ ψ φ (g ∘ cover c) k l (cancelʳ (q ∘ cover c) r)))

Sum-cong : ∀ {Γ} {φ ψ φ′ ψ′ : Sub (Γ ×ᶜ Qᶜ)} →
           (∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ g , s ⟩ ⊩ φ′) →
           (∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ ψ ⇔ ⟨ g , s ⟩ ⊩ ψ′) →
           ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ ψ ⇔ ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
Sum-cong {φ = φ} {ψ} {φ′} {ψ′} eφ eψ g s =
  mk⇔ (λ m → ⊩-resp-≈ {φ = Sumₛ φ′ ψ′} (⟨⟩-cong₂ identityˡ refl) (to (sh g s) m))
      (λ m → from (sh g s) (⊩-resp-≈ {φ = Sumₛ φ′ ψ′} (⟨⟩-cong₂ (⟺ identityˡ) refl) m))
  where
  idl : ∀ {χ : Sub (_ ×ᶜ Qᶜ)} {D} (g : D ⇒ _) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ χ ⇔ ⟨ id ∘ g , s ⟩ ⊩ χ
  idl {χ} g s = mk⇔ (⊩-resp-≈ {φ = χ} (⟨⟩-cong₂ (⟺ identityˡ) refl)) (⊩-resp-≈ {φ = χ} (⟨⟩-cong₂ identityˡ refl))
  sh : ∀ {D} (g : D ⇒ _) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ ψ ⇔ ⟨ id ∘ g , s ⟩ ⊩ Sumₛ φ′ ψ′
  sh = Sum-shift id (λ g s → mk⇔ (λ m → to (idl {χ = φ′} g s) (to (eφ g s) m)) (λ m → from (eφ g s) (from (idl {χ = φ′} g s) m)))
                    (λ g s → mk⇔ (λ m → to (idl {χ = ψ′} g s) (to (eψ g s) m)) (λ m → from (eψ g s) (from (idl {χ = ψ′} g s) m)))
