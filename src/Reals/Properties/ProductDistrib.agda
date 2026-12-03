{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Distributivity of the product of cuts over the sum (M7), as the two
-- inclusions L(xy + xz) ⊆ L(x(y + z)) and U(xy + xz) ⊆ U(x(y + z)).
--
-- Given r below the corners of (a₁, b₁) × (c₁, d₁) and s below those
-- of (a₂, b₂) × (c₂, d₂), pick A ∈ L x above a₁, a₂ and B ∈ U x below
-- b₁, b₂. By convexity r < A c₁ (A between a₁ and b₁), s < A c₂, and
-- so on, so r + s lies below the corners of (A, B) × (c₁+c₂, d₁+d₂).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.ProductDistrib
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
import Reals.RingSolver as RingSolver
open import Reals.Properties.Sum regular extensive pnno isRationals using (Sumₛ; Sum-elim; Sum-intro′)
open import Reals.Properties.Product regular extensive pnno isRationals
  using (Box; box; Below; Above; MulLₛ; MulUₛ; module Lower; module Upper)
open import Reals.Properties.ProductCut regular extensive pnno isRationals
  using (Box-later; Below-later; Above-later)
open import Reals.Properties.CutIncl regular extensive pnno isRationals using (_⊆_)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  module RS (Γ : Obj) = RingSolver (ℚ.homRing Γ)
  Qf = Ordered.orderedField isRationals
  Qᶜ = ℚ.Carrier

open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (convex-lo; convex-hi; add-<)

private
  sum∘ : ∀ {X Y} {r s p : X ⇒ Qᶜ} (k : Y ⇒ X) → r ℚ.+ s ≈ p → r ∘ k ℚ.+ s ∘ k ≈ p ∘ k
  sum∘ {r = r} {s} k eq = ⟺ (ℚ.∘-+ r s k) ○ (eq ⟩∘⟨refl)

  -- proving a forcing statement locally
  lift : ∀ {D X} {χ : Sub X} {w : D ⇒ X} (c : Cover D) → (w ∘ cover c) ⊩ χ → w ⊩ χ
  lift {χ = χ} {w} c m = ⊩-local {a = w} {φ = χ} c m

------------------------------------------------------------------------
-- An element of L above two given ones, and of U below two given ones,
-- locally (in continuation-passing style).

module Inner {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where

  aboveL : ∀ {D X} {χ : Sub X} {w : D ⇒ X} (h : D ⇒ Γ) {a a′ : D ⇒ Qᶜ} →
           ⟨ h , a ⟩ ⊩ L → ⟨ h , a′ ⟩ ⊩ L →
           (∀ {E} (k : E ⇒ D) (A : E ⇒ Qᶜ) → ⟨ h ∘ k , A ⟩ ⊩ L → a ∘ k ℚo.< A → a′ ∘ k ℚo.< A → (w ∘ k) ⊩ χ) →
           w ⊩ χ
  aboveL {D} {χ = χ} {w} h {a} {a′} la la′ κ = go₁ (to (roundedL ic h a) la)
    where
    go₁ : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (a ∘ cover c ℚo.< r × ⟨ h ∘ cover c , r ⟩ ⊩ L) → w ⊩ χ
    go₁ (c , r , a<r , rL) = lift {χ = χ} c (go₂ (ℚo.<-cotrans a<r (a′ ∘ C)))
      where
      C : Γ′ c ⇒ D
      C = cover c
      go₂ : Σ[ b ∈ BinaryCover (Γ′ c) ] ((a ∘ C) ∘ e₁ b ℚo.< (a′ ∘ C) ∘ e₁ b × (a′ ∘ C) ∘ e₂ b ℚo.< r ∘ e₂ b) →
            (w ∘ C) ⊩ χ
      go₂ (b , lt₁ , lt₂) = ⊩-local′ {φ = χ} (BinaryCover.covers b)
        (⊩-[] {φ = χ} (⊩-resp-≈ {φ = χ} sym-assoc br₁) (⊩-resp-≈ {φ = χ} sym-assoc br₂))
        where
        E₁ = e₁ b
        E₂ = e₂ b
        br₂ : (w ∘ (C ∘ E₂)) ⊩ χ
        br₂ = κ (C ∘ E₂) (r ∘ E₂) (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ assoc refl) (Cuts.⊩-later {φ = L} E₂ rL))
                (ℚo.<-resp-≈ assoc refl (ℚo.<-stable E₂ a<r)) (ℚo.<-resp-≈ assoc refl lt₂)
        go₃ : Σ[ c′ ∈ Cover (BinaryCover.Γ₁ b) ] Σ[ A ∈ _ ⇒ Qᶜ ]
                (((a′ ∘ C) ∘ E₁) ∘ cover c′ ℚo.< A × ⟨ ((h ∘ C) ∘ E₁) ∘ cover c′ , A ⟩ ⊩ L) →
              (w ∘ (C ∘ E₁)) ⊩ χ
        go₃ (c′ , A , a′<A , AL) = lift {χ = χ} c′ (⊩-resp-≈ {φ = χ} A3
          (κ ((C ∘ E₁) ∘ K) A (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ (⟺ A3′) refl) AL)
             (ℚo.<-resp-≈ (⟺ A3′) refl (ℚo.<-trans (ℚo.<-stable K lt₁) a′<A))
             (ℚo.<-resp-≈ (⟺ A3′) refl a′<A)))
          where
          K = cover c′
          A3 : w ∘ ((C ∘ E₁) ∘ K) ≈ (w ∘ (C ∘ E₁)) ∘ K
          A3 = sym-assoc
          A3′ : ∀ {Y} {y : D ⇒ Y} → y ∘ ((C ∘ E₁) ∘ K) ≈ ((y ∘ C) ∘ E₁) ∘ K
          A3′ = sym-assoc ○ (sym-assoc ⟩∘⟨refl)
        br₁ : (w ∘ (C ∘ E₁)) ⊩ χ
        br₁ = go₃ (to (roundedL ic ((h ∘ C) ∘ E₁) ((a′ ∘ C) ∘ E₁))
                     (Cuts.⊩-later {φ = L} E₁ (Cuts.⊩-later {φ = L} C la′)))

  belowU : ∀ {D X} {χ : Sub X} {w : D ⇒ X} (h : D ⇒ Γ) {b b′ : D ⇒ Qᶜ} →
           ⟨ h , b ⟩ ⊩ U → ⟨ h , b′ ⟩ ⊩ U →
           (∀ {E} (k : E ⇒ D) (B : E ⇒ Qᶜ) → ⟨ h ∘ k , B ⟩ ⊩ U → B ℚo.< b ∘ k → B ℚo.< b′ ∘ k → (w ∘ k) ⊩ χ) →
           w ⊩ χ
  belowU {D} {χ = χ} {w} h {b} {b′} ub ub′ κ = go₁ (to (roundedU ic h b) ub)
    where
    go₁ : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< b ∘ cover c × ⟨ h ∘ cover c , r ⟩ ⊩ U) → w ⊩ χ
    go₁ (c , r , r<b , rU) = lift {χ = χ} c (go₂ (ℚo.<-cotrans r<b (b′ ∘ C)))
      where
      C : Γ′ c ⇒ D
      C = cover c
      go₂ : Σ[ bc ∈ BinaryCover (Γ′ c) ] (r ∘ e₁ bc ℚo.< (b′ ∘ C) ∘ e₁ bc × (b′ ∘ C) ∘ e₂ bc ℚo.< (b ∘ C) ∘ e₂ bc) →
            (w ∘ C) ⊩ χ
      go₂ (bc , lt₁ , lt₂) = ⊩-local′ {φ = χ} (BinaryCover.covers bc)
        (⊩-[] {φ = χ} (⊩-resp-≈ {φ = χ} sym-assoc br₁) (⊩-resp-≈ {φ = χ} sym-assoc br₂))
        where
        E₁ = e₁ bc
        E₂ = e₂ bc
        br₁ : (w ∘ (C ∘ E₁)) ⊩ χ
        br₁ = κ (C ∘ E₁) (r ∘ E₁) (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ assoc refl) (Cuts.⊩-later {φ = U} E₁ rU))
                (ℚo.<-resp-≈ refl assoc (ℚo.<-stable E₁ r<b)) (ℚo.<-resp-≈ refl assoc lt₁)
        go₃ : Σ[ c′ ∈ Cover (BinaryCover.Γ₂ bc) ] Σ[ B ∈ _ ⇒ Qᶜ ]
                (B ℚo.< ((b′ ∘ C) ∘ E₂) ∘ cover c′ × ⟨ ((h ∘ C) ∘ E₂) ∘ cover c′ , B ⟩ ⊩ U) →
              (w ∘ (C ∘ E₂)) ⊩ χ
        go₃ (c′ , B , B<b′ , BU) = lift {χ = χ} c′ (⊩-resp-≈ {φ = χ} sym-assoc
          (κ ((C ∘ E₂) ∘ K) B (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ (⟺ A3′) refl) BU)
             (ℚo.<-resp-≈ refl (⟺ A3′) (ℚo.<-trans B<b′ (ℚo.<-stable K lt₂)))
             (ℚo.<-resp-≈ refl (⟺ A3′) B<b′)))
          where
          K = cover c′
          A3′ : ∀ {Y} {y : D ⇒ Y} → y ∘ ((C ∘ E₂) ∘ K) ≈ ((y ∘ C) ∘ E₂) ∘ K
          A3′ = sym-assoc ○ (sym-assoc ⟩∘⟨refl)
        br₂ : (w ∘ (C ∘ E₂)) ⊩ χ
        br₂ = go₃ (to (roundedU ic ((h ∘ C) ∘ E₂) ((b′ ∘ C) ∘ E₂))
                     (Cuts.⊩-later {φ = U} E₂ (Cuts.⊩-later {φ = U} C ub′)))

------------------------------------------------------------------------
-- Distributivity

module _ {Γ} {L₁ U₁ L₂ U₂ L₃ U₃ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) (ic₃ : S.IsCut isRationals L₃ U₃) where

  private
    module I = Inner ic₁
    SL SU : Sub (Γ ×ᶜ Qᶜ)
    SL = Sumₛ L₂ L₃
    SU = Sumₛ U₂ U₃
    ML MU ML₂ ML₃ MU₂ MU₃ : Sub (Γ ×ᶜ Qᶜ)
    ML = MulLₛ L₁ U₁ SL SU
    MU = MulUₛ L₁ U₁ SL SU
    ML₂ = MulLₛ L₁ U₁ L₂ U₂
    ML₃ = MulLₛ L₁ U₁ L₃ U₃
    MU₂ = MulUₛ L₁ U₁ L₂ U₂
    MU₃ = MulUₛ L₁ U₁ L₃ U₃
    B₂x B₃x : ∀ {D} → D ⇒ Γ → Set _
    B₂x = Box L₁ U₁ L₂ U₂
    B₃x = Box L₁ U₁ L₃ U₃

    -- the joined box, at one stage
    coreL : ∀ {E} (h : E ⇒ Γ) {r s p : E ⇒ Qᶜ} (P : B₂x h) (Q : B₃x h) → Below r P → Below s Q →
            r ℚ.+ s ≈ p → (A B : E ⇒ Qᶜ) → ⟨ h , A ⟩ ⊩ L₁ → ⟨ h , B ⟩ ⊩ U₁ →
            Box.a P ℚo.< A → Box.a Q ℚo.< A → B ℚo.< Box.b P → B ℚo.< Box.b Q → ⟨ h , p ⟩ ⊩ ML
    coreL {E} h {r} {s} (box a₁ b₁ c₁ d₁ a₁∈ b₁∈ c₁∈ d₁∈) (box a₂ b₂ c₂ d₂ a₂∈ b₂∈ c₂∈ d₂∈)
          ((p₁ , p₂) , (p₃ , p₄)) ((q₁ , q₂) , (q₃ , q₄)) eq A B A∈ B∈ a₁A a₂A Bb₁ Bb₂ =
      ⊩-resp-≈ {φ = ML} (⟨⟩-cong₂ refl eq)
        (Lower.Mul-intro L₁ U₁ SL SU h (r ℚ.+ s)
          (box A B (c₁ ℚ.+ c₂) (d₁ ℚ.+ d₂) A∈ B∈
               (Sum-intro′ L₂ L₃ h c₁∈ c₂∈ refl) (Sum-intro′ U₂ U₃ h d₁∈ d₂∈ refl))
          ((k A a₁A Ab₁ a₂A Ab₂ p₁ p₃ q₁ q₃ , k A a₁A Ab₁ a₂A Ab₂ p₂ p₄ q₂ q₄)
          , (k B a₁B Bb₁ a₂B Bb₂ p₁ p₃ q₁ q₃ , k B a₁B Bb₁ a₂B Bb₂ p₂ p₄ q₂ q₄)))
      where
      Ab₁ : A ℚo.< b₁
      Ab₁ = Cuts.L<U ic₁ h A∈ b₁∈
      Ab₂ : A ℚo.< b₂
      Ab₂ = Cuts.L<U ic₁ h A∈ b₂∈
      a₁B : a₁ ℚo.< B
      a₁B = Cuts.L<U ic₁ h a₁∈ B∈
      a₂B : a₂ ℚo.< B
      a₂B = Cuts.L<U ic₁ h a₂∈ B∈
      k : ∀ (X : E ⇒ Qᶜ) → a₁ ℚo.< X → X ℚo.< b₁ → a₂ ℚo.< X → X ℚo.< b₂ →
          ∀ {y₁ y₂ : E ⇒ Qᶜ} → r ℚo.< a₁ ℚ.· y₁ → r ℚo.< b₁ ℚ.· y₁ → s ℚo.< a₂ ℚ.· y₂ → s ℚo.< b₂ ℚ.· y₂ →
          r ℚ.+ s ℚo.< X ℚ.· (y₁ ℚ.+ y₂)
      k X l₁ u₁ l₂ u₂ {y₁} {y₂} m₁ m₂ m₃ m₄ =
        ℚo.<-resp-≈ refl (QH.sym E (QH.distribˡ E X y₁ y₂))
          (add-< (convex-lo l₁ u₁ m₁ m₂) (convex-lo l₂ u₂ m₃ m₄))

    coreU : ∀ {E} (h : E ⇒ Γ) {r s p : E ⇒ Qᶜ} (P : B₂x h) (Q : B₃x h) → Above r P → Above s Q →
            r ℚ.+ s ≈ p → (A B : E ⇒ Qᶜ) → ⟨ h , A ⟩ ⊩ L₁ → ⟨ h , B ⟩ ⊩ U₁ →
            Box.a P ℚo.< A → Box.a Q ℚo.< A → B ℚo.< Box.b P → B ℚo.< Box.b Q → ⟨ h , p ⟩ ⊩ MU
    coreU {E} h {r} {s} (box a₁ b₁ c₁ d₁ a₁∈ b₁∈ c₁∈ d₁∈) (box a₂ b₂ c₂ d₂ a₂∈ b₂∈ c₂∈ d₂∈)
          ((p₁ , p₂) , (p₃ , p₄)) ((q₁ , q₂) , (q₃ , q₄)) eq A B A∈ B∈ a₁A a₂A Bb₁ Bb₂ =
      ⊩-resp-≈ {φ = MU} (⟨⟩-cong₂ refl eq)
        (Upper.Mul-intro L₁ U₁ SL SU h (r ℚ.+ s)
          (box A B (c₁ ℚ.+ c₂) (d₁ ℚ.+ d₂) A∈ B∈
               (Sum-intro′ L₂ L₃ h c₁∈ c₂∈ refl) (Sum-intro′ U₂ U₃ h d₁∈ d₂∈ refl))
          ((k A a₁A Ab₁ a₂A Ab₂ p₁ p₃ q₁ q₃ , k A a₁A Ab₁ a₂A Ab₂ p₂ p₄ q₂ q₄)
          , (k B a₁B Bb₁ a₂B Bb₂ p₁ p₃ q₁ q₃ , k B a₁B Bb₁ a₂B Bb₂ p₂ p₄ q₂ q₄)))
      where
      Ab₁ : A ℚo.< b₁
      Ab₁ = Cuts.L<U ic₁ h A∈ b₁∈
      Ab₂ : A ℚo.< b₂
      Ab₂ = Cuts.L<U ic₁ h A∈ b₂∈
      a₁B : a₁ ℚo.< B
      a₁B = Cuts.L<U ic₁ h a₁∈ B∈
      a₂B : a₂ ℚo.< B
      a₂B = Cuts.L<U ic₁ h a₂∈ B∈
      k : ∀ (X : E ⇒ Qᶜ) → a₁ ℚo.< X → X ℚo.< b₁ → a₂ ℚo.< X → X ℚo.< b₂ →
          ∀ {y₁ y₂ : E ⇒ Qᶜ} → a₁ ℚ.· y₁ ℚo.< r → b₁ ℚ.· y₁ ℚo.< r → a₂ ℚ.· y₂ ℚo.< s → b₂ ℚ.· y₂ ℚo.< s →
          X ℚ.· (y₁ ℚ.+ y₂) ℚo.< r ℚ.+ s
      k X l₁ u₁ l₂ u₂ {y₁} {y₂} m₁ m₂ m₃ m₄ =
        ℚo.<-resp-≈ (QH.sym E (QH.distribˡ E X y₁ y₂)) refl
          (add-< (convex-hi l₁ u₁ m₁ m₂) (convex-hi l₂ u₂ m₃ m₄))

    split : ∀ {D} (q r : D ⇒ Qᶜ) → r ℚ.+ (q ℚ.- r) ≈ q
    split {D} q r = solve 2 (λ Q R → R :+ (Q :- R) := Q) refl q r
      where open RS D

  distL : Sumₛ ML₂ ML₃ ⊆ ML
  distL {D} g q m = go₀ (Sum-elim ML₂ ML₃ g q m)
    where
    go₀ : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ ML₂ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ ML₃) →
          ⟨ g , q ⟩ ⊩ ML
    go₀ (c₀ , r , rM , sM) = lift {χ = ML} c₀ (⊩-resp-≈ {φ = ML} (⟺ ⟨⟩∘) (go₁ (Lower.Mul-elim L₁ U₁ L₂ U₂ (g ∘ C₀) r rM)))
      where
      C₀ : Γ′ c₀ ⇒ D
      C₀ = cover c₀
      s : Γ′ c₀ ⇒ Qᶜ
      s = q ∘ C₀ ℚ.- r
      go₁ : Σ[ c ∈ Cover (Γ′ c₀) ] Σ[ P ∈ B₂x ((g ∘ C₀) ∘ cover c) ] Below (r ∘ cover c) P →
            ⟨ g ∘ C₀ , q ∘ C₀ ⟩ ⊩ ML
      go₁ (c₁ , box a₁ b₁ x₁ d₁ a₁∈ b₁∈ x₁∈ d₁∈ , bl₁) =
        lift {χ = ML} c₁ (⊩-resp-≈ {φ = ML} (⟺ ⟨⟩∘)
          (go₂ (Lower.Mul-elim L₁ U₁ L₃ U₃ ((g ∘ C₀) ∘ C₁) (s ∘ C₁) (Cuts.⊩-later {φ = ML₃} C₁ sM))))
        where
        C₁ = cover c₁
        P₀ : B₂x ((g ∘ C₀) ∘ C₁)
        P₀ = box a₁ b₁ x₁ d₁ a₁∈ b₁∈ x₁∈ d₁∈
        go₂ : Σ[ c ∈ Cover (Γ′ c₁) ] Σ[ Q ∈ B₃x (((g ∘ C₀) ∘ C₁) ∘ cover c) ] Below ((s ∘ C₁) ∘ cover c) Q →
              ⟨ (g ∘ C₀) ∘ C₁ , (q ∘ C₀) ∘ C₁ ⟩ ⊩ ML
        go₂ (c₂ , box a₂ b₂ x₂ d₂ a₂∈ b₂∈ x₂∈ d₂∈ , bl₂) =
          lift {χ = ML} c₂ (⊩-resp-≈ {φ = ML} (⟺ ⟨⟩∘)
            (I.aboveL {χ = ML} {w = ⟨ h , p ⟩} h (Cuts.⊩-later {φ = L₁} C₂ a₁∈) a₂∈ κA))
          where
          C₂ = cover c₂
          h = ((g ∘ C₀) ∘ C₁) ∘ C₂
          p = ((q ∘ C₀) ∘ C₁) ∘ C₂
          P₁ = Box-later ic₁ ic₂ C₂ P₀
          Q₁ : B₃x h
          Q₁ = box a₂ b₂ x₂ d₂ a₂∈ b₂∈ x₂∈ d₂∈
          κA : ∀ {E} (k : E ⇒ _) (A : E ⇒ Qᶜ) → ⟨ h ∘ k , A ⟩ ⊩ L₁ → (a₁ ∘ C₂) ∘ k ℚo.< A → a₂ ∘ k ℚo.< A →
               (⟨ h , p ⟩ ∘ k) ⊩ ML
          κA k A A∈ a₁A a₂A = I.belowU {χ = ML} {w = ⟨ h , p ⟩ ∘ k} (h ∘ k)
            (Cuts.⊩-later {φ = U₁} k (Cuts.⊩-later {φ = U₁} C₂ b₁∈)) (Cuts.⊩-later {φ = U₁} k b₂∈) κB
            where
            κB : ∀ {E′} (k′ : E′ ⇒ _) (B : E′ ⇒ Qᶜ) → ⟨ (h ∘ k) ∘ k′ , B ⟩ ⊩ U₁ →
                 B ℚo.< ((b₁ ∘ C₂) ∘ k) ∘ k′ → B ℚo.< (b₂ ∘ k) ∘ k′ → ((⟨ h , p ⟩ ∘ k) ∘ k′) ⊩ ML
            κB k′ B B∈ Bb₁ Bb₂ = ⊩-resp-≈ {φ = ML} (⟺ ⟨⟩∘ ○ (⟺ ⟨⟩∘ ⟩∘⟨refl))
              (coreL ((h ∘ k) ∘ k′) (Box-later ic₁ ic₂ k′ (Box-later ic₁ ic₂ k P₁))
                     (Box-later ic₁ ic₃ k′ (Box-later ic₁ ic₃ k Q₁))
                     (Below-later ic₁ ic₂ k′ (Box-later ic₁ ic₂ k P₁) (Below-later ic₁ ic₂ k P₁ (Below-later ic₁ ic₂ C₂ P₀ bl₁)))
                     (Below-later ic₁ ic₃ k′ (Box-later ic₁ ic₃ k Q₁) (Below-later ic₁ ic₃ k Q₁ bl₂))
                     (sum∘ k′ (sum∘ k (sum∘ C₂ (sum∘ C₁ (split (q ∘ C₀) r)))))
                     (A ∘ k′) B (Cuts.⊩-later {φ = L₁} k′ A∈) B∈
                     (ℚo.<-stable k′ a₁A) (ℚo.<-stable k′ a₂A) Bb₁ Bb₂)

  distU : Sumₛ MU₂ MU₃ ⊆ MU
  distU {D} g q m = go₀ (Sum-elim MU₂ MU₃ g q m)
    where
    go₀ : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ MU₂ × ⟨ g ∘ cover c , q ∘ cover c ℚ.- r ⟩ ⊩ MU₃) →
          ⟨ g , q ⟩ ⊩ MU
    go₀ (c₀ , r , rM , sM) = lift {χ = MU} c₀ (⊩-resp-≈ {φ = MU} (⟺ ⟨⟩∘) (go₁ (Upper.Mul-elim L₁ U₁ L₂ U₂ (g ∘ C₀) r rM)))
      where
      C₀ : Γ′ c₀ ⇒ D
      C₀ = cover c₀
      s : Γ′ c₀ ⇒ Qᶜ
      s = q ∘ C₀ ℚ.- r
      go₁ : Σ[ c ∈ Cover (Γ′ c₀) ] Σ[ P ∈ B₂x ((g ∘ C₀) ∘ cover c) ] Above (r ∘ cover c) P →
            ⟨ g ∘ C₀ , q ∘ C₀ ⟩ ⊩ MU
      go₁ (c₁ , box a₁ b₁ x₁ d₁ a₁∈ b₁∈ x₁∈ d₁∈ , bl₁) =
        lift {χ = MU} c₁ (⊩-resp-≈ {φ = MU} (⟺ ⟨⟩∘)
          (go₂ (Upper.Mul-elim L₁ U₁ L₃ U₃ ((g ∘ C₀) ∘ C₁) (s ∘ C₁) (Cuts.⊩-later {φ = MU₃} C₁ sM))))
        where
        C₁ = cover c₁
        P₀ : B₂x ((g ∘ C₀) ∘ C₁)
        P₀ = box a₁ b₁ x₁ d₁ a₁∈ b₁∈ x₁∈ d₁∈
        go₂ : Σ[ c ∈ Cover (Γ′ c₁) ] Σ[ Q ∈ B₃x (((g ∘ C₀) ∘ C₁) ∘ cover c) ] Above ((s ∘ C₁) ∘ cover c) Q →
              ⟨ (g ∘ C₀) ∘ C₁ , (q ∘ C₀) ∘ C₁ ⟩ ⊩ MU
        go₂ (c₂ , box a₂ b₂ x₂ d₂ a₂∈ b₂∈ x₂∈ d₂∈ , bl₂) =
          lift {χ = MU} c₂ (⊩-resp-≈ {φ = MU} (⟺ ⟨⟩∘)
            (I.aboveL {χ = MU} {w = ⟨ h , p ⟩} h (Cuts.⊩-later {φ = L₁} C₂ a₁∈) a₂∈ κA))
          where
          C₂ = cover c₂
          h = ((g ∘ C₀) ∘ C₁) ∘ C₂
          p = ((q ∘ C₀) ∘ C₁) ∘ C₂
          P₁ = Box-later ic₁ ic₂ C₂ P₀
          Q₁ : B₃x h
          Q₁ = box a₂ b₂ x₂ d₂ a₂∈ b₂∈ x₂∈ d₂∈
          κA : ∀ {E} (k : E ⇒ _) (A : E ⇒ Qᶜ) → ⟨ h ∘ k , A ⟩ ⊩ L₁ → (a₁ ∘ C₂) ∘ k ℚo.< A → a₂ ∘ k ℚo.< A →
               (⟨ h , p ⟩ ∘ k) ⊩ MU
          κA k A A∈ a₁A a₂A = I.belowU {χ = MU} {w = ⟨ h , p ⟩ ∘ k} (h ∘ k)
            (Cuts.⊩-later {φ = U₁} k (Cuts.⊩-later {φ = U₁} C₂ b₁∈)) (Cuts.⊩-later {φ = U₁} k b₂∈) κB
            where
            κB : ∀ {E′} (k′ : E′ ⇒ _) (B : E′ ⇒ Qᶜ) → ⟨ (h ∘ k) ∘ k′ , B ⟩ ⊩ U₁ →
                 B ℚo.< ((b₁ ∘ C₂) ∘ k) ∘ k′ → B ℚo.< (b₂ ∘ k) ∘ k′ → ((⟨ h , p ⟩ ∘ k) ∘ k′) ⊩ MU
            κB k′ B B∈ Bb₁ Bb₂ = ⊩-resp-≈ {φ = MU} (⟺ ⟨⟩∘ ○ (⟺ ⟨⟩∘ ⟩∘⟨refl))
              (coreU ((h ∘ k) ∘ k′) (Box-later ic₁ ic₂ k′ (Box-later ic₁ ic₂ k P₁))
                     (Box-later ic₁ ic₃ k′ (Box-later ic₁ ic₃ k Q₁))
                     (Above-later ic₁ ic₂ k′ (Box-later ic₁ ic₂ k P₁) (Above-later ic₁ ic₂ k P₁ (Above-later ic₁ ic₂ C₂ P₀ bl₁)))
                     (Above-later ic₁ ic₃ k′ (Box-later ic₁ ic₃ k Q₁) (Above-later ic₁ ic₃ k Q₁ bl₂))
                     (sum∘ k′ (sum∘ k (sum∘ C₂ (sum∘ C₁ (split (q ∘ C₀) r)))))
                     (A ∘ k′) B (Cuts.⊩-later {φ = L₁} k′ A∈) B∈
                     (ℚo.<-stable k′ a₁A) (ℚo.<-stable k′ a₂A) Bb₁ Bb₂)
