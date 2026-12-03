{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is located, hence a cut (M7).
--
-- Given q < r: take a box (a₀, b₀, c₀, d₀) to bound x and y, a margin
-- δ with q + δ < r − δ, and ε so small that a box of width ε around
-- (x, y) moves a·c by less than δ. Locate x and y within ε as
-- a < x < a + ε and c < y < c + ε; then either q + δ < ac, and q is
-- below every corner, or ac < r − δ, and r is above every corner.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.ProductLocated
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
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Locate regular extensive pnno isRationals using (Gap-elim; locate)
open import Reals.Properties.Product regular extensive pnno isRationals
  using (Box; box; MulLₛ; MulUₛ; module Lower; module Upper)
open import Reals.Properties.ProductCut regular extensive pnno isRationals
  using (box-at; inhabited-×; inhabited-×U; roundedL-×; roundedU-×; disjoint-×)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qf = Ordered.orderedField isRationals
  Qᶜ = ℚ.Carrier

open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (ub₂; margin; small-step; squeeze; near-lo; near-hi; pos-sum)

private
  -- moving ring expressions along a morphism
  ∘-sub : ∀ {X Y} (x y : X ⇒ Qᶜ) (k : Y ⇒ X) → (x ℚ.- y) ∘ k ≈ x ∘ k ℚ.- y ∘ k
  ∘-sub {Y = Y} x y k = ℚ.∘-+ x (ℚ.- y) k ○ QH.+-congˡ Y (ℚ.∘-- y k)

  ∘-1- : ∀ {X Y} (x : X ⇒ Qᶜ) (k : Y ⇒ X) → (ℚ.1# ℚ.- x) ∘ k ≈ ℚ.1# ℚ.- x ∘ k
  ∘-1- {Y = Y} x k = ∘-sub ℚ.1# x k ○ QH.+-congʳ Y (ℚ.∘-1 k)

  ∘-M : ∀ {X Y} (ε A B : X ⇒ Qᶜ) (k : Y ⇒ X) →
        (ε ℚ.· ((A ℚ.+ B) ℚ.+ ℚ.1#)) ∘ k ≈ (ε ∘ k) ℚ.· ((A ∘ k ℚ.+ B ∘ k) ℚ.+ ℚ.1#)
  ∘-M {Y = Y} ε A B k = ℚ.∘-· ε _ k ○ QH.*-congˡ Y (ℚ.∘-+ _ ℚ.1# k ○ QH.+-cong Y (ℚ.∘-+ A B k) (ℚ.∘-1 k))

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where

  private
    module Lo = Lower L₁ U₁ L₂ U₂
    module Up = Upper L₁ U₁ L₂ U₂
    ML MU : Sub (Γ ×ᶜ Qᶜ)
    ML = MulLₛ L₁ U₁ L₂ U₂
    MU = MulUₛ L₁ U₁ L₂ U₂
    Bx : ∀ {D} → D ⇒ Γ → Set _
    Bx = Box L₁ U₁ L₂ U₂

    Loc : ∀ {D} → D ⇒ Γ → D ⇒ Qᶜ → D ⇒ Qᶜ → Set _
    Loc {D} g q r = Σ[ bc ∈ BinaryCover D ] (⟨ g ∘ e₁ bc , q ∘ e₁ bc ⟩ ⊩ ML × ⟨ g ∘ e₂ bc , r ∘ e₂ bc ⟩ ⊩ MU)

    lift : ∀ {D} {g : D ⇒ Γ} {q r : D ⇒ Qᶜ} (c : Cover D) →
           Loc (g ∘ cover c) (q ∘ cover c) (r ∘ cover c) → Loc g q r
    lift c (bc , l , u) =
        c Cuts.⊙ᵇ bc
      , ⊩-resp-≈ {φ = ML} (⟨⟩-cong₂ assoc assoc) l
      , ⊩-resp-≈ {φ = MU} (⟨⟩-cong₂ assoc assoc) u

    -- The last step, with everything at one stage.
    finish : ∀ {E} (h : E ⇒ Γ) {q r Ka Kc δ ε a₀ b₀ c₀ d₀ a c : E ⇒ Qᶜ} →
             ⟨ h , a₀ ⟩ ⊩ L₁ → ⟨ h , b₀ ⟩ ⊩ U₁ → ⟨ h , c₀ ⟩ ⊩ L₂ → ⟨ h , d₀ ⟩ ⊩ U₂ →
             ℚ.0# ℚo.< Ka → ℚ.0# ℚo.< Kc →
             b₀ ℚo.< Ka → ℚ.1# ℚ.- a₀ ℚo.< Ka → d₀ ℚo.< Kc → ℚ.1# ℚ.- c₀ ℚo.< Kc →
             ℚ.0# ℚo.< ε → ε ℚo.< ℚ.1# → ε ℚ.· ((Ka ℚ.+ Kc) ℚ.+ ℚ.1#) ℚo.< δ →
             q ℚ.+ δ ℚo.< r ℚ.- δ →
             ⟨ h , a ⟩ ⊩ L₁ → ⟨ h , a ℚ.+ ε ⟩ ⊩ U₁ → ⟨ h , c ⟩ ⊩ L₂ → ⟨ h , c ℚ.+ ε ⟩ ⊩ U₂ →
             Loc h q r
    finish {E} h {q} {r} {Ka} {Kc} {δ} {ε} {a₀} {b₀} {c₀} {d₀} {a} {c}
           a₀∈ b₀∈ c₀∈ d₀∈ 0<Ka 0<Kc bK aK dK cK 0<ε ε<1 gap qr a∈ aε∈ c∈ cε∈ =
      go (ℚo.<-cotrans qr (a ℚ.· c))
      where
      sa : ℚ.0# ℚo.< Ka ℚ.- a × ℚ.0# ℚo.< a ℚ.+ Ka
      sa = squeeze (Cuts.L<U ic₁ h a∈ b₀∈) (Cuts.L<U ic₁ h a₀∈ aε∈) ε<1 bK aK
      sc : ℚ.0# ℚo.< Kc ℚ.- c × ℚ.0# ℚo.< c ℚ.+ Kc
      sc = squeeze (Cuts.L<U ic₂ h c∈ d₀∈) (Cuts.L<U ic₂ h c₀∈ cε∈) ε<1 dK cK

      later+ : ∀ {X} {φ : Sub (Γ ×ᶜ Qᶜ)} {x : E ⇒ Qᶜ} (k : X ⇒ E) →
               ⟨ h , x ℚ.+ ε ⟩ ⊩ φ → ⟨ h ∘ k , x ∘ k ℚ.+ ε ∘ k ⟩ ⊩ φ
      later+ {φ = φ} {x} k m = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ refl (ℚ.∘-+ x ε k)) (Cuts.⊩-later {φ = φ} k m)

      Bat : ∀ {X} (k : X ⇒ E) → Bx (h ∘ k)
      Bat k = box (a ∘ k) (a ∘ k ℚ.+ ε ∘ k) (c ∘ k) (c ∘ k ℚ.+ ε ∘ k)
                  (Cuts.⊩-later {φ = L₁} k a∈) (later+ {φ = U₁} k aε∈)
                  (Cuts.⊩-later {φ = L₂} k c∈) (later+ {φ = U₂} k cε∈)

      go : Σ[ bc ∈ BinaryCover E ]
             ((q ℚ.+ δ) ∘ e₁ bc ℚo.< (a ℚ.· c) ∘ e₁ bc × (a ℚ.· c) ∘ e₂ bc ℚo.< (r ℚ.- δ) ∘ e₂ bc) →
           Loc h q r
      go (bc , lo , hi) =
          bc
        , Lo.Mul-intro (h ∘ e₁ bc) (q ∘ e₁ bc) (Bat (e₁ bc))
            (near-lo 0<Ka 0<Kc (sa .Data.Product.Base.proj₁) (sa .Data.Product.Base.proj₂)
                     (sc .Data.Product.Base.proj₁) (sc .Data.Product.Base.proj₂) 0<ε ε<1 gap (e₁ bc)
              (ℚo.<-resp-≈ (ℚ.∘-+ q δ (e₁ bc)) (ℚ.∘-· a c (e₁ bc)) lo))
        , Up.Mul-intro (h ∘ e₂ bc) (r ∘ e₂ bc) (Bat (e₂ bc))
            (near-hi 0<Ka 0<Kc (sa .Data.Product.Base.proj₁) (sa .Data.Product.Base.proj₂)
                     (sc .Data.Product.Base.proj₁) (sc .Data.Product.Base.proj₂) 0<ε ε<1 gap (e₂ bc)
              (ℚo.<-resp-≈ (ℚ.∘-· a c (e₂ bc)) (∘-sub r δ (e₂ bc)) hi))

  located-× : ∀ {D} (g : D ⇒ Γ) {q r : D ⇒ Qᶜ} → q ℚo.< r →
              Σ[ bc ∈ BinaryCover D ] (⟨ g ∘ e₁ bc , q ∘ e₁ bc ⟩ ⊩ ML × ⟨ g ∘ e₂ bc , r ∘ e₂ bc ⟩ ⊩ MU)
  located-× {D} g {q} {r} q<r = step₀ (box-at ic₁ ic₂ g)
    where
    step₀ : Σ[ c ∈ Cover D ] Bx (g ∘ cover c) → Loc g q r
    step₀ (c₀ , box a₀ b₀ x₀ d₀ a₀∈ b₀∈ x₀∈ d₀∈) =
      lift c₀ (step₁ (ub₂ b₀ (ℚ.1# ℚ.- a₀)) (ub₂ d₀ (ℚ.1# ℚ.- x₀)))
      where
      E₀ : Obj
      E₀ = Γ′ c₀
      C₀ : E₀ ⇒ D
      C₀ = cover c₀
      h : E₀ ⇒ Γ
      h = g ∘ C₀
      q₀ r₀ : E₀ ⇒ Qᶜ
      q₀ = q ∘ C₀
      r₀ = r ∘ C₀

      step₁ : Σ[ m ∈ E₀ ⇒ Qᶜ ] (b₀ ℚo.< m × ℚ.1# ℚ.- a₀ ℚo.< m) →
              Σ[ m ∈ E₀ ⇒ Qᶜ ] (d₀ ℚo.< m × ℚ.1# ℚ.- x₀ ℚo.< m) → Loc h q₀ r₀
      step₁ (m , bm , am) (n , dn , xn) = step₂ (ub₂ m ℚ.0#) (ub₂ n ℚ.0#)
        where
        step₂ : Σ[ K ∈ E₀ ⇒ Qᶜ ] (m ℚo.< K × ℚ.0# ℚo.< K) →
                Σ[ K ∈ E₀ ⇒ Qᶜ ] (n ℚo.< K × ℚ.0# ℚo.< K) → Loc h q₀ r₀
        step₂ (Ka , mK , 0<Ka) (Kc , nK , 0<Kc) = step₃ (margin (ℚo.<-stable C₀ q<r))
          where
          step₃ : Σ[ δ ∈ E₀ ⇒ Qᶜ ] (ℚ.0# ℚo.< δ × q₀ ℚ.+ δ ℚo.< r₀ ℚ.- δ) → Loc h q₀ r₀
          step₃ (δ , 0<δ , qr) =
            step₄ (small-step (pos-sum (pos-sum 0<Ka 0<Kc) (OFP.0<1′ Qf)) 0<δ)
            where
            step₄ : Σ[ ε ∈ E₀ ⇒ Qᶜ ] (ℚ.0# ℚo.< ε × ε ℚo.< ℚ.1# × ε ℚ.· ((Ka ℚ.+ Kc) ℚ.+ ℚ.1#) ℚo.< δ) →
                    Loc h q₀ r₀
            step₄ (ε , 0<ε , ε<1 , gap) = step₅ (Gap-elim L₁ U₁ h ε (locate ic₁ h 0<ε))
              where
              step₅ : Σ[ c ∈ Cover E₀ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
                        (⟨ h ∘ cover c , a ⟩ ⊩ L₁ × ⟨ h ∘ cover c , a ℚ.+ ε ∘ cover c ⟩ ⊩ U₁) →
                      Loc h q₀ r₀
              step₅ (c₃ , a , a∈ , aε∈) =
                lift c₃ (step₆ (Gap-elim L₂ U₂ (h ∘ C₃) (ε ∘ C₃)
                  (locate ic₂ (h ∘ C₃) (ℚo.<-resp-≈ (ℚ.∘-0 C₃) refl (ℚo.<-stable C₃ 0<ε)))))
                where
                C₃ : Γ′ c₃ ⇒ E₀
                C₃ = cover c₃
                step₆ : Σ[ c ∈ Cover (Γ′ c₃) ] Σ[ x ∈ Γ′ c ⇒ Qᶜ ]
                          (⟨ (h ∘ C₃) ∘ cover c , x ⟩ ⊩ L₂ × ⟨ (h ∘ C₃) ∘ cover c , x ℚ.+ (ε ∘ C₃) ∘ cover c ⟩ ⊩ U₂) →
                        Loc (h ∘ C₃) (q₀ ∘ C₃) (r₀ ∘ C₃)
                step₆ (c₄ , x , x∈ , xε∈) = lift c₄
                  (finish ((h ∘ C₃) ∘ C₄)
                    (L2 {φ = L₁} a₀∈) (L2 {φ = U₁} b₀∈) (L2 {φ = L₂} x₀∈) (L2 {φ = U₂} d₀∈)
                    (R2 (Z ⟩∘⟨refl ○ ℚ.∘-0 C₄) refl 0<Ka) (R2 (Z ⟩∘⟨refl ○ ℚ.∘-0 C₄) refl 0<Kc)
                    (S2 bK) (R2 (∘-1- a₀ C₃ ⟩∘⟨refl ○ ∘-1- (a₀ ∘ C₃) C₄) refl aK)
                    (S2 dK) (R2 (∘-1- x₀ C₃ ⟩∘⟨refl ○ ∘-1- (x₀ ∘ C₃) C₄) refl xK)
                    (R2 (Z ⟩∘⟨refl ○ ℚ.∘-0 C₄) refl 0<ε) (R2 refl (ℚ.∘-1 C₃ ⟩∘⟨refl ○ ℚ.∘-1 C₄) ε<1)
                    (R2 (∘-M ε Ka Kc C₃ ⟩∘⟨refl ○ ∘-M (ε ∘ C₃) (Ka ∘ C₃) (Kc ∘ C₃) C₄) refl gap)
                    (R2 (ℚ.∘-+ q₀ δ C₃ ⟩∘⟨refl ○ ℚ.∘-+ (q₀ ∘ C₃) (δ ∘ C₃) C₄)
                        (∘-sub r₀ δ C₃ ⟩∘⟨refl ○ ∘-sub (r₀ ∘ C₃) (δ ∘ C₃) C₄) qr)
                    (Cuts.⊩-later {φ = L₁} C₄ a∈)
                    (⊩-resp-≈ {φ = U₁} (⟨⟩-cong₂ refl (ℚ.∘-+ a (ε ∘ C₃) C₄)) (Cuts.⊩-later {φ = U₁} C₄ aε∈))
                    x∈ xε∈)
                  where
                  C₄ : Γ′ c₄ ⇒ Γ′ c₃
                  C₄ = cover c₄
                  S2 : ∀ {y z : E₀ ⇒ Qᶜ} → y ℚo.< z → (y ∘ C₃) ∘ C₄ ℚo.< (z ∘ C₃) ∘ C₄
                  S2 p = ℚo.<-stable C₄ (ℚo.<-stable C₃ p)
                  R2 : ∀ {y z : E₀ ⇒ Qᶜ} {y′ z′} → (y ∘ C₃) ∘ C₄ ≈ y′ → (z ∘ C₃) ∘ C₄ ≈ z′ → y ℚo.< z → y′ ℚo.< z′
                  R2 e e′ p = ℚo.<-resp-≈ e e′ (S2 p)
                  Z : ℚ.0# ∘ C₃ ≈ ℚ.0#
                  Z = ℚ.∘-0 C₃
                  L2 : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {y : E₀ ⇒ Qᶜ} → ⟨ h , y ⟩ ⊩ φ → ⟨ (h ∘ C₃) ∘ C₄ , (y ∘ C₃) ∘ C₄ ⟩ ⊩ φ
                  L2 {φ} m = Cuts.⊩-later {φ = φ} C₄ (Cuts.⊩-later {φ = φ} C₃ m)
                  bK : b₀ ℚo.< Ka
                  bK = ℚo.<-trans bm mK
                  aK : ℚ.1# ℚ.- a₀ ℚo.< Ka
                  aK = ℚo.<-trans am mK
                  dK : d₀ ℚo.< Kc
                  dK = ℚo.<-trans dn nK
                  xK : ℚ.1# ℚ.- x₀ ℚo.< Kc
                  xK = ℚo.<-trans xn nK

  IsCut-· : S.IsCut isRationals ML MU
  IsCut-· = record
    { inhabitedL = inhabited-× ic₁ ic₂
    ; inhabitedU = inhabited-×U ic₁ ic₂
    ; roundedL   = roundedL-× ic₁ ic₂
    ; roundedU   = roundedU-× ic₁ ic₂
    ; disjoint   = disjoint-× ic₁ ic₂
    ; located    = located-×
    }
