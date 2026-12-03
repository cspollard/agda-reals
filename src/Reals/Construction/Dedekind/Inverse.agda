{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: inverses of Dedekind reals apart from 0.
--
-- For 0 < x the inverse cut of Reals.Properties.Inverse gives x⁻¹ with
-- x · x⁻¹ = 1, by cross-disjointness: q ∈ L (x · x⁻¹) ∩ U 1 and
-- q ∈ L 1 ∩ U (x · x⁻¹) are both impossible (a box argument with the
-- witnesses of the inverse cut). For x < 0 use −x. An element apart
-- from 0 is, on a binary cover, negative or positive, so it has an
-- inverse on that cover.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Internal.PowerObject as PO

module Reals.Construction.Dedekind.Inverse
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProps

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Product regular extensive pnno isRationals
  using (module Lower; module Upper; Box; box; Below; Above)
open import Reals.Properties.CutIncl regular extensive pnno isRationals using (cross-L; cross-U)
open import Reals.Properties.Witness regular extensive pnno isRationals
  using (Wit-elim; ρ⁻L; ρ⁻U; ⊩-ρ⁻L; ⊩-ρ⁻U)
open import Reals.Properties.Inverse regular extensive pnno isRationals using (Lᵢ; Uᵢ; IsCut-inv)
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
  using (_·ᴰ_; lower-·; upper-·; ·ᴰ-via-mul)
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ
  using (<ₛ; _<_; ⊩-<; Between; between)
open import Reals.Construction.Dedekind.Negation regular extensive pnno heyting isRationals PQ
  using (-ᴰ_; negᴰ; lower-neg; -ᴰ-via-neg)
open import Reals.Construction.Dedekind.Apart regular extensive pnno heyting isRationals PQ
  using (#ₛ; _#_)
open import Reals.Construction.Dedekind.Positive regular extensive pnno heyting isRationals PQ
  using (between-at)
open import Reals.Construction.Dedekind.CommRing regular extensive pnno heyting isRationals PQ
  using (ℝᴰ-incl; ringᴰ; 0ᴰ!; 1ᴰ!)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂; swap; swap∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open Cocartesian (Extensive.cocartesian extensive)
  using ([_,_]; i₁; i₂; inject₁; inject₂; []-cong₂; +-g-η)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  Lo x = lower (cutOf x)
  Up x = upper (cutOf x)

  0ᴰ : Γ ⇒ ℝᴰ
  0ᴰ = ⌜ ℚ.0# ⌝ᴰ

  -- the elements of U 0 are the positive rationals
  pos : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Up 0ᴰ → ℚ.0# ℚo.< q
  pos g q u = ℚo.<-resp-≈ (ℚ.∘-0 g) refl (to (upper-⌜⌝ ℚ.0# g q) u)

  -- 0 < c, x < y ⇒ c · x < c · y
  mono-l : ∀ {D} {x y c : D ⇒ Qᶜ} → ℚ.0# ℚo.< c → x ℚo.< y → c ℚ.· x ℚo.< c ℚ.· y
  mono-l {D} {x} {y} {c} 0<c p =
    ℚo.<-resp-≈ (QH.*-comm D x c) (QH.*-comm D y c) (OFP.·-monoʳ-< Qf 0<c p)

  -- moving strict inequalities to later stages
  S< : ∀ {D E} {x′ y′ : E ⇒ Qᶜ} (x₀ y₀ : D ⇒ Qᶜ) (h : E ⇒ D) →
       x₀ ∘ h ≈ x′ → y₀ ∘ h ≈ y′ → x₀ ℚo.< y₀ → x′ ℚo.< y′
  S< _ _ h ex ey p = ℚo.<-resp-≈ ex ey (ℚo.<-stable h p)

------------------------------------------------------------------------
-- The inverse of a positive real

module _ {x : Γ ⇒ ℝᴰ} (px : 0ᴰ < x) where
  private
    pos-U : ∀ {Δ} (g : Δ ⇒ Γ) {u : Δ ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Up x → ℚ.0# ℚo.< u
    pos-U {Δ} g {u} u∈ = go (between-at g px)
      where
      go : Σ[ c ∈ Cover Δ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ g ∘ cover c , q ⟩ ⊩ Up 0ᴰ × ⟨ g ∘ cover c , q ⟩ ⊩ Lo x) → ℚ.0# ℚo.< u
      go (c , q , q₀ , q∈) = <ℚ-local c (ℚo.<-resp-≈ (⟺ (ℚ.∘-0 (cover c))) refl
        (ℚo.<-trans (pos (g ∘ cover c) q q₀)
          (Cuts.L<U (isCut x) (g ∘ cover c) q∈ (Cuts.⊩-later {φ = Up x} (cover c) u∈))))

    pos-L : Σ[ c ∈ Cover Γ ] Σ[ l ∈ Γ′ c ⇒ Qᶜ ] (⟨ cover c , l ⟩ ⊩ Lo x × ℚ.0# ℚo.< l)
    pos-L = go (to ⊩-< px)
      where
      go : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] (⟨ cover c , q ⟩ ⊩ Up 0ᴰ × ⟨ cover c , q ⟩ ⊩ Lo x) →
           Σ[ c ∈ Cover Γ ] Σ[ l ∈ Γ′ c ⇒ Qᶜ ] (⟨ cover c , l ⟩ ⊩ Lo x × ℚ.0# ℚo.< l)
      go (c , q , q₀ , q∈) = c , q , q∈ , pos (cover c) q q₀

    L⁻ U⁻ : Sub (Γ ×ᶜ Qᶜ)
    L⁻ = Lᵢ (isCut x) pos-U pos-L
    U⁻ = Uᵢ (isCut x) pos-U pos-L

    ic⁻ = IsCut-inv (isCut x) pos-U pos-L

  invᴰ⁺ : Γ ⇒ ℝᴰ
  invᴰ⁺ = make L⁻ U⁻ ic⁻

  private
    y = invᴰ⁺

    -- q ∈ L (x · y) ∩ U 1: 1 < q < a · c < u · c = c · u < 1
    dis₁ : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Lo (x ·ᴰ y) → ⟨ g , s ⟩ ⊩ Up ⌜ ℚ.1# ⌝ᴰ →
           IsInitial Δ
    dis₁ {Δ} g s m n = go₁ (Lower.Mul-elim (Lo x) (Up x) (Lo y) (Up y) g s (to (lower-· x y g s) m))
      where
      1<s : ℚ.1# ℚo.< s
      1<s = ℚo.<-resp-≈ (ℚ.∘-1 g) refl (to (upper-⌜⌝ ℚ.1# g s) n)

      go₁ : Σ[ c ∈ Cover Δ ] Σ[ B ∈ Box (Lo x) (Up x) (Lo y) (Up y) (g ∘ cover c) ] Below (s ∘ cover c) B →
            IsInitial Δ
      go₁ (c , box a b c′ d a∈ b∈ c∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
        initial-local c (go₂ (Wit-elim (Up x) ρ⁻L (g ∘ C) c′ (to (lower-make L⁻ U⁻ ic⁻ (g ∘ C) c′) c∈)))
        where
        C = cover c
        go₂ : Σ[ k ∈ Cover (Γ′ c) ] Σ[ u ∈ Γ′ k ⇒ Qᶜ ]
                (⟨ (g ∘ C) ∘ cover k , u ⟩ ⊩ Up x × ⟨ c′ ∘ cover k , u ⟩ ⊩ ρ⁻L) → IsInitial (Γ′ c)
        go₂ (k , u , u∈ , ρu) = initial-local k (ℚo.<-irrefl
            (ℚo.<-trans 1<s″ (ℚo.<-trans s<ac (ℚo.<-trans ac<uc
              (ℚo.<-resp-≈ (QH.*-comm _ c″ u) refl (to (⊩-ρ⁻L c″ u) ρu))))))
          where
          K = cover k
          h = (g ∘ C) ∘ K
          a′ b′ c″ s″ : Γ′ k ⇒ Qᶜ
          a′ = a ∘ K
          b′ = b ∘ K
          c″ = c′ ∘ K
          s″ = (s ∘ C) ∘ K
          1<s″ : ℚ.1# ℚo.< s″
          1<s″ = S< ℚ.1# (s ∘ C) K (ℚ.∘-1 K) refl (S< ℚ.1# s C (ℚ.∘-1 C) refl 1<s)
          s<ac : s″ ℚo.< a′ ℚ.· c″
          s<ac = S< (s ∘ C) (a ℚ.· c′) K refl (ℚ.∘-· a c′ K) p₁
          s<bc : s″ ℚo.< b′ ℚ.· c″
          s<bc = S< (s ∘ C) (b ℚ.· c′) K refl (ℚ.∘-· b c′ K) p₃
          0<b′ : ℚ.0# ℚo.< b′
          0<b′ = pos-U h (Cuts.⊩-later {φ = Up x} K b∈)
          0<c″ : ℚ.0# ℚo.< c″
          0<c″ = OFP.pos-cancel Qf 0<b′ (ℚo.<-resp-≈ refl (QH.*-comm _ b′ c″)
                   (ℚo.<-trans (OFP.0<1′ Qf) (ℚo.<-trans 1<s″ s<bc)))
          ac<uc : a′ ℚ.· c″ ℚo.< u ℚ.· c″
          ac<uc = OFP.·-monoʳ-< Qf 0<c″ (Cuts.L<U (isCut x) h (Cuts.⊩-later {φ = Lo x} K a∈) u∈)

    -- q ∈ L 1 ∩ U (x · y): d · l < d · b < q < 1 < d · l
    dis₂ : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Lo ⌜ ℚ.1# ⌝ᴰ → ⟨ g , s ⟩ ⊩ Up (x ·ᴰ y) →
           IsInitial Δ
    dis₂ {Δ} g s n m = go₁ (Upper.Mul-elim (Lo x) (Up x) (Lo y) (Up y) g s (to (upper-· x y g s) m))
      where
      s<1 : s ℚo.< ℚ.1#
      s<1 = ℚo.<-resp-≈ refl (ℚ.∘-1 g) (to (lower-⌜⌝ ℚ.1# g s) n)

      go₁ : Σ[ c ∈ Cover Δ ] Σ[ B ∈ Box (Lo x) (Up x) (Lo y) (Up y) (g ∘ cover c) ] Above (s ∘ cover c) B →
            IsInitial Δ
      go₁ (c , box a b c′ d a∈ b∈ c∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
        initial-local c (go₂ (Wit-elim (Lo x) ρ⁻U (g ∘ C) d (to (upper-make L⁻ U⁻ ic⁻ (g ∘ C) d) d∈)))
        where
        C = cover c
        go₂ : Σ[ k ∈ Cover (Γ′ c) ] Σ[ l ∈ Γ′ k ⇒ Qᶜ ]
                (⟨ (g ∘ C) ∘ cover k , l ⟩ ⊩ Lo x × ⟨ d ∘ cover k , l ⟩ ⊩ ρ⁻U) → IsInitial (Γ′ c)
        go₂ (k , l , l∈ , ρl) = go₃ (to (⊩-ρ⁻U (d ∘ cover k) l) ρl)
          where
          K = cover k
          h = (g ∘ C) ∘ K
          b′ d″ s″ : Γ′ k ⇒ Qᶜ
          b′ = b ∘ K
          d″ = d ∘ K
          s″ = (s ∘ C) ∘ K
          go₃ : ℚ.0# ℚo.< l × ℚ.1# ℚo.< d″ ℚ.· l → IsInitial (Γ′ c)
          go₃ (0<l , 1<dl) = initial-local k (ℚo.<-irrefl
              (ℚo.<-trans 1<dl (ℚo.<-trans dl<db (ℚo.<-trans db<s s<1″))))
            where
            0<d″ : ℚ.0# ℚo.< d″
            0<d″ = OFP.pos-cancel Qf 0<l (ℚo.<-trans (OFP.0<1′ Qf) 1<dl)
            dl<db : d″ ℚ.· l ℚo.< d″ ℚ.· b′
            dl<db = mono-l 0<d″ (Cuts.L<U (isCut x) h l∈ (Cuts.⊩-later {φ = Up x} K b∈))
            db<s : d″ ℚ.· b′ ℚo.< s″
            db<s = S< (b ℚ.· d) (s ∘ C) K (ℚ.∘-· b d K ○ QH.*-comm _ b′ d″) refl p₄
            s<1″ : s″ ℚo.< ℚ.1#
            s<1″ = S< (s ∘ C) ℚ.1# K refl (ℚ.∘-1 K) (S< s ℚ.1# C refl (ℚ.∘-1 C) s<1)

  ·-inv⁺ : x ·ᴰ invᴰ⁺ ≈ ⌜ ℚ.1# ⌝ᴰ
  ·-inv⁺ = ℝᴰ-incl (cross-L (isCut (x ·ᴰ y)) (isCut ⌜ ℚ.1# ⌝ᴰ) dis₁)
                   (cross-U (isCut (x ·ᴰ y)) (isCut ⌜ ℚ.1# ⌝ᴰ) dis₂)

------------------------------------------------------------------------
-- Inverses in the ring object

private
  module R = CommutativeRing ringᴰ
  module RH (Γ : Obj) = CommutativeRingᴬ (R.homRing Γ)
  module RP (Γ : Obj) = RingProps (CommutativeRingᴬ.ring (R.homRing Γ))
  module QP (Γ : Obj) = RingProps (CommutativeRingᴬ.ring (ℚ.homRing Γ))

  <-local : ∀ {a b : Γ ⇒ ℝᴰ} (c : Cover Γ) → a ∘ cover c < b ∘ cover c → a < b
  <-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = <ₛ} c (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) p)

-- x < 0 ⇒ 0 < − x
neg-posᴰ : ∀ {x : Γ ⇒ ℝᴰ} → x < 0ᴰ → 0ᴰ < -ᴰ x
neg-posᴰ {Γ} {x} p = go (to ⊩-< p)
  where
  go : Between x 0ᴰ → 0ᴰ < -ᴰ x
  go (c , q , q∈ , q₀) = <-local c (between 0ᴰ (-ᴰ x) (cover c) (ℚ.- q)
      (from (upper-⌜⌝ ℚ.0# (cover c) (ℚ.- q))
        (ℚo.<-resp-≈ (⟺ (ℚ.∘-0 (cover c))) refl (OFP.neg-pos Qf q<0)))
      (from (lower-neg x (cover c) (ℚ.- q))
        (⊩-resp-≈ {φ = Up x} (⟨⟩-cong₂ refl (⟺ (QP.-‿involutive _ q))) q∈)))
    where
    q<0 : q ℚo.< ℚ.0#
    q<0 = ℚo.<-resp-≈ refl (ℚ.∘-0 (cover c)) (to (lower-⌜⌝ ℚ.0# (cover c) q) q₀)

inv-pos : ∀ {x : Γ ⇒ ℝᴰ} (px : 0ᴰ < x) → x R.· invᴰ⁺ px ≈ R.1#
inv-pos {x = x} px = ·ᴰ-via-mul x (invᴰ⁺ px) ○ ·-inv⁺ px ○ ⟺ 1ᴰ!

inv-neg : ∀ {x : Γ ⇒ ℝᴰ} (nx : x < 0ᴰ) → x R.· (negᴰ ∘ invᴰ⁺ (neg-posᴰ nx)) ≈ R.1#
inv-neg {Γ} {x} nx =
  ⟺ (RP.-‿distribʳ-* Γ x z) ○ RP.-‿distribˡ-* Γ x z ○ RH.*-congʳ Γ (-ᴰ-via-neg x) ○ inv-pos (neg-posᴰ nx)
  where z = invᴰ⁺ (neg-posᴰ nx)

-- x # 0 ⇒ x is invertible on a cover
#⇒invertibleᴰ : ∀ {x : Γ ⇒ ℝᴰ} → x # R.0# →
                Σ[ c ∈ Cover Γ ] Σ[ y ∈ Γ′ c ⇒ ℝᴰ ] (x ∘ cover c) R.· y ≈ R.1#
#⇒invertibleᴰ {Γ} {x} p = go (to (⊩-∨ {a = ⟨ x , R.0# ⟩} {φ = <ₛ} {ψ = swap ^* <ₛ}) p)
  where
  z : ∀ {D} (h : D ⇒ Γ) → R.0# ∘ h ≈ 0ᴰ
  z h = R.∘-0 h ○ 0ᴰ!

  go : Σ[ b ∈ BinaryCover Γ ] (⟨ x , R.0# ⟩ ∘ e₁ b ⊩ <ₛ × ⟨ x , R.0# ⟩ ∘ e₂ b ⊩ swap ^* <ₛ) →
       Σ[ c ∈ Cover Γ ] Σ[ y ∈ Γ′ c ⇒ ℝᴰ ] (x ∘ cover c) R.· y ≈ R.1#
  go (b , l , r) = record { cover = [ e₁ b , e₂ b ] ; covers = BinaryCover.covers b }
                 , [ y₁ , y₂ ]
                 , (⟺ +-g-η ○ []-cong₂ (piece i₁ inject₁ inject₁ (inv-neg n))
                                        (piece i₂ inject₂ inject₂ (inv-pos m)) ○ +-g-η)
    where
    n : x ∘ e₁ b < 0ᴰ
    n = ⊩-resp-≈ {φ = <ₛ} (⟨⟩∘ ○ ⟨⟩-cong₂ refl (z (e₁ b))) l
    m : 0ᴰ < x ∘ e₂ b
    m = ⊩-resp-≈ {φ = <ₛ} (sym-assoc ○ (swap∘⟨⟩ ⟩∘⟨refl) ○ ⟨⟩∘ ○ ⟨⟩-cong₂ (z (e₂ b)) refl)
          (to (⊩-^* {a = ⟨ x , R.0# ⟩ ∘ e₂ b} swap {<ₛ}) r)
    y₁ = negᴰ ∘ invᴰ⁺ (neg-posᴰ n)
    y₂ = invᴰ⁺ m

    piece : ∀ {E} (k : E ⇒ _) {h : E ⇒ Γ} {v : E ⇒ ℝᴰ} →
            [ e₁ b , e₂ b ] ∘ k ≈ h → [ y₁ , y₂ ] ∘ k ≈ v → (x ∘ h) R.· v ≈ R.1# →
            ((x ∘ [ e₁ b , e₂ b ]) R.· [ y₁ , y₂ ]) ∘ k ≈ R.1# ∘ k
    piece {E} k eh ev e =
      R.∘-· _ _ k ○ RH.*-cong E (assoc ○ (refl⟩∘⟨ eh)) ev ○ e ○ ⟺ (R.∘-1 k)
