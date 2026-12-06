{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: an invertible Dedekind real is apart from 0; apart rationals
-- have apart cuts.
--
-- If x · y = 1 then 0 ∈ L (x · y): locally a box a < x < b, c < y < d
-- with 0 below every corner. Locally a < 0 or 0 < a. If 0 < a then
-- 0 < x. If a < 0 then locally b < 0, whence x < 0, or 0 < b, which is
-- impossible: 0 < b · c makes c positive and then a · c < 0.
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

module Categories.Object.Reals.Construction.Dedekind.Apart
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; module Relations)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals using (module Lower; Box; box; Below)
open import Categories.Object.Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Categories.Object.Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Categories.Object.Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
  using (_·ᴰ_; lower-·)
open import Categories.Object.Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ
  using (<ₛ; _<_; between; <-resp)
open import Categories.Object.Reals.Construction.Dedekind.CommRing regular extensive pnno heyting isRationals PQ
  using (ringᴰ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

-- apartness of Dedekind reals
open Relations ringᴰ <ₛ public using (#ₛ; _#_; #-inl; #-inr)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  -- 0 < p · q survives a change of stage
  pos-lift : ∀ {D E} {p q : D ⇒ Qᶜ} (h : E ⇒ D) → ℚ.0# ℚo.< p ℚ.· q → ℚ.0# ℚo.< (p ∘ h) ℚ.· (q ∘ h)
  pos-lift {p = p} {q} h m = ℚo.<-resp-≈ (ℚ.∘-0 h) (ℚ.∘-· p q h) (ℚo.<-stable h m)

  -- a < 0 < b with 0 < a · c and 0 < b · c is impossible
  clash : ∀ {D} {a b c : D ⇒ Qᶜ} → a ℚo.< ℚ.0# → ℚ.0# ℚo.< b →
          ℚ.0# ℚo.< a ℚ.· c → ℚ.0# ℚo.< b ℚ.· c → IsInitial D
  clash {D} {a} {b} {c} a<0 0<b 0<ac 0<bc = ℚo.<-asym ac<0 0<ac
    where
    0<c : ℚ.0# ℚo.< c
    0<c = OFP.pos-cancel Qf 0<b (ℚo.<-resp-≈ refl (QH.*-comm D b c) 0<bc)
    ac<0 : a ℚ.· c ℚo.< ℚ.0#
    ac<0 = ℚo.<-resp-≈ refl (QH.zeroˡ D c) (OFP.·-monoʳ-< Qf 0<c a<0)

-- Apart rationals have apart cuts.
⌜⌝-# : ∀ {p q : Γ ⇒ Qᶜ} → p ℚo.# q → ⌜ p ⌝ᴰ # ⌜ q ⌝ᴰ
⌜⌝-# {p = p} {q} pq = go (to ℚo.#⇔ pq)
  where
  go : Σ[ c ∈ BinaryCover _ ] (p ∘ e₁ c ℚo.< q ∘ e₁ c × q ∘ e₂ c ℚo.< p ∘ e₂ c) → ⌜ p ⌝ᴰ # ⌜ q ⌝ᴰ
  go (c , l , r) = glue⟨⟩ {φ = #ₛ} c
    (#-inl (<-resp (⟺ (⌜⌝-∘ p (e₁ c))) (⟺ (⌜⌝-∘ q (e₁ c))) (⌜⌝-mono-< l)))
    (#-inr (<-resp (⟺ (⌜⌝-∘ q (e₂ c))) (⟺ (⌜⌝-∘ p (e₂ c))) (⌜⌝-mono-< r)))

module _ {x : Γ ⇒ ℝᴰ} where
  private
    pos-case : ∀ {E} (H : E ⇒ Γ) {a : E ⇒ Qᶜ} → ⟨ H , a ⟩ ⊩ Lo x → ℚ.0# ℚo.< a → x ∘ H # 0ᴰ ∘ H
    pos-case H {a} a∈ 0<a = #-inr (between 0ᴰ x H a
      (from (upper-⌜⌝ ℚ.0# H a) (ℚo.<-resp-≈ (⟺ (ℚ.∘-0 H)) refl 0<a)) a∈)

    neg-case : ∀ {E} (H : E ⇒ Γ) {b : E ⇒ Qᶜ} → ⟨ H , b ⟩ ⊩ Up x → b ℚo.< ℚ.0# → x ∘ H # 0ᴰ ∘ H
    neg-case H {b} b∈ b<0 = #-inl (between x 0ᴰ H b b∈
      (from (lower-⌜⌝ ℚ.0# H b) (ℚo.<-resp-≈ refl (⟺ (ℚ.∘-0 H)) b<0)))

    glue# : ∀ {E} {H : E ⇒ Γ} (k : BinaryCover E) →
            x ∘ (H ∘ e₁ k) # 0ᴰ ∘ (H ∘ e₁ k) → x ∘ (H ∘ e₂ k) # 0ᴰ ∘ (H ∘ e₂ k) → x ∘ H # 0ᴰ ∘ H
    glue# k p q = glue⟨⟩ {φ = #ₛ} k
      (⊩-resp-≈ {φ = #ₛ} (⟨⟩-cong₂ sym-assoc sym-assoc) p)
      (⊩-resp-≈ {φ = #ₛ} (⟨⟩-cong₂ sym-assoc sym-assoc) q)

    -- 0 under the corners a · c and b · c of a box at stage G
    apart-at : ∀ {D} (G : D ⇒ Γ) {a b c : D ⇒ Qᶜ} → ⟨ G , a ⟩ ⊩ Lo x → ⟨ G , b ⟩ ⊩ Up x →
               ℚ.0# ℚo.< a ℚ.· c → ℚ.0# ℚo.< b ℚ.· c → x ∘ G # 0ᴰ ∘ G
    apart-at {D} G {a} {b} {c} a∈ b∈ 0<ac 0<bc =
      go (to ℚo.#⇔ (OFP.·-#0ˡ Qf (ℚo.#-inr 0<ac)))
      where
      go : Σ[ k ∈ BinaryCover D ] (a ∘ e₁ k ℚo.< ℚ.0# ∘ e₁ k × ℚ.0# ∘ e₂ k ℚo.< a ∘ e₂ k) →
           x ∘ G # 0ᴰ ∘ G
      go (k , a<0 , 0<a) = glue# k
        (go′ (to ℚo.#⇔ (ℚo.#-stable (e₁ k) (OFP.·-#0ˡ Qf (ℚo.#-inr 0<bc)))))
        (pos-case (G ∘ e₂ k) (⊩-later {φ = Lo x} (e₂ k) a∈)
          (ℚo.<-resp-≈ (ℚ.∘-0 (e₂ k)) refl 0<a))
        where
        E = BinaryCover.Γ₁ k
        z : ∀ {F} (h : F ⇒ E) → (ℚ.0# ∘ e₁ k) ∘ h ≈ ℚ.0#
        z h = (ℚ.∘-0 (e₁ k) ⟩∘⟨refl) ○ ℚ.∘-0 h

        go′ : Σ[ k′ ∈ BinaryCover E ] ((b ∘ e₁ k) ∘ e₁ k′ ℚo.< (ℚ.0# ∘ e₁ k) ∘ e₁ k′ ×
                                       (ℚ.0# ∘ e₁ k) ∘ e₂ k′ ℚo.< (b ∘ e₁ k) ∘ e₂ k′) →
              x ∘ (G ∘ e₁ k) # 0ᴰ ∘ (G ∘ e₁ k)
        go′ (k′ , b<0 , 0<b) = glue# k′
          (neg-case ((G ∘ e₁ k) ∘ e₁ k′)
            (⊩-later {φ = Up x} (e₁ k′) (⊩-later {φ = Up x} (e₁ k) b∈))
            (ℚo.<-resp-≈ refl (z (e₁ k′)) b<0))
          (⊩-initial {φ = #ₛ} (clash
            (ℚo.<-resp-≈ refl (z (e₂ k′)) (ℚo.<-stable (e₂ k′) a<0))
            (ℚo.<-resp-≈ (z (e₂ k′)) refl 0<b)
            (pos-lift (e₂ k′) (pos-lift (e₁ k) 0<ac))
            (pos-lift (e₂ k′) (pos-lift (e₁ k) 0<bc))))

  ----------------------------------------------------------------------
  -- x · y = 1 ⇒ x # 0

  invertible⇒#ᴰ : ∀ {y : Γ ⇒ ℝᴰ} → x ·ᴰ y ≈ ⌜ ℚ.1# ⌝ᴰ → x # 0ᴰ
  invertible⇒#ᴰ {y} eq = go (Lower.Mul-elim (Lo x) (Up x) (Lo y) (Up y) id ℚ.0# (to (lower-· x y id ℚ.0#) m))
    where
    m : ⟨ id , ℚ.0# ⟩ ⊩ Lo (x ·ᴰ y)
    m = lower-resp (refl⟩∘⟨ ⟺ eq) id ℚ.0#
          (from (lower-⌜⌝ ℚ.1# id ℚ.0#) (ℚo.<-resp-≈ refl (⟺ identityʳ) (OFP.0<1′ Qf)))

    go : Σ[ c ∈ Cover Γ ] Σ[ B ∈ Box (Lo x) (Up x) (Lo y) (Up y) (id ∘ cover c) ] Below (ℚ.0# ∘ cover c) B →
         x # 0ᴰ
    go (c , box a b c′ d a∈ b∈ c∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
      ⊩-local {a = ⟨ x , 0ᴰ ⟩} {φ = #ₛ} c (⊩-resp-≈ {φ = #ₛ} (⟺ ⟨⟩∘ ○ (refl⟩∘⟨ identityˡ))
        (apart-at (id ∘ cover c) a∈ b∈ (z p₁) (z p₃)))
      where
      z : ∀ {r} → ℚ.0# ∘ cover c ℚo.< r → ℚ.0# ℚo.< r
      z = ℚo.<-resp-≈ (ℚ.∘-0 (cover c)) refl
