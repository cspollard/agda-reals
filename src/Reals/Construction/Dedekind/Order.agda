{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the order on the Dedekind reals (HoTT book §11.2.1, Def. 11.2.7).
--
-- x < y when some rational lies above x and below y:
--   <ₛ = ∃ q. q ∈ U x ∧ q ∈ L y.
-- Asymmetry: such rationals q (for x < y) and r (for y < x) satisfy
-- r < q and q < r (lower rationals lie below upper ones). Cotransitivity:
-- round q ∈ L y up to q′ and locate z between q and q′.
-- Antisymmetry of ≤ (= ¬ >): equal lower and upper parts.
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

module Reals.Construction.Dedekind.Order
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; unique′)
  renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier
  module PQ = PO.PowerObject PQ

  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- The strict order

private
  C₀ : Obj
  C₀ = (ℝᴰ ×ᶜ ℝᴰ) ×ᶜ Qᶜ

  f₁ f₂ : C₀ ⇒ PQ.P
  f₁ = π₂ ∘ (ιₛ Cutₛ ∘ (π₁ ∘ π₁))
  f₂ = π₁ ∘ (ιₛ Cutₛ ∘ (π₂ ∘ π₁))

  M₁ M₂ LtBody : Sub C₀
  M₁ = Mem f₁ π₂
  M₂ = Mem f₂ π₂
  LtBody = M₁ ∧ₛ M₂

<ₛ : Sub (ℝᴰ ×ᶜ ℝᴰ)
<ₛ = ∃ₛ π₁ LtBody

infix 4 _<_
_<_ : Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ → Set (ℓ ⊔ e)
x < y = ⟨ x , y ⟩ ⊩ <ₛ

<-resp : ∀ {x x′ y y′ : Γ ⇒ ℝᴰ} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
<-resp ex ey = ⊩-resp-≈ {φ = <ₛ} (⟨⟩-cong₂ ex ey)

-- < is local: it descends along covers.
<-local : ∀ {a b : Γ ⇒ ℝᴰ} (c : Cover Γ) → a ∘ cover c < b ∘ cover c → a < b
<-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = <ₛ} c (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) p)

-- Locally, a rational above x and below y.
Between : Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ → Set (o ⊔ ℓ ⊔ e)
Between {Γ} x y = Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ]
  (⟨ cover c , q ⟩ ⊩ upper (cutOf x) × ⟨ cover c , q ⟩ ⊩ lower (cutOf y))

private
  -- the components of LtBody at ⟨ ⟨ x , y ⟩ ∘ C , q ⟩
  eqP : ∀ (p : PP ⇒ PQ.P) (s : ℝᴰ ×ᶜ ℝᴰ ⇒ ℝᴰ) {x y z : Γ ⇒ ℝᴰ} → s ∘ ⟨ x , y ⟩ ≈ z →
        ∀ {D} (C : D ⇒ Γ) (q : D ⇒ Qᶜ) →
        (p ∘ (ιₛ Cutₛ ∘ (s ∘ π₁))) ∘ ⟨ ⟨ x , y ⟩ ∘ C , q ⟩ ≈ p ∘ (cutOf z ∘ C)
  eqP p s sz C q = assoc ○ (refl⟩∘⟨ (assoc ○ ((refl⟩∘⟨ (pullʳ project₁ ○ pullˡ sz)) ○ sym-assoc)))

  module _ {x y : Γ ⇒ ℝᴰ} {D} (C : D ⇒ Γ) (q : D ⇒ Qᶜ) where
    U-in : ⟨ ⟨ x , y ⟩ ∘ C , q ⟩ ⊩ M₁ → ⟨ C , q ⟩ ⊩ upper (cutOf x)
    U-in m = from (⊩-upper (cutOf x) C q)
      (∋-resp (eqP π₂ π₁ project₁ C q) project₂ (to (⊩-Mem f₁ π₂ ⟨ ⟨ x , y ⟩ ∘ C , q ⟩) m))

    U-out : ⟨ C , q ⟩ ⊩ upper (cutOf x) → ⟨ ⟨ x , y ⟩ ∘ C , q ⟩ ⊩ M₁
    U-out u = from (⊩-Mem f₁ π₂ ⟨ ⟨ x , y ⟩ ∘ C , q ⟩)
      (∋-resp (⟺ (eqP π₂ π₁ project₁ C q)) (⟺ project₂) (to (⊩-upper (cutOf x) C q) u))

    L-in : ⟨ ⟨ x , y ⟩ ∘ C , q ⟩ ⊩ M₂ → ⟨ C , q ⟩ ⊩ lower (cutOf y)
    L-in m = from (⊩-lower (cutOf y) C q)
      (∋-resp (eqP π₁ π₂ project₂ C q) project₂ (to (⊩-Mem f₂ π₂ ⟨ ⟨ x , y ⟩ ∘ C , q ⟩) m))

    L-out : ⟨ C , q ⟩ ⊩ lower (cutOf y) → ⟨ ⟨ x , y ⟩ ∘ C , q ⟩ ⊩ M₂
    L-out l = from (⊩-Mem f₂ π₂ ⟨ ⟨ x , y ⟩ ∘ C , q ⟩)
      (∋-resp (⟺ (eqP π₁ π₂ project₂ C q)) (⟺ project₂) (to (⊩-lower (cutOf y) C q) l))

⊩-< : ∀ {x y : Γ ⇒ ℝᴰ} → x < y ⇔ Between x y
⊩-< {Γ} {x} {y} = mk⇔ (λ h → fwd (to (⊩-∃ℚ {a = ⟨ x , y ⟩} {LtBody}) h))
                      (λ b → from (⊩-∃ℚ {a = ⟨ x , y ⟩} {LtBody}) (bwd b))
  where
  fwd : (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ ⟨ x , y ⟩ ∘ cover c , q ⟩ ⊩ LtBody) → Between x y
  fwd (c , q , b) = c , q
    , U-in (cover c) q (proj₁ (to (⊩-∧ {φ = M₁} {M₂}) b))
    , L-in (cover c) q (proj₂ (to (⊩-∧ {φ = M₁} {M₂}) b))

  bwd : Between x y → Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ ⟨ x , y ⟩ ∘ cover c , q ⟩ ⊩ LtBody
  bwd (c , q , u , l) = c , q
    , from (⊩-∧ {φ = M₁} {M₂}) (U-out {x = x} {y} (cover c) q u , L-out {x = x} {y} (cover c) q l)

------------------------------------------------------------------------
-- Moving cut facts between stages

up-shift : ∀ (x : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
           ⟨ h , s ⟩ ⊩ upper (cutOf x) → ⟨ id , s ⟩ ⊩ upper (cutOf (x ∘ h))
up-shift x h s u = from (⊩-upper (cutOf (x ∘ h)) id s)
  (∋-resp (refl⟩∘⟨ (assoc ○ ⟺ identityʳ)) refl (to (⊩-upper (cutOf x) h s) u))

low-shift : ∀ (x : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
            ⟨ h , s ⟩ ⊩ lower (cutOf x) → ⟨ id , s ⟩ ⊩ lower (cutOf (x ∘ h))
low-shift x h s l = from (⊩-lower (cutOf (x ∘ h)) id s)
  (∋-resp (refl⟩∘⟨ (assoc ○ ⟺ identityʳ)) refl (to (⊩-lower (cutOf x) h s) l))

-- A rational above x and below y at a stage h gives x < y there.
between : ∀ (x y : Γ ⇒ ℝᴰ) (h : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
          ⟨ h , s ⟩ ⊩ upper (cutOf x) → ⟨ h , s ⟩ ⊩ lower (cutOf y) → x ∘ h < y ∘ h
between x y h s u l = from ⊩-< (idᶜ , s , up-shift x h s u , low-shift y h s l)

------------------------------------------------------------------------
-- Asymmetry and cotransitivity

<-asym : ∀ {x y : Γ ⇒ ℝᴰ} → x < y → y < x → IsInitial Γ
<-asym {Γ} {x} {y} p p′ = go (to ⊩-< p) (to ⊩-< p′)
  where
  go : Between x y → Between y x → IsInitial Γ
  go (c , q , qUx , qLy) (d , r , rUy , rLx) =
    initial-local c (initial-local d′ (ℚo.<-asym r<q q<r))
    where
    pb = pullback-cover d (cover c)
    d′ : Cover (Γ′ c)
    d′ = proj₁ pb
    k : Γ′ d′ ⇒ Γ′ d
    k = proj₁ (proj₂ pb)
    sq : cover c ∘ cover d′ ≈ cover d ∘ k
    sq = proj₂ (proj₂ pb)
    g : Γ′ d′ ⇒ Γ
    g = cover c ∘ cover d′

    move : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} → ⟨ cover d , r ⟩ ⊩ φ → ⟨ g , r ∘ k ⟩ ⊩ φ
    move {φ} h = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ sq) refl) (Cuts.⊩-later {φ = φ} k h)

    r<q : (r ∘ k) ℚo.< (q ∘ cover d′)
    r<q = Cuts.L<U (isCut x) g (move {lower (cutOf x)} rLx)
            (Cuts.⊩-later {φ = upper (cutOf x)} (cover d′) qUx)
    q<r : (q ∘ cover d′) ℚo.< (r ∘ k)
    q<r = Cuts.L<U (isCut y) g (Cuts.⊩-later {φ = lower (cutOf y)} (cover d′) qLy)
            (move {upper (cutOf y)} rUy)

<-cotrans : ∀ {x y : Γ ⇒ ℝᴰ} → x < y → ∀ z →
            Σ[ b ∈ BinaryCover Γ ] (x ∘ e₁ b < z ∘ e₁ b × z ∘ e₂ b < y ∘ e₂ b)
<-cotrans {Γ} {x} {y} p z = out (to (⊩-∨ {a = id} {φ₁} {φ₂}) (go (to ⊩-< p)))
  where
  φ₁ φ₂ : Sub Γ
  φ₁ = ⟨ x , z ⟩ ^* <ₛ
  φ₂ = ⟨ z , y ⟩ ^* <ₛ

  into : ∀ {D} (a b : Γ ⇒ ℝᴰ) (h : D ⇒ Γ) → a ∘ h < b ∘ h → h ⊩ ⟨ a , b ⟩ ^* <ₛ
  into a b h q = from (⊩-^* {a = h} ⟨ a , b ⟩ {<ₛ}) (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) q)

  outof : ∀ {D} (a b : Γ ⇒ ℝᴰ) (h : D ⇒ Γ) → id ∘ h ⊩ ⟨ a , b ⟩ ^* <ₛ → a ∘ h < b ∘ h
  outof a b h q = ⊩-resp-≈ {φ = <ₛ} ⟨⟩∘
    (to (⊩-^* {a = h} ⟨ a , b ⟩ {<ₛ}) (⊩-resp-≈ {φ = ⟨ a , b ⟩ ^* <ₛ} identityˡ q))

  out : (Σ[ b ∈ BinaryCover Γ ] (id ∘ e₁ b ⊩ φ₁ × id ∘ e₂ b ⊩ φ₂)) →
        Σ[ b ∈ BinaryCover Γ ] (x ∘ e₁ b < z ∘ e₁ b × z ∘ e₂ b < y ∘ e₂ b)
  out (b , l , r) = b , outof x z (e₁ b) l , outof z y (e₂ b) r

  module ICy = S.IsCut (isCut y)
  module ICz = S.IsCut (isCut z)

  go : Between x y → id ⊩ φ₁ ∨ₛ φ₂
  go (c , q , qUx , qLy) =
    ⊩-local {a = id} {φ = φ₁ ∨ₛ φ₂} c
      (⊩-resp-≈ {φ = φ₁ ∨ₛ φ₂} (⟺ identityˡ) (step (to (ICy.roundedL C q) qLy)))
    where
    C = cover c
    step : (Σ[ d ∈ Cover (Γ′ c) ] Σ[ q′ ∈ Γ′ d ⇒ Qᶜ ]
              (q ∘ cover d ℚo.< q′ × ⟨ C ∘ cover d , q′ ⟩ ⊩ lower (cutOf y))) →
           C ⊩ φ₁ ∨ₛ φ₂
    step (d , q′ , q<q′ , q′Ly) =
      ⊩-local {a = C} {φ = φ₁ ∨ₛ φ₂} d (split (ICz.located (C ∘ D) q<q′))
      where
      D = cover d
      split : (Σ[ b ∈ BinaryCover (Γ′ d) ]
                 (⟨ (C ∘ D) ∘ e₁ b , (q ∘ D) ∘ e₁ b ⟩ ⊩ lower (cutOf z) ×
                  ⟨ (C ∘ D) ∘ e₂ b , q′ ∘ e₂ b ⟩ ⊩ upper (cutOf z))) →
              C ∘ D ⊩ φ₁ ∨ₛ φ₂
      split (b , l , u) = from (⊩-∨ {a = C ∘ D} {φ₁} {φ₂}) (b , left , right)
        where
        h₁ = (C ∘ D) ∘ e₁ b
        h₂ = (C ∘ D) ∘ e₂ b
        qUx′ : ⟨ h₁ , (q ∘ D) ∘ e₁ b ⟩ ⊩ upper (cutOf x)
        qUx′ = ⊩-resp-≈ {φ = upper (cutOf x)} (⟨⟩-cong₂ sym-assoc sym-assoc)
                 (Cuts.⊩-later {φ = upper (cutOf x)} (D ∘ e₁ b) qUx)
        left : (C ∘ D) ∘ e₁ b ⊩ φ₁
        left = into x z h₁ (between x z h₁ ((q ∘ D) ∘ e₁ b) qUx′ l)
        right : (C ∘ D) ∘ e₂ b ⊩ φ₂
        right = into z y h₂ (between z y h₂ (q′ ∘ e₂ b) u
                  (Cuts.⊩-later {φ = lower (cutOf y)} (e₂ b) q′Ly))

------------------------------------------------------------------------
-- The weak order, and antisymmetry

-- x ≤ y is ¬ (y < x), as in OrderedField. (A function, not a record as
-- there: the positivity check of such a record unfolds <ₛ and runs out
-- of memory.)
infix 4 _≤_
_≤_ : (x y : Γ ⇒ ℝᴰ) → Set (o ⊔ ℓ ⊔ e)
_≤_ {Γ} x y = ∀ {Δ} (g : Δ ⇒ Γ) → y ∘ g < x ∘ g → IsInitial Δ

module _ {x y : Γ ⇒ ℝᴰ} (x≤y : x ≤ y) where
  private
    module ICx = S.IsCut (isCut x)
    module ICy = S.IsCut (isCut y)
    refute : ∀ {Δ} (g : Δ ⇒ Γ) → y ∘ g < x ∘ g → IsInitial Δ
    refute = x≤y

  -- the lower part grows
  lower-⊆ : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
            ⟨ g , s ⟩ ⊩ lower (cutOf x) → ⟨ g , s ⟩ ⊩ lower (cutOf y)
  lower-⊆ {Δ} g s l = go (to (ICx.roundedL g s) l)
    where
    go : (Σ[ d ∈ Cover Δ ] Σ[ s′ ∈ Γ′ d ⇒ Qᶜ ]
            (s ∘ cover d ℚo.< s′ × ⟨ g ∘ cover d , s′ ⟩ ⊩ lower (cutOf x))) →
         ⟨ g , s ⟩ ⊩ lower (cutOf y)
    go (d , s′ , s<s′ , s′Lx) =
      ⊩-local {a = ⟨ g , s ⟩} {φ = lower (cutOf y)} d
        (⊩-resp-≈ {φ = lower (cutOf y)} (⟺ ⟨⟩∘) (split (ICy.located (g ∘ cover d) s<s′)))
      where
      split : (Σ[ b ∈ BinaryCover (Γ′ d) ]
                 (⟨ (g ∘ cover d) ∘ e₁ b , (s ∘ cover d) ∘ e₁ b ⟩ ⊩ lower (cutOf y) ×
                  ⟨ (g ∘ cover d) ∘ e₂ b , s′ ∘ e₂ b ⟩ ⊩ upper (cutOf y))) →
              ⟨ g ∘ cover d , s ∘ cover d ⟩ ⊩ lower (cutOf y)
      split (b , sLy , s′Uy) = Cuts.glue⟨⟩ {φ = lower (cutOf y)} b sLy
        (⊩-initial (refute ((g ∘ cover d) ∘ e₂ b)
          (between y x ((g ∘ cover d) ∘ e₂ b) (s′ ∘ e₂ b) s′Uy
            (Cuts.⊩-later {φ = lower (cutOf x)} (e₂ b) s′Lx))))

  -- the upper part shrinks
  upper-⊆ : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
            ⟨ g , s ⟩ ⊩ upper (cutOf y) → ⟨ g , s ⟩ ⊩ upper (cutOf x)
  upper-⊆ {Δ} g s u = go (to (ICy.roundedU g s) u)
    where
    go : (Σ[ d ∈ Cover Δ ] Σ[ s′ ∈ Γ′ d ⇒ Qᶜ ]
            (s′ ℚo.< s ∘ cover d × ⟨ g ∘ cover d , s′ ⟩ ⊩ upper (cutOf y))) →
         ⟨ g , s ⟩ ⊩ upper (cutOf x)
    go (d , s′ , s′<s , s′Uy) =
      ⊩-local {a = ⟨ g , s ⟩} {φ = upper (cutOf x)} d
        (⊩-resp-≈ {φ = upper (cutOf x)} (⟺ ⟨⟩∘) (split (ICx.located (g ∘ cover d) s′<s)))
      where
      split : (Σ[ b ∈ BinaryCover (Γ′ d) ]
                 (⟨ (g ∘ cover d) ∘ e₁ b , s′ ∘ e₁ b ⟩ ⊩ lower (cutOf x) ×
                  ⟨ (g ∘ cover d) ∘ e₂ b , (s ∘ cover d) ∘ e₂ b ⟩ ⊩ upper (cutOf x))) →
              ⟨ g ∘ cover d , s ∘ cover d ⟩ ⊩ upper (cutOf x)
      split (b , s′Lx , sUx) = Cuts.glue⟨⟩ {φ = upper (cutOf x)} b
        (⊩-initial (refute ((g ∘ cover d) ∘ e₁ b)
          (between y x ((g ∘ cover d) ∘ e₁ b) (s′ ∘ e₁ b)
            (Cuts.⊩-later {φ = upper (cutOf y)} (e₁ b) s′Uy) s′Lx)))
        sUx

private
  -- maps into P with the same members are equal
  same-members : ∀ (a b : Γ ⇒ PQ.P) →
    (∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → a ∘ g ∋ s → b ∘ g ∋ s) →
    (∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → b ∘ g ∋ s → a ∘ g ∋ s) → a ≈ b
  same-members a b f g = PQ.ext a b f g

≤-antisym : ∀ {x y : Γ ⇒ ℝᴰ} → x ≤ y → y ≤ x → x ≈ y
≤-antisym {Γ} {x} {y} x≤y y≤x = cut-ext (unique′ lw up)
  where
  lw : π₁ ∘ cutOf x ≈ π₁ ∘ cutOf y
  lw = same-members (π₁ ∘ cutOf x) (π₁ ∘ cutOf y)
    (λ g s m → ∋-resp sym-assoc refl (to (⊩-lower (cutOf y) g s)
                 (lower-⊆ x≤y g s (from (⊩-lower (cutOf x) g s) (∋-resp assoc refl m)))))
    (λ g s m → ∋-resp sym-assoc refl (to (⊩-lower (cutOf x) g s)
                 (lower-⊆ y≤x g s (from (⊩-lower (cutOf y) g s) (∋-resp assoc refl m)))))
  up : π₂ ∘ cutOf x ≈ π₂ ∘ cutOf y
  up = same-members (π₂ ∘ cutOf x) (π₂ ∘ cutOf y)
    (λ g s m → ∋-resp sym-assoc refl (to (⊩-upper (cutOf y) g s)
                 (upper-⊆ y≤x g s (from (⊩-upper (cutOf x) g s) (∋-resp assoc refl m)))))
    (λ g s m → ∋-resp sym-assoc refl (to (⊩-upper (cutOf x) g s)
                 (upper-⊆ x≤y g s (from (⊩-upper (cutOf y) g s) (∋-resp assoc refl m)))))
