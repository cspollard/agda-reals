{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the Dedekind reals as a commutative ring object (from the laws
-- at generalised elements, Construction.Dedekind.{Group,Ring}), and the
-- rationals ⌜_⌝ᴰ as a ring map ℚ ⇒ ℝᴰ.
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

module Reals.Construction.Dedekind.CommRing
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

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open Logic regular extensive
open OF regular extensive
  using (cartesian; CommutativeRing; module CommutativeRing; module IsOrderedField;
         ElementLaws; fromElementLaws; CommutativeRing⇒; elementHom)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.OrderedField.Bounds regular extensive as Bounds
import Reals.RingSolver as RingSolver
open import Reals.Properties.Product regular extensive pnno isRationals using (module Lower; module Upper; Box; box; Below; Above)
open import Reals.Properties.Sum regular extensive pnno isRationals using (Sum-elim)
open import Reals.Properties.CutIncl regular extensive pnno isRationals using (_⊆_; incl-L; incl-U)
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Addition regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Negation regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Group regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Multiplication regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Ring regular extensive pnno heyting isRationals PQ

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open Cover using (Γ′; cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QB = Bounds (Ordered.orderedField isRationals)
  module RS (Γ : Obj) = RingSolver (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

  Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
  Lo x = lower (cutOf x)
  Up x = upper (cutOf x)

------------------------------------------------------------------------
-- Equality from one pair of inclusions

ℝᴰ-incl : ∀ {x y : Γ ⇒ ℝᴰ} → Lo x ⊆ Lo y → Up x ⊆ Up y → x ≈ y
ℝᴰ-incl {x = x} {y} l u =
  ℝᴰ-ext (incl-L (isCut x) (isCut y) l u) (incl-U (isCut x) (isCut y) l u)

⌜⌝-cong : ∀ {p q : Γ ⇒ Qᶜ} → p ≈ q → ⌜ p ⌝ᴰ ≈ ⌜ q ⌝ᴰ
⌜⌝-cong {p = p} {q} eq = ℝᴰ-incl
  (λ g s m → from (lower-⌜⌝ q g s) (ℚo.<-resp-≈ refl (eq ⟩∘⟨refl) (to (lower-⌜⌝ p g s) m)))
  (λ g s m → from (upper-⌜⌝ q g s) (ℚo.<-resp-≈ (eq ⟩∘⟨refl) refl (to (upper-⌜⌝ p g s) m)))

------------------------------------------------------------------------
-- ⌜_⌝ᴰ preserves + and ·

⌜⌝-+ : ∀ (p q : Γ ⇒ Qᶜ) → ⌜ p ⌝ᴰ +ᴰ ⌜ q ⌝ᴰ ≈ ⌜ p ℚ.+ q ⌝ᴰ
⌜⌝-+ p q = ℝᴰ-incl lw up
  where
  lw : Lo (⌜ p ⌝ᴰ +ᴰ ⌜ q ⌝ᴰ) ⊆ Lo ⌜ p ℚ.+ q ⌝ᴰ
  lw {D} g s m = go (Sum-elim (Lo ⌜ p ⌝ᴰ) (Lo ⌜ q ⌝ᴰ) g s (to (lower-+ ⌜ p ⌝ᴰ ⌜ q ⌝ᴰ g s) m))
    where
    go : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
           (⟨ g ∘ cover c , r ⟩ ⊩ Lo ⌜ p ⌝ᴰ × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ Lo ⌜ q ⌝ᴰ) →
         ⟨ g , s ⟩ ⊩ Lo ⌜ p ℚ.+ q ⌝ᴰ
    go (c , r , a , b) = from (lower-⌜⌝ (p ℚ.+ q) g s) (<ℚ-local c
      (ℚo.<-resp-≈ (solve 2 (λ R S → R :+ (S :- R) := S) refl r (s ∘ cover c))
                   (⟺ (ℚ.∘-+ p q (g ∘ cover c)) ○ sym-assoc)
        (QB.add-< (to (lower-⌜⌝ p (g ∘ cover c) r) a)
                  (to (lower-⌜⌝ q (g ∘ cover c) (s ∘ cover c ℚ.- r)) b))))
      where open RS (Γ′ c)

  up : Up (⌜ p ⌝ᴰ +ᴰ ⌜ q ⌝ᴰ) ⊆ Up ⌜ p ℚ.+ q ⌝ᴰ
  up {D} g s m = go (Sum-elim (Up ⌜ p ⌝ᴰ) (Up ⌜ q ⌝ᴰ) g s (to (upper-+ ⌜ p ⌝ᴰ ⌜ q ⌝ᴰ g s) m))
    where
    go : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
           (⟨ g ∘ cover c , r ⟩ ⊩ Up ⌜ p ⌝ᴰ × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ Up ⌜ q ⌝ᴰ) →
         ⟨ g , s ⟩ ⊩ Up ⌜ p ℚ.+ q ⌝ᴰ
    go (c , r , a , b) = from (upper-⌜⌝ (p ℚ.+ q) g s) (<ℚ-local c
      (ℚo.<-resp-≈ (⟺ (ℚ.∘-+ p q (g ∘ cover c)) ○ sym-assoc)
                   (solve 2 (λ R S → R :+ (S :- R) := S) refl r (s ∘ cover c))
        (QB.add-< (to (upper-⌜⌝ p (g ∘ cover c) r) a)
                  (to (upper-⌜⌝ q (g ∘ cover c) (s ∘ cover c ℚ.- r)) b))))
      where open RS (Γ′ c)

⌜⌝-· : ∀ (p q : Γ ⇒ Qᶜ) → ⌜ p ⌝ᴰ ·ᴰ ⌜ q ⌝ᴰ ≈ ⌜ p ℚ.· q ⌝ᴰ
⌜⌝-· p q = ℝᴰ-incl lw up
  where
  Lp Up′ Lq Uq : Sub (_ ×ᶜ Qᶜ)
  Lp = Lo ⌜ p ⌝ᴰ
  Up′ = Up ⌜ p ⌝ᴰ
  Lq = Lo ⌜ q ⌝ᴰ
  Uq = Up ⌜ q ⌝ᴰ

  pq : ∀ {D} (g : D ⇒ _) {E} (C : E ⇒ D) → p ∘ (g ∘ C) ℚ.· q ∘ (g ∘ C) ≈ ((p ℚ.· q) ∘ g) ∘ C
  pq g C = ⟺ (ℚ.∘-· p q (g ∘ C)) ○ sym-assoc

  lw : Lo (⌜ p ⌝ᴰ ·ᴰ ⌜ q ⌝ᴰ) ⊆ Lo ⌜ p ℚ.· q ⌝ᴰ
  lw {D} g s m = go (Lower.Mul-elim Lp Up′ Lq Uq g s (to (lower-· ⌜ p ⌝ᴰ ⌜ q ⌝ᴰ g s) m))
    where
    go : Σ[ c ∈ Cover D ] Σ[ B ∈ Box Lp Up′ Lq Uq (g ∘ cover c) ] Below (s ∘ cover c) B →
         ⟨ g , s ⟩ ⊩ Lo ⌜ p ℚ.· q ⌝ᴰ
    go (c , box a b c′ d a∈ b∈ c∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
      from (lower-⌜⌝ (p ℚ.· q) g s) (<ℚ-local c (ℚo.<-resp-≈ refl (pq g (cover c))
        (QB.interior-lo (to (lower-⌜⌝ p (g ∘ cover c) a) a∈) (to (upper-⌜⌝ p (g ∘ cover c) b) b∈)
                        (to (lower-⌜⌝ q (g ∘ cover c) c′) c∈) (to (upper-⌜⌝ q (g ∘ cover c) d) d∈)
                        p₁ p₂ p₃ p₄)))

  up : Up (⌜ p ⌝ᴰ ·ᴰ ⌜ q ⌝ᴰ) ⊆ Up ⌜ p ℚ.· q ⌝ᴰ
  up {D} g s m = go (Upper.Mul-elim Lp Up′ Lq Uq g s (to (upper-· ⌜ p ⌝ᴰ ⌜ q ⌝ᴰ g s) m))
    where
    go : Σ[ c ∈ Cover D ] Σ[ B ∈ Box Lp Up′ Lq Uq (g ∘ cover c) ] Above (s ∘ cover c) B →
         ⟨ g , s ⟩ ⊩ Up ⌜ p ℚ.· q ⌝ᴰ
    go (c , box a b c′ d a∈ b∈ c∈ d∈ , (p₁ , p₂) , (p₃ , p₄)) =
      from (upper-⌜⌝ (p ℚ.· q) g s) (<ℚ-local c (ℚo.<-resp-≈ (pq g (cover c)) refl
        (QB.interior-hi (to (lower-⌜⌝ p (g ∘ cover c) a) a∈) (to (upper-⌜⌝ p (g ∘ cover c) b) b∈)
                        (to (lower-⌜⌝ q (g ∘ cover c) c′) c∈) (to (upper-⌜⌝ q (g ∘ cover c) d) d∈)
                        p₁ p₂ p₃ p₄)))

------------------------------------------------------------------------
-- The ring object

zeroᴰ oneᴰ : ⊤ ⇒ ℝᴰ
zeroᴰ = ⌜ ℚ.zero ⌝ᴰ
oneᴰ = ⌜ ℚ.one ⌝ᴰ

0ᴰ! : zeroᴰ ∘ ! {Γ} ≈ ⌜ ℚ.0# ⌝ᴰ
0ᴰ! = ⌜⌝-∘ ℚ.zero !

1ᴰ! : oneᴰ ∘ ! {Γ} ≈ ⌜ ℚ.1# ⌝ᴰ
1ᴰ! = ⌜⌝-∘ ℚ.one !

private
  +v = +ᴰ-via-add
  ·v = ·ᴰ-via-mul
  -v = -ᴰ-via-neg

  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ _⊗_ : Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ → Γ ⇒ ℝᴰ
  x ⊕ y = addᴰ ∘ ⟨ x , y ⟩
  x ⊗ y = mulᴰ ∘ ⟨ x , y ⟩

  ·ᴰ-identityʳ : ∀ (x : Γ ⇒ ℝᴰ) → x ·ᴰ ⌜ ℚ.1# ⌝ᴰ ≈ x
  ·ᴰ-identityʳ x = ·ᴰ-comm x ⌜ ℚ.1# ⌝ᴰ ○ ·ᴰ-identityˡ x

------------------------------------------------------------------------
-- The ring laws at generalised elements, through addᴰ, mulᴰ and negᴰ

+ᵉ-assoc : ∀ (x y z : Γ ⇒ ℝᴰ) → (x ⊕ y) ⊕ z ≈ x ⊕ (y ⊕ z)
+ᵉ-assoc x y z = +v (x ⊕ y) z ○ +ᴰ-cong (+v x y) refl ○ +ᴰ-assoc x y z
                 ○ ⟺ (+v x (y ⊕ z) ○ +ᴰ-cong refl (+v y z))

+ᵉ-identityˡ : ∀ (x : Γ ⇒ ℝᴰ) → zeroᴰ ∘ ! ⊕ x ≈ x
+ᵉ-identityˡ x = +v (zeroᴰ ∘ !) x ○ +ᴰ-cong 0ᴰ! refl ○ +ᴰ-identityˡ x

+ᵉ-identityʳ : ∀ (x : Γ ⇒ ℝᴰ) → x ⊕ zeroᴰ ∘ ! ≈ x
+ᵉ-identityʳ x = +v x (zeroᴰ ∘ !) ○ +ᴰ-cong refl 0ᴰ! ○ +ᴰ-identityʳ x

-ᵉ-inverseˡ : ∀ (x : Γ ⇒ ℝᴰ) → negᴰ ∘ x ⊕ x ≈ zeroᴰ ∘ !
-ᵉ-inverseˡ x = +v (negᴰ ∘ x) x ○ +ᴰ-cong (-v x) refl ○ +ᴰ-inverseˡ x ○ ⟺ 0ᴰ!

-ᵉ-inverseʳ : ∀ (x : Γ ⇒ ℝᴰ) → x ⊕ negᴰ ∘ x ≈ zeroᴰ ∘ !
-ᵉ-inverseʳ x = +v x (negᴰ ∘ x) ○ +ᴰ-cong refl (-v x) ○ +ᴰ-inverseʳ x ○ ⟺ 0ᴰ!

·ᵉ-assoc : ∀ (x y z : Γ ⇒ ℝᴰ) → (x ⊗ y) ⊗ z ≈ x ⊗ (y ⊗ z)
·ᵉ-assoc x y z = ·v (x ⊗ y) z ○ ·ᴰ-cong (·v x y) refl ○ ·ᴰ-assoc x y z
                 ○ ⟺ (·v x (y ⊗ z) ○ ·ᴰ-cong refl (·v y z))

·ᵉ-identityˡ : ∀ (x : Γ ⇒ ℝᴰ) → oneᴰ ∘ ! ⊗ x ≈ x
·ᵉ-identityˡ x = ·v (oneᴰ ∘ !) x ○ ·ᴰ-cong 1ᴰ! refl ○ ·ᴰ-identityˡ x

·ᵉ-identityʳ : ∀ (x : Γ ⇒ ℝᴰ) → x ⊗ oneᴰ ∘ ! ≈ x
·ᵉ-identityʳ x = ·v x (oneᴰ ∘ !) ○ ·ᴰ-cong refl 1ᴰ! ○ ·ᴰ-identityʳ x

+ᵉ-comm : ∀ (x y : Γ ⇒ ℝᴰ) → x ⊕ y ≈ y ⊕ x
+ᵉ-comm x y = +v x y ○ +ᴰ-comm x y ○ ⟺ (+v y x)

·ᵉ-comm : ∀ (x y : Γ ⇒ ℝᴰ) → x ⊗ y ≈ y ⊗ x
·ᵉ-comm x y = ·v x y ○ ·ᴰ-comm x y ○ ⟺ (·v y x)

·ᵉ-distribˡ : ∀ (x y z : Γ ⇒ ℝᴰ) → x ⊗ (y ⊕ z) ≈ x ⊗ y ⊕ x ⊗ z
·ᵉ-distribˡ x y z = ·v x (y ⊕ z) ○ ·ᴰ-cong refl (+v y z) ○ ·ᴰ-distribˡ x y z
                    ○ ⟺ (+v (x ⊗ y) (x ⊗ z) ○ +ᴰ-cong (·v x y) (·v x z))

laws : ElementLaws addᴰ mulᴰ zeroᴰ oneᴰ negᴰ
laws = record
  { +-assoc     = +ᵉ-assoc
  ; +-identityˡ = +ᵉ-identityˡ
  ; +-identityʳ = +ᵉ-identityʳ
  ; -‿inverseˡ  = -ᵉ-inverseˡ
  ; -‿inverseʳ  = -ᵉ-inverseʳ
  ; ·-assoc     = ·ᵉ-assoc
  ; ·-identityˡ = ·ᵉ-identityˡ
  ; ·-identityʳ = ·ᵉ-identityʳ
  ; +-comm      = +ᵉ-comm
  ; ·-comm      = ·ᵉ-comm
  ; distribˡ    = ·ᵉ-distribˡ
  }

ringᴰ : CommutativeRing
ringᴰ = record
  { Carrier = ℝᴰ
  ; isCommutativeRing = fromElementLaws addᴰ mulᴰ zeroᴰ oneᴰ negᴰ laws
  }

------------------------------------------------------------------------
-- The rationals as a ring map

⌜id⌝ : ∀ (q : Γ ⇒ Qᶜ) → ⌜ id ⌝ᴰ ∘ q ≈ ⌜ q ⌝ᴰ
⌜id⌝ q = ⌜⌝-∘ id q ○ ⌜⌝-cong identityˡ

⌜⌝⇒ : CommutativeRing⇒ ℚ ringᴰ
⌜⌝⇒ = elementHom ⌜ id ⌝ᴰ
  (λ x y → ⌜id⌝ (x ℚ.+ y) ○ ⟺ (⌜⌝-+ x y) ○ ⟺ (+v _ _ ○ +ᴰ-cong (⌜id⌝ x) (⌜id⌝ y)))
  (λ x y → ⌜id⌝ (x ℚ.· y) ○ ⟺ (⌜⌝-· x y) ○ ⟺ (·v _ _ ○ ·ᴰ-cong (⌜id⌝ x) (⌜id⌝ y)))
  (⌜id⌝ ℚ.zero)
  (⌜id⌝ ℚ.one)
