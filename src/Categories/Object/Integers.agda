{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- The integers object Z = N + N in a regular extensive category with a
-- PNNO: i₁ n is n and i₂ n is -(n + 1).
--
-- No quotient is taken. Operations go through differences of naturals:
-- toDiff : Z ⇒ N × N picks the representative (n , 0) or (0 , n + 1),
-- fromDiff : N × N ⇒ Z normalises a - b by comparing a and b (a test
-- into 𝟚), and fromDiff ∘ toDiff = id. Two differences have the same
-- normal form iff a + d = c + b (fromDiff-≈), so ring laws on Z follow
-- from semiring laws on N. Z is a commutative ring object (M3), with a
-- decidable strict order.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Integers
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (_⇔_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive

import Categories.Object.NaturalNumbers.Order
module ℕ = Categories.Object.NaturalNumbers.Order regular extensive pnno
open ℕ using (cartesian; N; z; s; 𝟚; true; false; if_then_else_; not; trueₛ)

open import Categories.Object.CommutativeRing cartesian

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; swap; _⁂_) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open Cocartesian (Extensive.cocartesian extensive) using (i₁; i₂; [_,_]) renaming (_+_ to _⊕_)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- The object and its normal forms

Z : Obj
Z = N ⊕ N

-- The inclusion of N, and n ↦ -(n + 1).
fromℕ : N ⇒ Z
fromℕ = i₁

negsuc : N ⇒ Z
negsuc = i₂

-- The canonical representative as a difference (a , b), meaning a - b.
toDiff : Z ⇒ N ×ᶜ N
toDiff = [ ⟨ id , ℕ.zero ⟩ , ⟨ ℕ.zero , s ⟩ ]

-- The normal form of a - b.
fromDiff : N ×ᶜ N ⇒ Z
fromDiff = if π₂ ℕ.≤? π₁ then i₁ ∘ (π₁ ℕ.∸ π₂) else (i₂ ∘ ℕ.pred ∘ (π₂ ℕ.∸ π₁))

-- The two components of the representative, at generalised elements.
dpos dneg : Γ ⇒ Z → Γ ⇒ N
dpos x = π₁ ∘ toDiff ∘ x
dneg x = π₂ ∘ toDiff ∘ x

fromDiff∘toDiff : fromDiff ∘ toDiff ≈ id
fromDiff∘toDiff = {!!}

-- The normal form identifies exactly the equal differences.
fromDiff-≈ : ∀ {a b c d : Γ ⇒ N} →
             fromDiff ∘ ⟨ a , b ⟩ ≈ fromDiff ∘ ⟨ c , d ⟩ ⇔ a ℕ.+ d ≈ c ℕ.+ b
fromDiff-≈ = {!!}

-- The representative of the normal form is an equal difference.
toDiff∘fromDiff : ∀ (a b : Γ ⇒ N) →
                  dpos (fromDiff ∘ ⟨ a , b ⟩) ℕ.+ b ≈ a ℕ.+ dneg (fromDiff ∘ ⟨ a , b ⟩)
toDiff∘fromDiff = {!!}

------------------------------------------------------------------------
-- The ring operations, point-free

addᶻ mulᶻ : Z ×ᶜ Z ⇒ Z
addᶻ = fromDiff ∘ ⟨ dpos π₁ ℕ.+ dpos π₂ , dneg π₁ ℕ.+ dneg π₂ ⟩
mulᶻ = fromDiff ∘ ⟨ dpos π₁ ℕ.· dpos π₂ ℕ.+ dneg π₁ ℕ.· dneg π₂
                  , dpos π₁ ℕ.· dneg π₂ ℕ.+ dneg π₁ ℕ.· dpos π₂ ⟩

negᶻ : Z ⇒ Z
negᶻ = fromDiff ∘ swap ∘ toDiff

zeroᶻ oneᶻ : ⊤ ⇒ Z
zeroᶻ = i₁ ∘ z
oneᶻ  = i₁ ∘ s ∘ z

isCommutativeRing : IsCommutativeRing Z
isCommutativeRing = record
  { +-isGroup = record
    { isMonoid = record
      { μ = addᶻ ; η = zeroᶻ
      ; assoc = {!!} ; identityˡ = {!!} ; identityʳ = {!!}
      }
    ; ι = negᶻ ; inverseˡ = {!!} ; inverseʳ = {!!}
    }
  ; ·-isMonoid = record
    { μ = mulᶻ ; η = oneᶻ
    ; assoc = {!!} ; identityˡ = {!!} ; identityʳ = {!!}
    }
  ; +-comm   = {!!}
  ; ·-comm   = {!!}
  ; distribˡ = {!!}
  }

ℤ : CommutativeRing
ℤ = record { Carrier = Z ; isCommutativeRing = isCommutativeRing }

open CommutativeRing ℤ public
  using (_+_; _·_; -_; _-_; 0#; 1#; homRing; ∘-+; ∘-·; ∘--; ∘-0; ∘-1)

------------------------------------------------------------------------
-- Operations on normal forms (the working lemmas)

+-diff : ∀ (a b c d : Γ ⇒ N) →
         fromDiff ∘ ⟨ a , b ⟩ + fromDiff ∘ ⟨ c , d ⟩ ≈ fromDiff ∘ ⟨ a ℕ.+ c , b ℕ.+ d ⟩
+-diff = {!!}

·-diff : ∀ (a b c d : Γ ⇒ N) →
         fromDiff ∘ ⟨ a , b ⟩ · fromDiff ∘ ⟨ c , d ⟩ ≈
         fromDiff ∘ ⟨ a ℕ.· c ℕ.+ b ℕ.· d , a ℕ.· d ℕ.+ b ℕ.· c ⟩
·-diff = {!!}

-‿diff : ∀ (a b : Γ ⇒ N) → - (fromDiff ∘ ⟨ a , b ⟩) ≈ fromDiff ∘ ⟨ b , a ⟩
-‿diff = {!!}

------------------------------------------------------------------------
-- N inside Z

fromℕ-+ : ∀ (m n : Γ ⇒ N) → fromℕ ∘ (m ℕ.+ n) ≈ fromℕ ∘ m + fromℕ ∘ n
fromℕ-+ = {!!}

fromℕ-· : ∀ (m n : Γ ⇒ N) → fromℕ ∘ (m ℕ.· n) ≈ fromℕ ∘ m · fromℕ ∘ n
fromℕ-· = {!!}

fromℕ-0 : fromℕ ∘ ℕ.zero ≈ 0# {Γ}
fromℕ-0 = {!!}

fromℕ-1 : fromℕ ∘ ℕ.one ≈ 1# {Γ}
fromℕ-1 = {!!}

fromℕ-injective : ∀ {m n : Γ ⇒ N} → fromℕ ∘ m ≈ fromℕ ∘ n → m ≈ n
fromℕ-injective = {!!}

------------------------------------------------------------------------
-- Order: x < y iff y - x is positive, i.e. of the form fromℕ (n + 1).

pos? nonneg? : Z ⇒ 𝟚
pos?    = [ not ℕ.isZero , false ]
nonneg? = [ true , false ]

<ₛ ≤ₛ′ : Sub (Z ×ᶜ Z)
<ₛ  = (pos? ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩) ^* trueₛ
≤ₛ′ = (nonneg? ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩) ^* trueₛ

infix 4 _<_ _≤_

_<_ _≤_ : (x y : Γ ⇒ Z) → Set _
x < y = ⟨ x , y ⟩ ⊩ <ₛ
x ≤ y = ⟨ x , y ⟩ ⊩ ≤ₛ′

<-stable : ∀ {x y : Γ ⇒ Z} (g : Δ ⇒ Γ) → x < y → x ∘ g < y ∘ g
<-stable = {!!}

<-irrefl : ∀ {x : Γ ⇒ Z} → x < x → IsInitial Γ
<-irrefl = {!!}

<-asym : ∀ {x y : Γ ⇒ Z} → x < y → y < x → IsInitial Γ
<-asym = {!!}

<-trans : ∀ {x y z : Γ ⇒ Z} → x < y → y < z → x < z
<-trans = {!!}

≤-antisym : ∀ {x y : Γ ⇒ Z} → x ≤ y → y ≤ x → x ≈ y
≤-antisym = {!!}

-- Decidability: the stage splits into x < y and y ≤ x.
compare : ∀ (x y : Γ ⇒ Z) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
compare = {!!}

≟-split : ∀ (x y : Γ ⇒ Z) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c ≈ y ∘ e₁ c × (x ∘ e₂ c < y ∘ e₂ c ⊎ y ∘ e₂ c < x ∘ e₂ c))
≟-split = {!!}

0<1 : 0# {⊤} < 1#
0<1 = {!!}

+-mono-< : ∀ {x y : Γ ⇒ Z} (z : Γ ⇒ Z) → x < y → x + z < y + z
+-mono-< = {!!}

·-pos : ∀ {x y : Γ ⇒ Z} → 0# < x → 0# < y → 0# < x · y
·-pos = {!!}

-- Cancellation of a positive factor (needed for fractions).
·-cancel-pos : ∀ {x y c : Γ ⇒ Z} → 0# < c → x · c ≈ y · c → x ≈ y
·-cancel-pos = {!!}

fromℕ-suc-pos : ∀ (n : Γ ⇒ N) → 0# < fromℕ ∘ ℕ.suc n
fromℕ-suc-pos = {!!}

-- Absolute value and sign, for normalising fractions.
abs : Z ⇒ N
abs = [ id , s ]

abs-fromℕ : ∀ (n : Γ ⇒ N) → abs ∘ fromℕ ∘ n ≈ n
abs-fromℕ = {!!}
