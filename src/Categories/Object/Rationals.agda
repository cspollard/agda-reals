{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- The rationals object Q in a regular extensive category with a PNNO,
-- as reduced fractions; Q is a (discrete) ordered field object (M3).
--
-- A fraction is p / (q + 1), an element of Frac = Z × N. Division with
-- remainder and Euclid's gcd are defined by bounded recursion (the
-- fuel q + 1 bounds the number of Euclid steps), and reduce divides
-- numerator and denominator by their gcd. Q is the equaliser of reduce
-- and id: the reduced fractions. As reduce is idempotent it factors
-- through Q, giving norm : Frac ⇒ Q with norm ∘ ι = id. So Q is a
-- retract of Frac and no quotient is needed: norm f = norm g iff f and
-- g are equal as fractions (cross-multiplication, norm-≈), and the field
-- laws on Q follow from the ring laws on Z.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Rationals
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Function.Bundles using (_⇔_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Diagram.Equalizer 𝒞 using (Equalizer; IsEqualizer)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive

import Categories.Object.Integers
module ℤ = Categories.Object.Integers regular extensive pnno
module ℕ = ℤ.ℕ
open ℕ using (N; s; 𝟚; if_then_else_)
open ℤ using (Z; fromℕ; abs; nonneg?)

open Category 𝒞
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- Division with remainder, and gcd, on N

-- (d , n) ↦ (n div (d + 1) , n mod (d + 1)), by recursion on n.
divmod : N ×ᶜ N ⇒ N ×ᶜ N
divmod = ℕ.rec ⟨ ℕ.zero , ℕ.zero ⟩
  (if π₂ ∘ π₂ ℕ.≟ π₁ then ⟨ s ∘ π₁ ∘ π₂ , ℕ.zero ⟩ else ⟨ π₁ ∘ π₂ , s ∘ π₂ ∘ π₂ ⟩)

-- quot d n = n div (d + 1),  rem d n = n mod (d + 1).
quot rem : (d n : Γ ⇒ N) → Γ ⇒ N
quot d n = π₁ ∘ divmod ∘ ⟨ d , n ⟩
rem  d n = π₂ ∘ divmod ∘ ⟨ d , n ⟩

divmod-correct : ∀ (d n : Γ ⇒ N) → n ≈ quot d n ℕ.· ℕ.suc d ℕ.+ rem d n
divmod-correct = {!!}

rem-< : ∀ (d n : Γ ⇒ N) → rem d n ℕ.< ℕ.suc d
rem-< = {!!}

-- One Euclid step (a , b) ↦ (b , a mod b), stopping at b = 0.
euclidStep : N ×ᶜ N ⇒ N ×ᶜ N
euclidStep = if π₂ ℕ.≟ ℕ.zero then id else ⟨ π₂ , rem (ℕ.pred ∘ π₂) π₁ ⟩

-- b + 1 steps suffice: the second component strictly decreases.
gcd : N ×ᶜ N ⇒ N
gcd = π₁ ∘ ℕ.rec id (euclidStep ∘ π₂) ∘ ⟨ id , s ∘ π₂ ⟩

infix 4 _∣_

_∣_ : (a b : Γ ⇒ N) → Set (ℓ ⊔ e)
_∣_ {Γ} a b = Σ[ k ∈ Γ ⇒ N ] b ≈ k ℕ.· a

gcd-∣ˡ : ∀ (a b : Γ ⇒ N) → gcd ∘ ⟨ a , b ⟩ ∣ a
gcd-∣ˡ = {!!}

gcd-∣ʳ : ∀ (a b : Γ ⇒ N) → gcd ∘ ⟨ a , b ⟩ ∣ b
gcd-∣ʳ = {!!}

gcd-greatest : ∀ {a b c : Γ ⇒ N} → c ∣ a → c ∣ b → c ∣ gcd ∘ ⟨ a , b ⟩
gcd-greatest = {!!}

-- The gcd with a positive number is positive.
gcd-suc : ∀ (a b : Γ ⇒ N) →
          gcd ∘ ⟨ a , ℕ.suc b ⟩ ≈ ℕ.suc (ℕ.pred ∘ gcd ∘ ⟨ a , ℕ.suc b ⟩)
gcd-suc = {!!}

------------------------------------------------------------------------
-- Fractions p / (q + 1)

Frac : Obj
Frac = Z ×ᶜ N

num den : Γ ⇒ Frac → Γ ⇒ Z
num f = π₁ ∘ f
den f = fromℕ ∘ s ∘ π₂ ∘ f

-- Equality of fractions.
infix 4 _~_

_~_ : (f g : Γ ⇒ Frac) → Set e
f ~ g = num f ℤ.· den g ≈ num g ℤ.· den f

~-refl : ∀ {f : Γ ⇒ Frac} → f ~ f
~-refl = {!!}

~-sym : ∀ {f g : Γ ⇒ Frac} → f ~ g → g ~ f
~-sym = {!!}

-- Needs cancellation of the positive denominator.
~-trans : ∀ {f g h : Γ ⇒ Frac} → f ~ g → g ~ h → f ~ h
~-trans = {!!}

~-stable : ∀ {f g : Γ ⇒ Frac} (k : Δ ⇒ Γ) → f ~ g → f ∘ k ~ g ∘ k
~-stable = {!!}

-- Divide numerator and denominator by their gcd.
reduce : Frac ⇒ Frac
reduce = ⟨ if nonneg? ∘ π₁ then fromℕ ∘ a′ else (ℤ.- (fromℕ ∘ a′)) , ℕ.pred ∘ b′ ⟩
  where
  g′ a′ b′ : Frac ⇒ N
  g′ = ℕ.pred ∘ gcd ∘ ⟨ abs ∘ π₁ , s ∘ π₂ ⟩
  a′ = quot g′ (abs ∘ π₁)
  b′ = quot g′ (s ∘ π₂)

reduce-idem : reduce ∘ reduce ≈ id ∘ reduce
reduce-idem = {!!}

reduce-~ : ∀ (f : Γ ⇒ Frac) → reduce ∘ f ~ f
reduce-~ = {!!}

-- The normal form theorem: equal fractions reduce to the same one.
-- (⇐ is uniqueness of reduced forms, from gcd-greatest.)
reduce-≈ : ∀ {f g : Γ ⇒ Frac} → reduce ∘ f ≈ reduce ∘ g ⇔ f ~ g
reduce-≈ = {!!}

------------------------------------------------------------------------
-- The object

private
  module E = Equalizer (FinitelyComplete.equalizer (Regular.finitely-complete regular) reduce id)
  module IE = IsEqualizer E.isEqualizer

Q : Obj
Q = E.obj

-- The underlying reduced fraction.
ι : Q ⇒ Frac
ι = E.arr

norm : Frac ⇒ Q
norm = IE.equalize reduce-idem

ι∘norm : ι ∘ norm ≈ reduce
ι∘norm = {!!}

norm∘ι : norm ∘ ι ≈ id
norm∘ι = {!!}

norm-≈ : ∀ {f g : Γ ⇒ Frac} → norm ∘ f ≈ norm ∘ g ⇔ f ~ g
norm-≈ = {!!}

------------------------------------------------------------------------
-- Arithmetic of fractions, point-free

addF mulF : Frac ×ᶜ Frac ⇒ Frac
addF = ⟨ num π₁ ℤ.· den π₂ ℤ.+ num π₂ ℤ.· den π₁
       , ℕ.pred ∘ (s ∘ π₂ ∘ π₁ ℕ.· s ∘ π₂ ∘ π₂) ⟩
mulF = ⟨ num π₁ ℤ.· num π₂ , ℕ.pred ∘ (s ∘ π₂ ∘ π₁ ℕ.· s ∘ π₂ ∘ π₂) ⟩

negF : Frac ⇒ Frac
negF = ⟨ ℤ.- π₁ , π₂ ⟩

-- (p / (q + 1))⁻¹ = ± (q + 1) / |p|; junk (0) at p = 0.
invF : Frac ⇒ Frac
invF = ⟨ if nonneg? ∘ π₁ then fromℕ ∘ s ∘ π₂ else (ℤ.- (fromℕ ∘ s ∘ π₂))
       , ℕ.pred ∘ abs ∘ π₁ ⟩

addF-~ : ∀ {f f′ g g′ : Γ ⇒ Frac} → f ~ f′ → g ~ g′ → addF ∘ ⟨ f , g ⟩ ~ addF ∘ ⟨ f′ , g′ ⟩
addF-~ = {!!}

mulF-~ : ∀ {f f′ g g′ : Γ ⇒ Frac} → f ~ f′ → g ~ g′ → mulF ∘ ⟨ f , g ⟩ ~ mulF ∘ ⟨ f′ , g′ ⟩
mulF-~ = {!!}

negF-~ : ∀ {f f′ : Γ ⇒ Frac} → f ~ f′ → negF ∘ f ~ negF ∘ f′
negF-~ = {!!}

------------------------------------------------------------------------
-- The ring

addQ mulQ : Q ×ᶜ Q ⇒ Q
addQ = norm ∘ addF ∘ (ι ⁂ ι)
mulQ = norm ∘ mulF ∘ (ι ⁂ ι)

negQ invQ : Q ⇒ Q
negQ = norm ∘ negF ∘ ι
invQ = norm ∘ invF ∘ ι

zeroQ oneQ : ⊤ ⇒ Q
zeroQ = norm ∘ ⟨ ℤ.0# , ℕ.zero ⟩
oneQ  = norm ∘ ⟨ ℤ.1# , ℕ.zero ⟩

isCommutativeRing : IsCommutativeRing Q
isCommutativeRing = record
  { +-isGroup = record
    { isMonoid = record
      { μ = addQ ; η = zeroQ
      ; assoc = {!!} ; identityˡ = {!!} ; identityʳ = {!!}
      }
    ; ι = negQ ; inverseˡ = {!!} ; inverseʳ = {!!}
    }
  ; ·-isMonoid = record
    { μ = mulQ ; η = oneQ
    ; assoc = {!!} ; identityˡ = {!!} ; identityʳ = {!!}
    }
  ; +-comm   = {!!}
  ; ·-comm   = {!!}
  ; distribˡ = {!!}
  }

ℚ-ring : CommutativeRing
ℚ-ring = record { Carrier = Q ; isCommutativeRing = isCommutativeRing }

open CommutativeRing ℚ-ring public
  using (_+_; _·_; -_; _-_; 0#; 1#; homRing; ∘-+; ∘-·; ∘--; ∘-0; ∘-1)

------------------------------------------------------------------------
-- The order: p/a < r/b iff p · b < r · a in Z (denominators positive).

<ₛ : Sub (Q ×ᶜ Q)
<ₛ = ⟨ num (ι ∘ π₁) ℤ.· den (ι ∘ π₂) , num (ι ∘ π₂) ℤ.· den (ι ∘ π₁) ⟩ ^* ℤ.<ₛ

isOrderedField : IsOrderedField ℚ-ring
isOrderedField = record
  { <ₛ           = <ₛ
  ; <-asym       = {!!}
  ; <-cotrans    = {!!}
  ; ≤-antisym    = {!!}
  ; 0<1          = {!!}
  ; +-mono-<     = {!!}
  ; ·-pos        = {!!}
  ; #⇒invertible = {!!}
  ; invertible⇒# = {!!}
  }

ℚ : OrderedField
ℚ = record { commutativeRing = ℚ-ring ; isOrderedField = isOrderedField }

open OrderedField ℚ public using (_<_; _≤_; _#_)

------------------------------------------------------------------------
-- Q is discrete, and inverses are global

-- Equality is decidable: the stage splits into x = y and x # y.
≟-split : ∀ (x y : Γ ⇒ Q) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c ≈ y ∘ e₁ c × x ∘ e₂ c # y ∘ e₂ c)
≟-split = {!!}

-- The order is decidable.
compare : ∀ (x y : Γ ⇒ Q) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
compare = {!!}

inv-correct : ∀ {x : Γ ⇒ Q} → x # 0# → x · (invQ ∘ x) ≈ 1#
inv-correct = {!!}

------------------------------------------------------------------------
-- Z inside Q

fromℤ : Z ⇒ Q
fromℤ = norm ∘ ⟨ id , ℕ.zero ⟩

fromℤ⇒ : CommutativeRing⇒ ℤ.ℤ ℚ-ring
fromℤ⇒ = record
  { arr           = fromℤ
  ; preserves-add = {!!}
  ; preserves-mul = {!!}
  ; preserves-0   = {!!}
  ; preserves-1   = {!!}
  }

fromℤ-<⇔ : ∀ {m n : Γ ⇒ Z} → fromℤ ∘ m < fromℤ ∘ n ⇔ m ℤ.< n
fromℤ-<⇔ = {!!}

fromℤ-injective : ∀ {m n : Γ ⇒ Z} → fromℤ ∘ m ≈ fromℤ ∘ n → m ≈ n
fromℤ-injective = {!!}

-- Every fraction is a quotient of integers.
fraction : ∀ (x : Γ ⇒ Q) →
           x ≈ fromℤ ∘ num (ι ∘ x) · invQ ∘ fromℤ ∘ den (ι ∘ x)
fraction = {!!}

-- Archimedean: every rational is below some natural number.
archimedean : ∀ (x : Γ ⇒ Q) → Σ[ n ∈ Γ ⇒ N ] x < fromℤ ∘ fromℕ ∘ n
archimedean = {!!}

------------------------------------------------------------------------
-- Q is a rationals object: the initial ring object in which every
-- n + 1 is invertible. The map into R sends p/(q+1) ↦ p · (q+1)⁻¹.

open import Categories.Object.NumberObjects cartesian pnno
import Categories.Object.Integers.Universal
module ℤᵁ = Categories.Object.Integers.Universal regular extensive pnno

-- 1/(n+1)
recip : N ⇒ Q
recip = norm ∘ ⟨ ℤ.1# , id ⟩

positivesInvertible : PositivesInvertible ℚ-ring
positivesInvertible = recip , {!!}

module _ (R : CommutativeRing) ((r , r-inv) : PositivesInvertible R) where
  open CommutativeRing R using () renaming (mul to mulᴿ)

  toRing : Q ⇒ CommutativeRing.Carrier R
  toRing = mulᴿ ∘ ⟨ ℤᵁ.toRing R ∘ π₁ ∘ ι , r ∘ π₂ ∘ ι ⟩

  toRing⇒ : CommutativeRing⇒ ℚ-ring R
  toRing⇒ = record
    { arr           = toRing
    ; preserves-add = {!!}
    ; preserves-mul = {!!}
    ; preserves-0   = {!!}
    ; preserves-1   = {!!}
    }

-- Any ring map f out of Q is determined: f (p/(q+1)) · f (q+1) = f p,
-- and f (q+1) is invertible in R, being the image of an invertible.
toRing-unique : ∀ {R} (f g : CommutativeRing⇒ ℚ-ring R) → CommutativeRing⇒.arr f ≈ CommutativeRing⇒.arr g
toRing-unique = {!!}

isRationals : IsRationals ℚ-ring
isRationals = record
  { invertible = positivesInvertible
  ; hom        = toRing⇒
  ; unique     = toRing-unique
  }
