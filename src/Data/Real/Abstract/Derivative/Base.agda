{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Uniform derivatives on a compact interval [l , u], after Bishop–Bridges,
-- Constructive Analysis, ch. 2 §6 (and Bridges–Vîță, Techniques of
-- Constructive Analysis, §2.3), over an ordered Heyting field with a
-- pseudo-ordered lattice (for  ∣ x ∣ = x ⊔ - x).
--
--   IsDerivative l u f f′   with modulus ω : ℕ → ℕ  and, for all
--       n and x y ∈ [l , u],
--       ∣ x - y ∣ ≤ 1/[1+ ω n ]  →
--       ∣ f y - f x - f′ x * (y - x) ∣ ≤ 1/[1+ n ] * ∣ y - x ∣
--
-- It is a definition over the field, not a structure, so every model
-- gets it.  Congruence of f and f′ is NOT a field: only the values on
-- [l , u] matter, and none of the proofs moves a function across ≈ in
-- its argument; the lemmas that transport a derivative along a
-- pointwise ≈ on [l , u] are in Data.Real.Abstract.Derivative.Rules
-- (derivative-resp-f, derivative-resp-f′).
--
-- The remainder r x y = f y - f x - f′ x * (y - x) is the instance of the
-- notion  IsSmall l u r  ("r x y is o(y - x), uniformly"), and
-- IsLip l u K r says r x y is locally K-Lipschitz in y - x; the calculus
-- of both is in Data.Real.Abstract.Derivative.Small.
--
-- Uniqueness: on [l , u] with l < u, derivatives of one function agree.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Abstract.Derivative.Base
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary.Negation using (¬_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; small-modulus)
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]≤1; 1/[1+]-anti)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb-<)
open IsPseudoOrderedLattice L using (x⊓y≤x; x⊓y≤y)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

infix 4 _∈[_,_]

-- x ∈ [ l , u ]
record _∈[_,_] (x l u : A) : Set ℓ₃ where
  constructor mk∈
  field
    lo : l ≤ x
    hi : x ≤ u

-- The remainder of the first-order expansion of f at x, evaluated at y.
remainder : (A → A) → (A → A) → A → A → A
remainder f f′ x y = (f y - f x) - (f′ x * (y - x))

-- r x y = o (y - x) uniformly on [ l , u ].
record IsSmall (l u : A) (r : A → A → A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ ω n ] →
          ∣ r x y ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)

-- ∣ r x y ∣ ≤ K * ∣ y - x ∣ for x, y ∈ [ l , u ] with ∣ x - y ∣ ≤ 1/[1+ w ].
record IsLip (l u : A) (K : ℕ) (r : A → A → A) : Set (a ⊔ˡ ℓ₃) where
  field
    w   : ℕ
    est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ w ] →
          ∣ r x y ∣ ≤ (fromℕ K * ∣ y - x ∣)

record IsDerivative (l u : A) (f f′ : A → A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ ω n ] →
          ∣ (f y - f x) - (f′ x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)

derivative⇒small : ∀ {l u f f′} → IsDerivative l u f f′ → IsSmall l u (remainder f f′)
derivative⇒small D = record { ω = IsDerivative.ω D ; est = IsDerivative.est D }

small⇒derivative : ∀ {l u f f′} → IsSmall l u (remainder f f′) → IsDerivative l u f f′
small⇒derivative S = record { ω = IsSmall.ω S ; est = IsSmall.est S }

-- A derivative bounded by K makes f locally (K + 1)-Lipschitz.
derivative⇒lip : ∀ {l u f f′} K → IsDerivative l u f f′ →
                 (∀ x → x ∈[ l , u ] → ∣ f′ x ∣ ≤ fromℕ K) →
                 IsLip l u (suc K) (λ x y → f y - f x)
derivative⇒lip {l} {u} {f} {f′} K D bd = record { w = IsDerivative.ω D 0 ; est = est }
  where
  est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ IsDerivative.ω D 0 ] →
        ∣ f y - f x ∣ ≤ (fromℕ (suc K) * ∣ y - x ∣)
  est x y x∈ y∈ h = ≤-respʳ-≈ e2 bound
    where
    e2 : ((1# * ∣ y - x ∣) + (fromℕ K * ∣ y - x ∣)) ≈ (fromℕ (suc K) * ∣ y - x ∣)
    e2 = solve 2 (λ p q → con (+ 1) :* q :+ p :* q := (con (+ 1) :+ p) :* q) refl (fromℕ K) ∣ y - x ∣

    remB : ∣ remainder f f′ x y ∣ ≤ (1# * ∣ y - x ∣)
    remB = ≤-trans {∣ remainder f f′ x y ∣} {1/[1+ 0 ] * ∣ y - x ∣} {1# * ∣ y - x ∣}
             (IsDerivative.est D 0 x y x∈ y∈ h)
             (*-mono-≤-nonneg (0≤∣x∣ (y - x)) (1/[1+]≤1 0))

    linB : ∣ f′ x * (y - x) ∣ ≤ (fromℕ K * ∣ y - x ∣)
    linB = ∣*∣≤ (bd x x∈) ≤-refl

    e : (f y - f x) ≈ (remainder f f′ x y + (f′ x * (y - x)))
    e = solve 5 (λ fy fx p y x → fy :- fx := (fy :- fx) :- p :* (y :- x) :+ p :* (y :- x)) refl (f y) (f x) (f′ x) y x

    bound : ∣ f y - f x ∣ ≤ ((1# * ∣ y - x ∣) + (fromℕ K * ∣ y - x ∣))
    bound = ∣∣≤-resp-≈ (sym e) (∣+∣≤ remB linB)

------------------------------------------------------------------------
-- Uniqueness

private
  step-facts : ∀ {x y h δ} → 0# < h → h ≤ δ → ((y - x) ≈ h ⊎ (y - x) ≈ (- h)) →
               (0# < ∣ y - x ∣) × (∣ x - y ∣ ≤ δ)
  step-facts {x} {y} {h} {δ} 0<h h≤δ s =
    <-respʳ-≈ (sym ab) (<-≤-trans {0#} {h} {∣ h ∣} 0<h (x≤∣x∣ h))
    , ≤-respˡ-≈ (sym (trans (∣x-y∣≈∣y-x∣ x y) ab))
        (≤-trans {∣ h ∣} {h} {δ} (∣∣≤-nonneg (<⇒≤ 0<h)) h≤δ)
    where
    ab : ∣ y - x ∣ ≈ ∣ h ∣
    ab = [ (λ p → ∣∣-cong p) , (λ p → trans (∣∣-cong p) (∣-x∣≈∣x∣ h)) ]′ s

  -- a point of [ l , u ] at a positive distance, at most δ, from x
  point-near : ∀ {l u x δ} → l < u → x ∈[ l , u ] → 0# < δ →
               Σ[ y ∈ A ] (y ∈[ l , u ] × (0# < ∣ y - x ∣) × (∣ x - y ∣ ≤ δ))
  point-near {l} {u} {x} {δ} l<u x∈ 0<δ = [ left , right ]′ (cotrans l<u x)
    where
    left : l < x → Σ[ y ∈ A ] (y ∈[ l , u ] × (0# < ∣ y - x ∣) × (∣ x - y ∣ ≤ δ))
    left l<x = (x - h) , mk∈ lo hi , step-facts 0<h h≤δ (inj₂ e₃)
      where
      h : A
      h = (x - l) ⊓ δ

      0<h : 0# < h
      0<h = ⊓-glb-< (Equivalence.to y<x⇔0<x-y l<x) 0<δ

      h≤x-l : h ≤ (x - l)
      h≤x-l = x⊓y≤x (x - l) δ

      h≤δ : h ≤ δ
      h≤δ = x⊓y≤y (x - l) δ

      e₁ : ((x - l) - h) ≈ ((x - h) - l)
      e₁ = solve 3 (λ x l h → (x :- l) :- h := (x :- h) :- l) refl x l h

      e₂ : h ≈ (x - (x - h))
      e₂ = solve 2 (λ x h → h := x :- (x :- h)) refl x h

      e₃ : ((x - h) - x) ≈ (- h)
      e₃ = solve 2 (λ x h → (x :- h) :- x := :- h) refl x h

      lo : l ≤ (x - h)
      lo = 0≤-⇒≤ {l} {x - h} (≤-respʳ-≈ e₁ (≤⇒0≤- h≤x-l))

      hi : (x - h) ≤ u
      hi = ≤-trans {x - h} {x} {u} (0≤-⇒≤ {x - h} {x} (≤-respʳ-≈ e₂ (<⇒≤ 0<h))) (_∈[_,_].hi x∈)

    right : x < u → Σ[ y ∈ A ] (y ∈[ l , u ] × (0# < ∣ y - x ∣) × (∣ x - y ∣ ≤ δ))
    right x<u = (x + h) , mk∈ lo hi , step-facts 0<h h≤δ (inj₁ (sym e₁))
      where
      h : A
      h = (u - x) ⊓ δ

      0<h : 0# < h
      0<h = ⊓-glb-< (Equivalence.to y<x⇔0<x-y x<u) 0<δ

      h≤u-x : h ≤ (u - x)
      h≤u-x = x⊓y≤x (u - x) δ

      h≤δ : h ≤ δ
      h≤δ = x⊓y≤y (u - x) δ

      e₁ : h ≈ ((x + h) - x)
      e₁ = solve 2 (λ x h → h := (x :+ h) :- x) refl x h

      e₂ : ((u - x) - h) ≈ (u - (x + h))
      e₂ = solve 3 (λ u x h → (u :- x) :- h := u :- (x :+ h)) refl u x h

      lo : l ≤ (x + h)
      lo = ≤-trans {l} {x} {x + h} (_∈[_,_].lo x∈) (0≤-⇒≤ {x} {x + h} (≤-respʳ-≈ e₁ (<⇒≤ 0<h)))

      hi : (x + h) ≤ u
      hi = 0≤-⇒≤ {x + h} {u} (≤-respʳ-≈ e₂ (≤⇒0≤- h≤u-x))

  cancel-≤ : ∀ {t c d} → 0# < d → (t * d) ≤ (c * d) → t ≤ c
  cancel-≤ {t} {c} {d} 0<d h c<t = h (*-mono-<-pos 0<d c<t)

  -- ∣ f′ x - g′ x ∣ ≤ 2/(n+1), from a point near x
  from-point : ∀ {l u f f′ g′ x} (D₁ : IsDerivative l u f f′) (D₂ : IsDerivative l u f g′) →
               x ∈[ l , u ] → ∀ n {y} → y ∈[ l , u ] → 0# < ∣ y - x ∣ →
               ∣ x - y ∣ ≤ 1/[1+ IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n ] →
               ∣ f′ x - g′ x ∣ ≤ (1/[1+ n ] + 1/[1+ n ])
  from-point {l} {u} {f} {f′} {g′} {x} D₁ D₂ x∈ n {y} y∈ 0<D near =
    cancel-≤ 0<D (≤-respʳ-≈ (sym (proj₂ distrib ∣ y - x ∣ (1/[1+ n ]) (1/[1+ n ]))) s₂)
    where
    n₁ : ∣ x - y ∣ ≤ 1/[1+ IsDerivative.ω D₁ n ]
    n₁ = ≤-trans {∣ x - y ∣} {1/[1+ IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n ]} {1/[1+ IsDerivative.ω D₁ n ]}
           near (1/[1+]-anti {IsDerivative.ω D₁ n} {IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n} (ℕP.m≤m+n (IsDerivative.ω D₁ n) (IsDerivative.ω D₂ n)))

    n₂ : ∣ x - y ∣ ≤ 1/[1+ IsDerivative.ω D₂ n ]
    n₂ = ≤-trans {∣ x - y ∣} {1/[1+ IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n ]} {1/[1+ IsDerivative.ω D₂ n ]}
           near (1/[1+]-anti {IsDerivative.ω D₂ n} {IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n} (ℕP.m≤n+m (IsDerivative.ω D₂ n) (IsDerivative.ω D₁ n)))

    E₁ : ∣ (f y - f x) - (f′ x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    E₁ = IsDerivative.est D₁ n x y x∈ y∈ n₁

    E₂ : ∣ (f y - f x) - (g′ x * (y - x)) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    E₂ = IsDerivative.est D₂ n x y x∈ y∈ n₂

    eq₁ : (((f y - f x) - (g′ x * (y - x))) - ((f y - f x) - (f′ x * (y - x)))) ≈ ((f′ x - g′ x) * (y - x))
    eq₁ = solve 6 (λ fy fx p q y x → ((fy :- fx) :- q :* (y :- x)) :- ((fy :- fx) :- p :* (y :- x)) := (p :- q) :* (y :- x))
            refl (f y) (f x) (f′ x) (g′ x) y x

    s₁ : ∣ (f′ x - g′ x) * (y - x) ∣ ≤ ((1/[1+ n ] * ∣ y - x ∣) + (1/[1+ n ] * ∣ y - x ∣))
    s₁ = ∣∣≤-resp-≈ eq₁ (∣-∣≤ E₂ E₁)

    s₂ : (∣ f′ x - g′ x ∣ * ∣ y - x ∣) ≤ ((1/[1+ n ] * ∣ y - x ∣) + (1/[1+ n ] * ∣ y - x ∣))
    s₂ = ≤-respˡ-≈ (∣x*y∣≈∣x∣*∣y∣ (f′ x - g′ x) (y - x)) s₁

derivative-unique : IsArchimedean → ∀ {l u f f′ g′} → l < u →
                    IsDerivative l u f f′ → IsDerivative l u f g′ →
                    ∀ {x} → x ∈[ l , u ] → f′ x ≈ g′ x
derivative-unique arch {l} {u} {f} {f′} {g′} l<u D₁ D₂ {x} x∈ = ≤-antisym g≮f f≮g
  where
  bound-n : ∀ n → ∣ f′ x - g′ x ∣ ≤ (1/[1+ n ] + 1/[1+ n ])
  bound-n n = go (point-near l<u x∈ (0<1/[1+] (IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n)))
    where
    go : (Σ[ y ∈ A ] (y ∈[ l , u ] × (0# < ∣ y - x ∣) × (∣ x - y ∣ ≤ 1/[1+ IsDerivative.ω D₁ n ℕ.+ IsDerivative.ω D₂ n ]))) →
         ∣ f′ x - g′ x ∣ ≤ (1/[1+ n ] + 1/[1+ n ])
    go (y , y∈ , 0<D , near) = from-point D₁ D₂ x∈ n y∈ 0<D near

  g≮f : ¬ (g′ x < f′ x)
  g≮f g<f = ∣∣≤-lower (bound-n (proj₁ m)) (proj₂ m)
    where
    m = small-modulus arch (Equivalence.to (y<x⇔0<x-y {f′ x} {g′ x}) g<f)

  f≮g : ¬ (f′ x < g′ x)
  f≮g f<g = ≤-respˡ-≈ e (∣∣≤-upper (bound-n (proj₁ m))) (proj₂ m)
    where
    m = small-modulus arch (Equivalence.to (y<x⇔0<x-y {g′ x} {f′ x}) f<g)

    e : (- (f′ x - g′ x)) ≈ (g′ x - f′ x)
    e = solve 2 (λ p q → :- (p :- q) := q :- p) refl (f′ x) (g′ x)
