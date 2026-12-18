{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Derivatives of powers, square roots and n-th roots, over an Archimedean
-- ordered Heyting field with a pseudo-ordered lattice.
--
--   derivative-sq    (t * t)′ = t + t on every [ l , u ]  (no bounds: the remainder
--                    is (y - x) * (y - x), a product of two Lipschitz maps)
--   derivative-pow   (t ^ suc n)′ = fromℕ (suc n) * t ^ n  for l < u, by induction
--                    with the bound-free product rule
--   sqrt-derivative  √′ = 1 / (2 √ x) on [ a , b ] with 0 < a, by specification
--                    g′ x * (√ x + √ x) ≈ 1#
--   root-derivative  the same for the (suc n)-th root, a < b,
--                    g′ x * (fromℕ (suc n) * (r x ^ n)) ≈ 1#
--
-- Both roots come from the inverse rule (Derivative.Inverse) for f = t ^ suc n
-- on [ r a , r b ]: f is strictly increasing there (Root.Existence on [ 0 , r b ],
-- restricted), f′ t = (n + 1) t ^ n ≥ (r a) ^ n > 0 and r maps [ a , b ] into
-- [ r a , r b ] with  r x ^ suc n ≈ x.  Nothing is assumed about how the root is
-- constructed (any IsSqrt, any IsRoot).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Root.Structures using (IsSqrt; IsRoot)

module Data.Real.Abstract.Derivative.Elementary.Root
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (small-ℕ; 1≤fromℕ-suc)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Small F L using (small-≈; small-lip; lip-id)
open import Data.Real.Abstract.Derivative.Rules F L using (derivative-id; derivative-resp-f′; derivative-resp-f)
open import Data.Real.Abstract.Derivative.BoundFree F L using (derivative-*′)
open import Data.Real.Abstract.Derivative.Inverse F L using (inverse-derivative; strictly-increasing-mono)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing; reflect-<)
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Root.Power F L using (^-nonneg; ^-pos; ^-mono-≤)
open import Data.Real.Abstract.Root.Properties F L
  using (root-mono-≤; 0<root; IsSqrt⇒IsRoot; ^2≈*; √-mono-≤; 0<√)
open import Data.Real.Abstract.Root.Existence F L using (pow-strictly-increasing; sq-strictly-increasing)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

derivative-sq : ∀ {l u} → IsDerivative l u (λ x → x * x) (λ x → x + x)
derivative-sq {l} {u} = small⇒derivative
  (small-≈ (λ x y _ _ →
     solve 2 (λ x y → (y :- x) :* (y :- x) := (y :* y :- x :* x) :- (x :+ x) :* (y :- x)) refl x y)
     (small-lip (lip-id {l} {u}) (lip-id {l} {u})))

derivative-pow : IsArchimedean → ∀ {l u} → l < u → ∀ n →
                 IsDerivative l u (λ t → t ^ suc n) (λ t → fromℕ (suc n) * (t ^ n))
derivative-pow arch {l} {u} l<u zero =
  derivative-resp-f′ (λ x _ → sym (trans (*-cong (+-identityʳ 1#) refl) (*-identityˡ (x ^ 0))))
    (derivative-resp-f (λ x _ → sym (*-identityʳ x)) (derivative-id {l} {u}))
derivative-pow arch {l} {u} l<u (suc n) =
  derivative-resp-f′
    (λ x _ → solve 3 (λ x Q S → (con (+ 1) :* (x :* Q)) :+ x :* ((con (+ 1) :+ S) :* Q)
                                := (con (+ 1) :+ (con (+ 1) :+ S)) :* (x :* Q))
               refl x (x ^ n) (fromℕ n))
    (derivative-*′ arch l<u (derivative-id {l} {u}) (derivative-pow arch l<u n))

sqrt-derivative : IsArchimedean → ∀ {√_} → IsSqrt F L √_ → ∀ {a b} → 0# < a → ∀ {g′} →
                  (∀ x → x ∈[ a , b ] → (g′ x * ((√ x) + (√ x))) ≈ 1#) → IsDerivative a b √_ g′
sqrt-derivative arch {√_} S {a} {b} 0<a {g′} spec =
  inverse-derivative arch {l = √ a} {u = √ b} {c = a} {d = b} {f = λ t → t * t} {f′ = λ t → t + t} {g = √_} {g′ = g′}
    (strictly-increasing-mono (√-nonneg a) ≤-refl (sq-strictly-increasing arch (√-nonneg b)))
    derivative-sq (proj₁ mb) lb gmaps ginv spec
  where
  open IsSqrt S using (√-nonneg; √-square)

  mb : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ (√ a))
  mb = small-ℕ arch (0<√ S 0<a)

  lb : ∀ t → t ∈[ √ a , √ b ] → 1/[1+ proj₁ mb ] ≤ (t + t)
  lb t t∈ = ≤-trans {1/[1+ proj₁ mb ]} {√ a} {t + t} (proj₂ mb)
              (≤-trans {√ a} {t} {t + t} (_∈[_,_].lo t∈) (≤-addʳ (≤-trans {0#} {√ a} {t} (√-nonneg a) (_∈[_,_].lo t∈))))

  gmaps : ∀ y → y ∈[ a , b ] → (√ y) ∈[ √ a , √ b ]
  gmaps y y∈ = mk∈ (√-mono-≤ S (_∈[_,_].lo y∈)) (√-mono-≤ S (_∈[_,_].hi y∈))

  ginv : ∀ y → y ∈[ a , b ] → ((√ y) * (√ y)) ≈ y
  ginv y y∈ = √-square (<⇒≤ (<-≤-trans 0<a (_∈[_,_].lo y∈)))

root-derivative : IsArchimedean → ∀ {n r} → IsRoot F L n r → ∀ {a b} → 0# < a → a < b → ∀ {g′} →
                  (∀ x → x ∈[ a , b ] → (g′ x * (fromℕ (suc n) * ((r x) ^ n))) ≈ 1#) → IsDerivative a b r g′
root-derivative arch {n} {r} R {a} {b} 0<a a<b {g′} spec =
  inverse-derivative arch {l = r a} {u = r b} {c = a} {d = b}
    {f = λ t → t ^ suc n} {f′ = λ t → fromℕ (suc n) * (t ^ n)} {g = r} {g′ = g′}
    S (derivative-pow arch ra<rb n) (proj₁ mb) lb gmaps ginv spec
  where
  open IsRoot R using (root-nonneg; root-pow)

  0≤a : 0# ≤ a
  0≤a = <⇒≤ 0<a

  0≤b : 0# ≤ b
  0≤b = <⇒≤ (<-trans 0<a a<b)

  ra≤rb : r a ≤ r b
  ra≤rb = root-mono-≤ R (<⇒≤ a<b)

  S₀ : IsStrictlyIncreasing 0# (r b) (λ t → t ^ suc n)
  S₀ = pow-strictly-increasing arch (root-nonneg b) n

  S : IsStrictlyIncreasing (r a) (r b) (λ t → t ^ suc n)
  S = strictly-increasing-mono (root-nonneg a) ≤-refl S₀

  ra<rb : r a < r b
  ra<rb = reflect-< arch S₀ {r b} {r a} (mk∈ (root-nonneg b) ≤-refl) (mk∈ (root-nonneg a) ra≤rb)
            (<-respˡ-≈ (sym (root-pow 0≤a)) (<-respʳ-≈ (sym (root-pow 0≤b)) a<b))

  mb : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ ((r a) ^ n))
  mb = small-ℕ arch (^-pos n (0<root R 0<a))

  lb : ∀ t → t ∈[ r a , r b ] → 1/[1+ proj₁ mb ] ≤ (fromℕ (suc n) * (t ^ n))
  lb t t∈ = ≤-trans {1/[1+ proj₁ mb ]} {(r a) ^ n} {fromℕ (suc n) * (t ^ n)} (proj₂ mb)
              (≤-trans {(r a) ^ n} {t ^ n} {fromℕ (suc n) * (t ^ n)}
                (^-mono-≤ n (root-nonneg a) (_∈[_,_].lo t∈))
                (≤-respˡ-≈ (*-identityˡ (t ^ n))
                  (*-mono-≤-nonneg (^-nonneg n (≤-trans {0#} {r a} {t} (root-nonneg a) (_∈[_,_].lo t∈))) (1≤fromℕ-suc n))))

  gmaps : ∀ y → y ∈[ a , b ] → (r y) ∈[ r a , r b ]
  gmaps y y∈ = mk∈ (root-mono-≤ R (_∈[_,_].lo y∈)) (root-mono-≤ R (_∈[_,_].hi y∈))

  ginv : ∀ y → y ∈[ a , b ] → ((r y) ^ suc n) ≈ y
  ginv y y∈ = root-pow (<⇒≤ (<-≤-trans 0<a (_∈[_,_].lo y∈)))
