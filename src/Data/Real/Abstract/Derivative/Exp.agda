{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- exp′ = exp on every compact interval [ l , u ], for a natural
-- exponential (Data.Real.Abstract.Exp.Natural).  With  d = y - x,
--
--   exp y - exp x - exp x * d  =  exp x * (exp d - 1 - d),
--
-- and the two bounds of the natural exponential,  1 + d ≤ exp d  and
-- exp d * (1 - d) ≤ 1,  give  0 ≤ exp d - 1 - d  and
-- (exp d - 1 - d) * (1 - d) ≤ d * d, hence
-- exp d - 1 - d ≤ 2 * d * d  for  ∣ d ∣ ≤ 1/2.
-- The bound on exp x over [ l , u ] is exp u (monotonicity), made natural by
-- the Archimedean property.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module Data.Real.Abstract.Derivative.Exp
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Small F L
import Data.Real.Abstract.Exp.Natural as Natural

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module _ {exp : Op₁ A} (N : IsNaturalExp F exp) where

  open IsNaturalExp N
  open Natural.Properties N
  open import Data.Real.Abstract.Exp.Properties isExp using (exp-pos; exp-mono-≤)

  private
    e0≈1 : 1/[1+ 0 ] ≈ 1#
    e0≈1 = trans (sym (*-identityˡ 1/[1+ 0 ]))
             (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

    half1 : (1/[1+ 1 ] + 1/[1+ 1 ]) ≈ 1#
    half1 = trans (1/[1+]-half 0) e0≈1

    -- ∣ d ∣ ≤ 1/(2n+2) gives  exp d - 1 - d ≤ 2 d² ≤ 1/(n+1) ∣ d ∣
    core : ∀ n d → ∣ d ∣ ≤ 1/[1+ n ⊗ 1 ] → ∣ (exp d - 1#) - d ∣ ≤ (1/[1+ n ] * ∣ d ∣)
    core n d hd = begin
      ∣ t ∣
        ≤⟨ ∣∣≤-nonneg 0≤t ⟩
      t
        ≈˘⟨ eqt ⟩
      (1/[1+ 1 ] * t) * F2
        ≤⟨ *-mono-≤-nonneg (<⇒≤ (0<fromℕ-suc 1)) e1t ⟩
      (d * d) * F2
        ≤⟨ *-mono-≤-nonneg (<⇒≤ (0<fromℕ-suc 1)) (≤-trans {d * d} {∣ d * d ∣} {∣ d ∣ * ∣ d ∣} (x≤∣x∣ (d * d)) (∣*∣≤ {d} {d} {∣ d ∣} {∣ d ∣} ≤-refl ≤-refl)) ⟩
      (∣ d ∣ * ∣ d ∣) * F2
        ≤⟨ *-mono-≤-nonneg (<⇒≤ (0<fromℕ-suc 1)) (*-mono-≤-nonneg (0≤∣x∣ d) hd) ⟩
      (1/[1+ n ⊗ 1 ] * ∣ d ∣) * F2
        ≈⟨ solve 3 (λ e x f → (e :* x) :* f := (f :* e) :* x) refl (1/[1+ n ⊗ 1 ]) ∣ d ∣ F2 ⟩
      (F2 * 1/[1+ n ⊗ 1 ]) * ∣ d ∣
        ≈⟨ *-cong (1/[1+]-⊗ n 1) refl ⟩
      1/[1+ n ] * ∣ d ∣
        ∎
      where
      t F2 : A
      t = (exp d - 1#) - d
      F2 = fromℕ 2

      d≤E1 : d ≤ 1/[1+ 1 ]
      d≤E1 = ≤-trans {d} {∣ d ∣} {1/[1+ 1 ]} (x≤∣x∣ d)
               (≤-trans {∣ d ∣} {1/[1+ n ⊗ 1 ]} {1/[1+ 1 ]} hd (1/[1+]-anti {1} {n ⊗ 1} (s≤s z≤n)))

      E1≤1-d : 1/[1+ 1 ] ≤ (1# - d)
      E1≤1-d = 0≤-⇒≤ {1/[1+ 1 ]} {1# - d} (≤-respʳ-≈ eq (≤⇒0≤- d≤E1))
        where
        eq : (1/[1+ 1 ] - d) ≈ ((1# - d) - 1/[1+ 1 ])
        eq = trans (solve 2 (λ e d → e :- d := ((e :+ e) :- d) :- e) refl (1/[1+ 1 ]) d)
                   (+-cong (+-cong half1 refl) refl)

      0≤t : 0# ≤ t
      0≤t = ≤-respʳ-≈ (solve 2 (λ e d → e :- (con (+ 1) :+ d) := (e :- con (+ 1)) :- d) refl (exp d) d)
              (≤⇒0≤- (1+≤exp d))

      tb : (t * (1# - d)) ≤ (d * d)
      tb = begin
        t * (1# - d)
          ≈⟨ solve 2 (λ e d → ((e :- con (+ 1)) :- d) :* (con (+ 1) :- d)
                        := (e :* (con (+ 1) :- d)) :+ ((d :* d) :- con (+ 1))) refl (exp d) d ⟩
        (exp d * (1# - d)) + ((d * d) - 1#)
          ≤⟨ +-mono-≤ ((d * d) - 1#) (exp*[1-x]≤1 d) ⟩
        1# + ((d * d) - 1#)
          ≈⟨ solve 1 (λ q → con (+ 1) :+ (q :- con (+ 1)) := q) refl (d * d) ⟩
        d * d
          ∎

      e1t : (1/[1+ 1 ] * t) ≤ (d * d)
      e1t = begin
        1/[1+ 1 ] * t
          ≤⟨ *-mono-≤-nonneg 0≤t E1≤1-d ⟩
        (1# - d) * t
          ≈⟨ *-comm (1# - d) t ⟩
        t * (1# - d)
          ≤⟨ tb ⟩
        d * d
          ∎

      eqt : ((1/[1+ 1 ] * t) * F2) ≈ t
      eqt = trans (solve 3 (λ e t f → (e :* t) :* f := (f :* e) :* t) refl (1/[1+ 1 ]) t F2)
                  (trans (*-cong (1/[1+]-inverse 1) refl) (*-identityˡ t))

    S₀ : ∀ {l u} → IsSmall l u (λ x y → (exp (y - x) - 1#) - (y - x))
    S₀ = record
      { ω   = λ n → n ⊗ 1
      ; est = λ n x y _ _ h → core n (y - x) (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) h)
      }

    ey : ∀ x y → exp y ≈ (exp x * exp (y - x))
    ey x y = trans (exp-cong (solve 2 (λ x y → y := x :+ (y :- x)) refl x y)) (exp-+ x (y - x))

  -- with an explicit natural bound on exp over [ l , u ]
  exp-derivative-bounded : ∀ {l u} K → (∀ x → x ∈[ l , u ] → exp x ≤ fromℕ K) →
                           IsDerivative l u exp exp
  exp-derivative-bounded {l} {u} K bd = small⇒derivative
    (small-≈ (λ x y _ _ →
       trans (sym (solve 3 (λ ex ed d → ((ex :* ed) :- ex) :- ex :* d := ex :* ((ed :- con (+ 1)) :- d)) refl (exp x) (exp (y - x)) (y - x)))
             (+-cong (+-cong (sym (ey x y)) refl) refl))
       (small-* {k = λ x _ → exp x} K
          (λ x _ x∈ _ → ∣∣≤-mono (∣∣≤-nonneg (<⇒≤ (exp-pos x))) (bd x x∈)) S₀))

  exp-derivative : IsArchimedean → ∀ l u → IsDerivative l u exp exp
  exp-derivative arch l u = exp-derivative-bounded (proj₁ b)
    (λ x x∈ → ≤-trans {exp x} {exp u} {fromℕ (proj₁ b)} (exp-mono-≤ (_∈[_,_].hi x∈)) (proj₂ b))
    where
    b = bound-ℕ arch (exp u)
