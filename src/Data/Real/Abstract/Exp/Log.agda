{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The logarithm as the exact inverse of a natural exponential
-- (PLAN.md M15c), over an Archimedean Cauchy-complete ordered Heyting
-- field with a pseudo-ordered lattice.
--
--   exp-gap, exp-lip   exp x * (y - x) ≤ exp y - exp x ≤ exp y * (y - x)
--                      (from 1 + h ≤ exp h and exp-+)
--   exp-strictly-increasing  exp is IsStrictlyIncreasing on every [ l , u ]:
--                      modulus of strict increase  m ⊗ n  where
--                      1/[1+ m ] ≤ exp l (exp x ≥ exp l > 0), Lipschitz
--                      constant a natural bound of exp u (lip⇒uc)
--   log-pt             for 0 < x, the point t with exp t ≈ x on
--                      [ - x⁻¹ , x ]: exp (- x⁻¹) ≤ x ≤ exp x, both from
--                      1 + h ≤ exp h; one exact-ivt on this x-dependent interval
--   module Logs arch C  log, isLog : IsLog F exp log; congruence and
--                      log-exp come from injectivity of exp, so the choice
--                      of interval is irrelevant (as for Root.Existence)
--   log-≤-x-1          log x ≤ x - 1
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp)

module Data.Real.Abstract.Exp.Log
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  {exp : Op₁ A} (N : IsNaturalExp F exp) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; bound-ℕ; small-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsLip)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous; lip⇒uc)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing; exact-ivt)
open import Data.Real.Abstract.Root.Power F L using (1/[1+]-mul)
open import Data.Real.Abstract.Exp.Structures using (IsLog)
open IsNaturalExp N
open import Data.Real.Abstract.Exp.Properties isExp
  using (exp-pos; exp-injective; exp-mono-≤; exp-reflects-≤; exp-neg-inverse)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- exp x * (y - x) ≤ exp y - exp x ≤ exp y * (y - x)

exp-gap : ∀ x y → (exp x * (y - x)) ≤ (exp y - exp x)
exp-gap x y = ≤-respˡ-≈ eq₁ (≤-respʳ-≈ eq₂ h₂)
  where
  e d : A
  e = exp x
  d = y - x

  h₁ : ((1# + d) * e) ≤ (exp d * e)
  h₁ = *-mono-≤-nonneg (<⇒≤ (exp-pos x)) (1+≤exp d)

  h₂ : (((1# + d) * e) - e) ≤ ((exp d * e) - e)
  h₂ = +-mono-≤ (- e) h₁

  eq₁ : (((1# + d) * e) - e) ≈ (e * d)
  eq₁ = solve 2 (λ e d → (con (+ 1) :+ d) :* e :- e := e :* d) refl e d

  eq₂ : ((exp d * e) - e) ≈ (exp y - exp x)
  eq₂ = +-cong (trans (sym (exp-+ d x)) (exp-cong (x-y+y≈x y x))) refl

exp-lip : ∀ x y → (exp y - exp x) ≤ (exp y * (y - x))
exp-lip x y = ≤-respˡ-≈ eq₁ (≤-respʳ-≈ eq₂ (-‿anti-≤ (exp-gap y x)))
  where
  eq₁ : (- (exp x - exp y)) ≈ (exp y - exp x)
  eq₁ = solve 2 (λ a b → :- (a :- b) := b :- a) refl (exp x) (exp y)

  eq₂ : (- (exp y * (x - y))) ≈ (exp y * (y - x))
  eq₂ = solve 3 (λ e x y → :- (e :* (x :- y)) := e :* (y :- x)) refl (exp y) x y

------------------------------------------------------------------------
-- exp is strictly increasing on every interval

exp-strictly-increasing : IsArchimedean → ∀ l u → IsStrictlyIncreasing l u exp
exp-strictly-increasing arch l u = record
  { cong   = exp-cong
  ; uc     = lip⇒uc K lipschitz
  ; ν      = λ n → m ⊗ n
  ; strict = strict′
  }
  where
  Kb : Σ[ K ∈ ℕ ] (exp u ≤ fromℕ K)
  Kb = bound-ℕ arch (exp u)

  K : ℕ
  K = proj₁ Kb

  mb : Σ[ m ∈ ℕ ] (1/[1+ m ] ≤ exp l)
  mb = small-ℕ arch (exp-pos l)

  m : ℕ
  m = proj₁ mb

  exp≤B : ∀ {q} → q ≤ u → exp q ≤ fromℕ (suc K)
  exp≤B {q} q≤u = ≤-trans {exp q} {exp u} {fromℕ (suc K)} (exp-mono-≤ q≤u)
                    (≤-trans {exp u} {fromℕ K} {fromℕ (suc K)} (proj₂ Kb) (fromℕ≤suc K))

  one-side : ∀ p q → q ≤ u → (exp q - exp p) ≤ (fromℕ (suc K) * ∣ q - p ∣)
  one-side p q q≤u =
    ≤-trans {exp q - exp p} {exp q * (q - p)} {fromℕ (suc K) * ∣ q - p ∣} (exp-lip p q)
      (≤-trans {exp q * (q - p)} {exp q * ∣ q - p ∣} {fromℕ (suc K) * ∣ q - p ∣}
         (*-mono-≤ˡ (<⇒≤ (exp-pos q)) (x≤∣x∣ (q - p)))
         (*-mono-≤-nonneg (0≤∣x∣ (q - p)) (exp≤B q≤u)))

  lipschitz : IsLip l u (suc K) (λ x y → exp y - exp x)
  lipschitz = record { w = 0 ; est = est }
    where
    est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ 0 ] →
          ∣ exp y - exp x ∣ ≤ (fromℕ (suc K) * ∣ y - x ∣)
    est x y x∈ y∈ _ = ∣∣≤-intro (one-side x y (_∈[_,_].hi y∈))
      (≤-respˡ-≈ (solve 2 (λ a b → a :- b := :- (b :- a)) refl (exp x) (exp y))
        (≤-respʳ-≈ (*-cong refl (∣x-y∣≈∣y-x∣ x y)) (one-side y x (_∈[_,_].hi x∈))))

  strict′ : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → 1/[1+ n ] ≤ (y - x) →
            1/[1+ m ⊗ n ] ≤ (exp y - exp x)
  strict′ n x y x∈ y∈ h =
    ≤-respˡ-≈ (sym (1/[1+]-mul m n))
      (≤-trans {1/[1+ m ] * 1/[1+ n ]} {exp x * (y - x)} {exp y - exp x}
        (≤-trans {1/[1+ m ] * 1/[1+ n ]} {exp x * 1/[1+ n ]} {exp x * (y - x)}
          (*-mono-≤-nonneg (<⇒≤ (0<1/[1+] n))
             (≤-trans {1/[1+ m ]} {exp l} {exp x} (proj₂ mb) (exp-mono-≤ (_∈[_,_].lo x∈))))
          (*-mono-≤ˡ (<⇒≤ (exp-pos x)) h))
        (exp-gap x y))

------------------------------------------------------------------------
-- Preimages of positives

-- exp (- x⁻¹) ≤ x ≤ exp x for 0 < x
exp-bounds : ∀ {x} (p : 0# < x) →
             exp (- (x ⁻¹[ 0<⇒#0 p ])) ≤ x × x ≤ exp x
exp-bounds {x} p = low , high
  where
  t : A
  t = x ⁻¹[ 0<⇒#0 p ]

  t≤exp : t ≤ exp t
  t≤exp = ≤-trans {t} {1# + t} {exp t}
            (≤-respˡ-≈ (+-identityˡ t) (+-mono-≤ t (<⇒≤ 0<1))) (1+≤exp t)

  et≤1 : (exp (- t) * t) ≤ 1#
  et≤1 = ≤-respʳ-≈ (trans (*-comm (exp (- t)) (exp t)) (exp-neg-inverse t))
           (*-mono-≤ˡ (<⇒≤ (exp-pos (- t))) t≤exp)

  low : exp (- t) ≤ x
  low = ≤-respˡ-≈ eq (≤-respʳ-≈ (*-identityˡ x) (*-mono-≤-nonneg (<⇒≤ p) et≤1))
    where
    eq : ((exp (- t) * t) * x) ≈ exp (- t)
    eq = trans (solve 3 (λ e t x → (e :* t) :* x := e :* (x :* t)) refl (exp (- t)) t x)
               (trans (*-cong refl (⁻¹-inverse (0<⇒#0 p))) (*-identityʳ (exp (- t))))

  high : x ≤ exp x
  high = ≤-trans {x} {1# + x} {exp x}
           (≤-respˡ-≈ (+-identityˡ x) (+-mono-≤ x (<⇒≤ 0<1))) (1+≤exp x)

module _ (arch : IsArchimedean) (C : IsCauchyComplete) where

  log-pt : ∀ {x} (p : 0# < x) →
           Σ[ t ∈ A ] (t ∈[ - (x ⁻¹[ 0<⇒#0 p ]) , x ] × (exp t ≈ x))
  log-pt {x} p = exact-ivt arch (exp-strictly-increasing arch (- (x ⁻¹[ 0<⇒#0 p ])) x) C l≤u lo hi
    where
    lo : exp (- (x ⁻¹[ 0<⇒#0 p ])) ≤ x
    lo = proj₁ (exp-bounds p)

    hi : x ≤ exp x
    hi = proj₂ (exp-bounds p)

    l≤u : (- (x ⁻¹[ 0<⇒#0 p ])) ≤ x
    l≤u = exp-reflects-≤ (≤-trans {exp (- (x ⁻¹[ 0<⇒#0 p ]))} {x} {exp x} lo hi)

  module Logs where

    log : (x : A) → 0# < x → A
    log x p = proj₁ (log-pt p)

    exp-log : ∀ {x} (p : 0# < x) → exp (log x p) ≈ x
    exp-log p = proj₂ (proj₂ (log-pt p))

    log-cong : ∀ {x y} → x ≈ y → (p : 0# < x) (q : 0# < y) → log x p ≈ log y q
    log-cong e p q = exp-injective (trans (exp-log p) (trans e (sym (exp-log q))))

    log-exp : ∀ x (p : 0# < exp x) → log (exp x) p ≈ x
    log-exp x p = exp-injective (exp-log p)

    isLog : IsLog F exp log
    isLog = record
      { isExp    = isExp
      ; log-cong = log-cong
      ; exp-log  = exp-log
      ; log-exp  = log-exp
      }

    -- 1 + log x ≤ exp (log x) = x
    log-≤-x-1 : ∀ x (p : 0# < x) → log x p ≤ (x - 1#)
    log-≤-x-1 x p =
      ≤-respˡ-≈ (solve 2 (λ a b → (a :+ b) :- a := b) refl 1# (log x p))
        (+-mono-≤ (- 1#) (≤-respʳ-≈ (exp-log p) (1+≤exp (log x p))))

  log-exists : Σ[ log ∈ ((x : A) → 0# < x → A) ] IsLog F exp log
  log-exists = Logs.log , Logs.isLog
