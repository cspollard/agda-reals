{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- A derivative bounded below by a positive constant makes f strictly
-- increasing (Bishop–Bridges, Constructive Analysis, ch. 2 §6), over an
-- Archimedean ordered Heyting field with a pseudo-ordered lattice.
--
--   derivative⇒strictly-increasing  l < u, f congruent, IsDerivative l u f f′ and
--       1/[1+ K ] ≤ f′ x on [ l , u ]  give  IsStrictlyIncreasing l u f,  with
--       modulus of increase  n ↦ n ⊗ (K ⊗ 1).
--
-- With c₂ = 1/[1+ K ⊗ 1 ] (half the lower bound) and ε = c₂ in the definition of
-- the derivative, one has  c₂ * (y - x) ≤ f y - f x  for  0 ≤ y - x ≤ 1/[1+ ω ]
-- (the remainder is at least - c₂ (y - x) and f′ x ≥ c₂ + c₂).  The estimate is
-- additive in the interval, so it holds for all x ≤ y in [ l , u ] by induction on
-- a grid x + k t of step t = 1/[1+ ω ⊗ 1 ] (cotransitivity of x + k t < x + (k + 1) t
-- at y, as in Continuity.Bounded).  Uniform continuity is derivative⇒uc.
-- The corollary  f⁻¹-derivative′  is the inverse rule without a hypothesis of strict
-- increase.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Derivative.Increasing
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Theorems F L using (derivative⇒uc)
open import Data.Real.Abstract.Derivative.Inverse F L using (f⁻¹-derivative)
open import Data.Real.Abstract.Inverse F L
open import Data.Real.Abstract.Root.Power F L using (1/[1+]-mul)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  abs-≈ : ∀ {h} → 0# ≤ h → ∣ h ∣ ≈ h
  abs-≈ {h} 0≤h = ≤-antisym (∣∣≤-nonneg 0≤h) (x≤∣x∣ h)

  -- c ≤ x ≤ c + d  gives  ∣ x - c ∣ ≤ d
  abs-near : ∀ {x c d} → c ≤ x → x ≤ (c + d) → ∣ x - c ∣ ≤ d
  abs-near {x} {c} {d} c≤x x≤c+d = ∣∣≤-intro up dn
    where
    up : (x - c) ≤ d
    up = 0≤-⇒≤ {x - c} {d} (≤-respʳ-≈ (solve 3 (λ c d x → (c :+ d) :- x := d :- (x :- c)) refl c d x) (≤⇒0≤- x≤c+d))

    0≤d : 0# ≤ d
    0≤d = ≤-trans {0#} {x - c} {d} (≤⇒0≤- c≤x) up

    dn : (- (x - c)) ≤ d
    dn = ≤-trans { - (x - c)} {0#} {d} (≤-respʳ-≈ -0≈0 (-‿anti-≤ (≤⇒0≤- c≤x))) 0≤d

module _ (arch : IsArchimedean) {l u : A} {f f′ : A → A} (D : IsDerivative l u f f′)
         (K : ℕ) (lb : ∀ x → x ∈[ l , u ] → 1/[1+ K ] ≤ f′ x) where

  open IsDerivative D renaming (ω to ωD; est to estD)

  private
    c₂ δ t : A
    c₂ = 1/[1+ K ⊗ 1 ]
    δ  = 1/[1+ ωD (K ⊗ 1) ]
    t  = 1/[1+ ωD (K ⊗ 1) ⊗ 1 ]

    0<t : 0# < t
    0<t = 0<1/[1+] (ωD (K ⊗ 1) ⊗ 1)

    0≤t : 0# ≤ t
    0≤t = <⇒≤ 0<t

    0≤c₂ : 0# ≤ c₂
    0≤c₂ = <⇒≤ (0<1/[1+] (K ⊗ 1))

    t+t≈δ : (t + t) ≈ δ
    t+t≈δ = 1/[1+]-half (ωD (K ⊗ 1))

    t≤δ : t ≤ δ
    t≤δ = ≤-trans {t} {t + t} {δ} (≤-addʳ 0≤t) (≤-reflexive t+t≈δ)

    lb′ : ∀ {x} → x ∈[ l , u ] → (c₂ + c₂) ≤ f′ x
    lb′ {x} x∈ = ≤-respˡ-≈ (sym (1/[1+]-half K)) (lb x x∈)

    -- the local estimate
    loc : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → ∣ x - y ∣ ≤ δ →
          (c₂ * (y - x)) ≤ (f y - f x)
    loc x y x∈ y∈ x≤y h = 0≤-⇒≤ {c₂ * (y - x)} {f y - f x}
      (≤-respʳ-≈ (solve 5 (λ c d fy fx p →
                     ((c :* d) :- (:- ((fy :- fx) :- p :* d))) :+ ((p :- (c :+ c)) :* d)
                     := (fy :- fx) :- c :* d)
                   refl c₂ (y - x) (f y) (f x) (f′ x))
         (0≤+0≤ (≤⇒0≤- (∣∣≤-upper E′)) (0≤*0≤ (≤⇒0≤- (lb′ x∈)) 0≤d)))
      where
      0≤d : 0# ≤ (y - x)
      0≤d = ≤⇒0≤- x≤y

      E′ : ∣ (f y - f x) - (f′ x * (y - x)) ∣ ≤ (c₂ * (y - x))
      E′ = ≤-respʳ-≈ (*-cong refl (abs-≈ 0≤d)) (estD (K ⊗ 1) x y x∈ y∈ h)

    pk : A → ℕ → A
    pk x k = x + (fromℕ k * t)

    pk-suc : ∀ x k → pk x (suc k) ≈ (pk x k + t)
    pk-suc x k = solve 3 (λ x fk t → x :+ (con (+ 1) :+ fk) :* t := (x :+ fk :* t) :+ t) refl x (fromℕ k) t

    pk-suc² : ∀ x k → pk x (suc (suc k)) ≈ (pk x k + (t + t))
    pk-suc² x k = solve 3 (λ x fk t → x :+ (con (+ 1) :+ (con (+ 1) :+ fk)) :* t := (x :+ fk :* t) :+ (t :+ t)) refl x (fromℕ k) t

    pk-0 : ∀ x → pk x 0 ≈ x
    pk-0 x = solve 2 (λ x t → x :+ con (+ 0) :* t := x) refl x t

    pk<pk : ∀ x k → pk x k < pk x (suc k)
    pk<pk x k = <-respʳ-≈ (sym (pk-suc x k)) (<-respˡ-≈ (+-identityʳ (pk x k)) (+-mono-<ˡ (pk x k) 0<t))

    x≤pk : ∀ x k → x ≤ pk x k
    x≤pk x k = ≤-addʳ (0≤*0≤ (0≤fromℕ k) 0≤t)

    global-k : ∀ {x} → x ∈[ l , u ] → ∀ k {y} → y ∈[ l , u ] → x ≤ y → y < pk x (suc k) →
               (c₂ * (y - x)) ≤ (f y - f x)
    global-k {x} x∈ zero {y} y∈ x≤y lt =
      loc x y x∈ y∈ x≤y
        (≤-trans {∣ x - y ∣} {t} {δ}
           (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ y x)
              (abs-near x≤y (≤-trans {y} {pk x 1} {x + t} (<⇒≤ lt)
                 (≤-trans {pk x 1} {pk x 0 + t} {x + t} (≤-reflexive (pk-suc x 0)) (≤-reflexive (+-cong (pk-0 x) refl))))))
           t≤δ)
    global-k {x} x∈ (suc k) {y} y∈ x≤y lt = [ right , left ]′ (cotrans (pk<pk x k) y)
      where
      left : y < pk x (suc k) → (c₂ * (y - x)) ≤ (f y - f x)
      left y<p = global-k x∈ k y∈ x≤y y<p

      right : pk x k < y → (c₂ * (y - x)) ≤ (f y - f x)
      right z<y = ≤-respˡ-≈ (solve 4 (λ c x y z → c :* (z :- x) :+ c :* (y :- z) := c :* (y :- x)) refl c₂ x y (pk x k))
                    (≤-respʳ-≈ (solve 3 (λ fy fx fz → (fz :- fx) :+ (fy :- fz) := fy :- fx) refl (f y) (f x) (f (pk x k)))
                       (+-mono-≤-≤ (global-k x∈ k z∈ (x≤pk x k) (pk<pk x k))
                                   (loc (pk x k) y z∈ y∈ (<⇒≤ z<y) near)))
        where
        z∈ : pk x k ∈[ l , u ]
        z∈ = mk∈ (≤-trans {l} {x} {pk x k} (_∈[_,_].lo x∈) (x≤pk x k)) (≤-trans {pk x k} {y} {u} (<⇒≤ z<y) (_∈[_,_].hi y∈))

        near : ∣ pk x k - y ∣ ≤ δ
        near = ≤-trans {∣ pk x k - y ∣} {t + t} {δ}
                 (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ y (pk x k))
                    (abs-near (<⇒≤ z<y) (≤-trans {y} {pk x (suc (suc k))} {pk x k + (t + t)} (<⇒≤ lt) (≤-reflexive (pk-suc² x k)))))
                 (≤-reflexive t+t≈δ)

    Nb : Σ[ N ∈ ℕ ] (((u - l) * fromℕ (suc (ωD (K ⊗ 1) ⊗ 1))) ≤ fromℕ N)
    Nb = bound-ℕ arch ((u - l) * fromℕ (suc (ωD (K ⊗ 1) ⊗ 1)))

    N : ℕ
    N = proj₁ Nb

    u-l≤Nt : (u - l) ≤ (fromℕ N * t)
    u-l≤Nt = ≤-respˡ-≈ (trans (solve 3 (λ d f t → (d :* f) :* t := d :* (f :* t)) refl (u - l) (fromℕ (suc (ωD (K ⊗ 1) ⊗ 1))) t)
                               (trans (*-cong refl (1/[1+]-inverse (ωD (K ⊗ 1) ⊗ 1))) (*-identityʳ (u - l))))
               (*-mono-≤-nonneg 0≤t (proj₂ Nb))

  global : ∀ {x} {y} → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → (c₂ * (y - x)) ≤ (f y - f x)
  global {x} {y} x∈ y∈ x≤y =
    global-k {x} x∈ N {y} y∈ x≤y
      (≤-<-trans {y} {pk x N} {pk x (suc N)} (0≤-⇒≤ {y} {pk x N} (≤-respʳ-≈ eq (≤⇒0≤- dN))) (pk<pk x N))
    where
    dN : (y - x) ≤ (fromℕ N * t)
    dN = ≤-trans {y - x} {u - l} {fromℕ N * t}
           (+-mono-≤-≤ (_∈[_,_].hi y∈) (-‿anti-≤ (_∈[_,_].lo x∈))) u-l≤Nt

    eq : ((fromℕ N * t) - (y - x)) ≈ (pk x N - y)
    eq = solve 4 (λ n t y x → n :* t :- (y :- x) := (x :+ n :* t) :- y) refl (fromℕ N) t y x

  derivative⇒strictly-increasing : l < u → (∀ {x y} → x ≈ y → f x ≈ f y) → IsStrictlyIncreasing l u f
  derivative⇒strictly-increasing l<u cong = record
    { cong   = cong
    ; uc     = derivative⇒uc arch l<u D
    ; ν      = λ n → n ⊗ (K ⊗ 1)
    ; strict = strict′
    }
    where
    strict′ : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → 1/[1+ n ] ≤ (y - x) →
              1/[1+ n ⊗ (K ⊗ 1) ] ≤ (f y - f x)
    strict′ n x y x∈ y∈ h =
      ≤-trans {1/[1+ n ⊗ (K ⊗ 1) ]} {c₂ * (y - x)} {f y - f x}
        (≤-trans {1/[1+ n ⊗ (K ⊗ 1) ]} {c₂ * 1/[1+ n ]} {c₂ * (y - x)}
           (≤-reflexive (trans (1/[1+]-mul n (K ⊗ 1)) (*-comm 1/[1+ n ] c₂)))
           (*-mono-≤ˡ 0≤c₂ h))
        (global x∈ y∈ (0≤-⇒≤ {x} {y} (≤-trans {0#} {1/[1+ n ]} {y - x} (<⇒≤ (0<1/[1+] n)) h)))

-- the inverse rule without a hypothesis of strict increase
module _ {l u : A} {f f′ : A → A} (arch : IsArchimedean) (C : IsCauchyComplete) (l<u : l < u)
         (cong : ∀ {x y} → x ≈ y → f x ≈ f y) (D : IsDerivative l u f f′)
         (K : ℕ) (lb : ∀ x → x ∈[ l , u ] → 1/[1+ K ] ≤ f′ x) where

  open Inverse arch C (<⇒≤ l<u) (derivative⇒strictly-increasing arch D K lb l<u cong) using (f⁻¹)

  f⁻¹-derivative′ : ∀ {g′} → (∀ y → y ∈[ f l , f u ] → (g′ y * f′ (f⁻¹ y)) ≈ 1#) →
                    IsDerivative (f l) (f u) f⁻¹ g′
  f⁻¹-derivative′ {g′} spec =
    f⁻¹-derivative arch C (<⇒≤ l<u) (derivative⇒strictly-increasing arch D K lb l<u cong) D K lb g′ spec
