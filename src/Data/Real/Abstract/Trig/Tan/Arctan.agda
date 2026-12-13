{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- arctan (PLAN.md M17e), over an IsTrig with  cos 2 < 0  (as Trig.Pi),
-- an Archimedean Cauchy-complete ordered Heyting field with a pseudo-ordered
-- lattice.
--
-- Monotonicity and injectivity of tan on (- π/2 , π/2).  For y₁, y₂ with
-- ∣ yᵢ ∣ < π/2 the window [ - w , w ],  w = ∣ y₁ ∣ ⊔ ∣ y₂ ∣ ⊔ 1  (so w < π/2
-- and 0 < w), contains both points, and tanW of Tan.Derivative is strictly
-- increasing there, hence  Inverse.strict-<, reflect-<, injective  transfer to tan.
--
-- The cut-off.  For K : ℕ let  d K = 1/[1+ 1 ⊗ K ]  and  cut K = π/2 - d K.
-- Then  0 < cut K < π/2,  cos (cut K) = sin (d K) ≤ d K  and
-- sin (cut K) = cos (d K) ≥ 1/2  (Pi.Interval), so  ∣ x ∣ ≤ K  gives
-- ∣ x ∣ cos (cut K) ≤ K d ≤ 1/2 ≤ sin (cut K), that is  ∣ x ∣ ≤ tan (cut K).
--
-- arctan x is one exact-ivt (Inverse.exact-ivt) for tanW on
-- [ - cut K , cut K ], with K from the Archimedean bound of ∣ x ∣; so, as for
-- log, congruence comes from injectivity of tan rather than from the choice
-- of interval.
--
--   tan-arctan  tan (arctan x) ≈ x            arctan-tan  arctan (tan x) ≈ x
--   ∣ arctan x ∣ < π/2, arctan-cong, arctan-0, arctan-neg
--   arctan-mono-≤, arctan-mono-<, arctan-reflects-<
--   arctan-in-window, tanW-arctan  (for the derivative in Tan.Arctan.Derivative)
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)
open import Data.Real.Abstract.Trig.Structures using (IsTrig)

module Data.Real.Abstract.Trig.Tan.Arctan
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  {F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_}
  {L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_}
  {sin cos : Op₁ A} (T : IsTrig F L sin cos) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 0≤1/[1+]; 1/[1+]≤1; 1/[1+]-⊗; fromℕ≤suc; bound-ℕ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Inverse F L using (IsStrictlyIncreasing; strict-<; reflect-<; mono; injective; exact-ivt)
open import Data.Real.Abstract.Lattice.Properties L using (⊔-lub-<)
open IsPseudoOrderedLattice L using (x≤x⊔y; y≤x⊔y)
open import Data.Real.Abstract.Trig.Properties T
open import Data.Real.Abstract.Trig.Lipschitz T using (sin≤id)
open import Data.Real.Abstract.Trig.Tan.Base T
open import Data.Real.Abstract.Trig.Pi.Interval T using (two; q; 0≤q)
open import Data.Real.Abstract.Trig.Pi.Interval T using (module Facts)
open import Data.Real.Abstract.Trig.Pi T using (module Pis)
open import Data.Real.Abstract.Trig.Tan.Derivative T using (module Tans)
open IsTrig T

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Arctans (arch : IsArchimedean) (C : IsCauchyComplete) (cos2 : cos two < 0#) where

  open Pis arch C cos2
  open Tans arch C cos2
  open Facts arch cos2 using (cos-half)

  private
    abs-nonneg : ∀ {c} → 0# ≤ c → ∣ c ∣ ≈ c
    abs-nonneg {c} 0≤c = ≤-antisym (∣∣≤-nonneg 0≤c) (x≤∣x∣ c)

    0<π/2 : 0# < π/2
    0<π/2 = <-trans 0<1 1<π/2

  ----------------------------------------------------------------------
  -- Monotonicity and injectivity of tan on (- π/2 , π/2)

  -- the common window [ - w , w ] of two points
  module Win {y₁ y₂ : A} (h₁ : ∣ y₁ ∣ < π/2) (h₂ : ∣ y₂ ∣ < π/2) where

    w : A
    w = (∣ y₁ ∣ ⊔ ∣ y₂ ∣) ⊔ 1#

    0<w : 0# < w
    0<w = <-≤-trans {0#} {1#} {w} 0<1 (y≤x⊔y (∣ y₁ ∣ ⊔ ∣ y₂ ∣) 1#)

    w<z : w < π/2
    w<z = ⊔-lub-< {∣ y₁ ∣ ⊔ ∣ y₂ ∣} {1#} {π/2} (⊔-lub-< {∣ y₁ ∣} {∣ y₂ ∣} {π/2} h₁ h₂) 1<π/2

    f : A → A
    f = tanW (<⇒≤ 0<w) w<z

    S : IsStrictlyIncreasing (- w) w f
    S = tanW-strictly-increasing 0<w w<z

    ∈-from : ∀ {y} → ∣ y ∣ ≤ w → y ∈[ - w , w ]
    ∈-from h = mk∈ (proj₁ (Equivalence.to ∣∣≤⇔ h)) (proj₂ (Equivalence.to ∣∣≤⇔ h))

    ∈₁ : y₁ ∈[ - w , w ]
    ∈₁ = ∈-from (≤-trans {∣ y₁ ∣} {∣ y₁ ∣ ⊔ ∣ y₂ ∣} {w} (x≤x⊔y ∣ y₁ ∣ ∣ y₂ ∣) (x≤x⊔y (∣ y₁ ∣ ⊔ ∣ y₂ ∣) 1#))

    ∈₂ : y₂ ∈[ - w , w ]
    ∈₂ = ∈-from (≤-trans {∣ y₂ ∣} {∣ y₁ ∣ ⊔ ∣ y₂ ∣} {w} (y≤x⊔y ∣ y₁ ∣ ∣ y₂ ∣) (x≤x⊔y (∣ y₁ ∣ ⊔ ∣ y₂ ∣) 1#))

    spec₁ : (p : 0# < cos y₁) → f y₁ ≈ tan y₁ p
    spec₁ p = tanW-spec (<⇒≤ 0<w) w<z ∈₁ p

    spec₂ : (p : 0# < cos y₂) → f y₂ ≈ tan y₂ p
    spec₂ p = tanW-spec (<⇒≤ 0<w) w<z ∈₂ p

  tan-mono-< : ∀ {y₁ y₂} → ∣ y₁ ∣ < π/2 → ∣ y₂ ∣ < π/2 → (p : 0# < cos y₁) (q : 0# < cos y₂) →
               y₁ < y₂ → tan y₁ p < tan y₂ q
  tan-mono-< h₁ h₂ p q lt = <-respˡ-≈ (spec₁ p) (<-respʳ-≈ (spec₂ q) (strict-< arch S ∈₂ ∈₁ lt))
    where open Win h₁ h₂

  tan-reflects-< : ∀ {y₁ y₂} → ∣ y₁ ∣ < π/2 → ∣ y₂ ∣ < π/2 → (p : 0# < cos y₁) (q : 0# < cos y₂) →
                   tan y₁ p < tan y₂ q → y₁ < y₂
  tan-reflects-< h₁ h₂ p q lt = reflect-< arch S ∈₂ ∈₁ (<-respˡ-≈ (sym (spec₁ p)) (<-respʳ-≈ (sym (spec₂ q)) lt))
    where open Win h₁ h₂

  tan-mono-≤ : ∀ {y₁ y₂} → ∣ y₁ ∣ < π/2 → ∣ y₂ ∣ < π/2 → (p : 0# < cos y₁) (q : 0# < cos y₂) →
               y₁ ≤ y₂ → tan y₁ p ≤ tan y₂ q
  tan-mono-≤ h₁ h₂ p q le lt = le (tan-reflects-< h₂ h₁ q p lt)

  tan-injective : ∀ {y₁ y₂} → ∣ y₁ ∣ < π/2 → ∣ y₂ ∣ < π/2 → (p : 0# < cos y₁) (q : 0# < cos y₂) →
                  tan y₁ p ≈ tan y₂ q → y₁ ≈ y₂
  tan-injective h₁ h₂ p q e = injective arch S ∈₁ ∈₂ (trans (spec₁ p) (trans e (sym (spec₂ q))))
    where open Win h₁ h₂

  ----------------------------------------------------------------------
  -- The cut-off

  d : ℕ → A
  d K = 1/[1+ 1 ⊗ K ]

  cut : ℕ → A
  cut K = π/2 - d K

  private
    d<π/2 : ∀ K → d K < π/2
    d<π/2 K = ≤-<-trans {d K} {1#} {π/2} (1/[1+]≤1 (1 ⊗ K)) 1<π/2

    0≤d : ∀ K → 0# ≤ d K
    0≤d K = 0≤1/[1+] (1 ⊗ K)

  0<cut : ∀ K → 0# < cut K
  0<cut K = Equivalence.to (y<x⇔0<x-y {π/2} {d K}) (d<π/2 K)

  cut<π/2 : ∀ K → cut K < π/2
  cut<π/2 K = Equivalence.from (y<x⇔0<x-y {π/2} {cut K})
                (<-respʳ-≈ (sym (solve 2 (λ z d → z :- (z :- d) := d) refl π/2 (d K))) (0<1/[1+] (1 ⊗ K)))

  0<cos-cut : ∀ K → 0# < cos (cut K)
  0<cos-cut K = cos-pos-nonneg (<⇒≤ (0<cut K)) (cut<π/2 K)

  ∣cut∣<π/2 : ∀ K → ∣ cut K ∣ < π/2
  ∣cut∣<π/2 K = <-respˡ-≈ (sym (abs-nonneg (<⇒≤ (0<cut K)))) (cut<π/2 K)

  -- ∣ x ∣ cos (cut K) ≤ K d ≤ 1/2 ≤ sin (cut K)
  ∣x∣cos≤sin : ∀ {x K} → ∣ x ∣ ≤ fromℕ K → (∣ x ∣ * cos (cut K)) ≤ sin (cut K)
  ∣x∣cos≤sin {x} {K} h = begin
    ∣ x ∣ * cos (cut K)
      ≈⟨ *-cong refl (cos-π/2- (d K)) ⟩
    ∣ x ∣ * sin (d K)
      ≤⟨ *-mono-≤ˡ (0≤∣x∣ x) (sin≤id arch (0≤d K)) ⟩
    ∣ x ∣ * d K
      ≤⟨ *-mono-≤-nonneg (0≤d K) (≤-trans {∣ x ∣} {fromℕ K} {fromℕ (suc K)} h (fromℕ≤suc K)) ⟩
    fromℕ (suc K) * d K
      ≈⟨ 1/[1+]-⊗ 1 K ⟩
    q
      ≤⟨ cos-half (0≤d K) (1/[1+]≤1 (1 ⊗ K)) ⟩
    cos (d K)
      ≈˘⟨ sin-π/2- (d K) ⟩
    sin (cut K)
      ∎

  -- ∣ x ∣ ≤ K  gives  ∣ x ∣ ≤ tan (cut K)
  ∣x∣≤tan-cut : ∀ {x K} → ∣ x ∣ ≤ fromℕ K → ∣ x ∣ ≤ tan (cut K) (0<cos-cut K)
  ∣x∣≤tan-cut {x} {K} h tc<∣x∣ =
    irrefl (tan-spec (cut K) (0<cos-cut K))
      (<-≤-trans {tan (cut K) (0<cos-cut K) * cos (cut K)} {∣ x ∣ * cos (cut K)} {sin (cut K)}
         (*-mono-<-pos {tan (cut K) (0<cos-cut K)} {∣ x ∣} {cos (cut K)} (0<cos-cut K) tc<∣x∣) (∣x∣cos≤sin {x} {K} h))

  ----------------------------------------------------------------------
  -- arctan

  bnd : A → ℕ
  bnd x = proj₁ (bound-ℕ arch ∣ x ∣)

  bnd-bound : ∀ x → ∣ x ∣ ≤ fromℕ (bnd x)
  bnd-bound x = proj₂ (bound-ℕ arch ∣ x ∣)

  -- the total tangent on the window of cut K
  fT : ℕ → A → A
  fT K = tanW (<⇒≤ (0<cut K)) (cut<π/2 K)

  private
    cut∈ : ∀ K → cut K ∈[ - cut K , cut K ]
    cut∈ K = mk∈ (<⇒≤ (<-trans (0<⇒-<0 (0<cut K)) (0<cut K))) ≤-refl

    fT-cut : ∀ K → fT K (cut K) ≈ tan (cut K) (0<cos-cut K)
    fT-cut K = tanW-spec (<⇒≤ (0<cut K)) (cut<π/2 K) (cut∈ K) (0<cos-cut K)

    fT-neg-cut : ∀ K → fT K (- cut K) ≈ (- tan (cut K) (0<cos-cut K))
    fT-neg-cut K = trans (tan⁺-neg (cos-pos-nonneg (<⇒≤ (0<cut K)) (cut<π/2 K)) (cut K)) (-‿cong (fT-cut K))

  arctan-pt : ∀ x → Σ[ y ∈ A ] (y ∈[ - cut (bnd x) , cut (bnd x) ] × (fT (bnd x) y ≈ x))
  arctan-pt x = exact-ivt {l = - cut (bnd x)} {u = cut (bnd x)} {f = fT (bnd x)} arch
                  (tanW-strictly-increasing (0<cut (bnd x)) (cut<π/2 (bnd x))) C l≤u {x} lo hi

    where
    c : A
    c = cut (bnd x)

    tc : A
    tc = tan c (0<cos-cut (bnd x))

    ∣x∣≤tc : ∣ x ∣ ≤ tc
    ∣x∣≤tc = ∣x∣≤tan-cut {x} {bnd x} (bnd-bound x)

    l≤u : (- c) ≤ c
    l≤u = <⇒≤ (<-trans (0<⇒-<0 (0<cut (bnd x))) (0<cut (bnd x)))

    lo : fT (bnd x) (- c) ≤ x
    lo = ≤-trans {fT (bnd x) (- c)} { - tc} {x} (≤-reflexive (fT-neg-cut (bnd x)))
           (proj₁ (Equivalence.to ∣∣≤⇔ ∣x∣≤tc))

    hi : x ≤ fT (bnd x) c
    hi = ≤-trans {x} {∣ x ∣} {fT (bnd x) c} (x≤∣x∣ x)
           (≤-trans {∣ x ∣} {tc} {fT (bnd x) c} ∣x∣≤tc (≤-reflexive (sym (fT-cut (bnd x)))))

  arctan : A → A
  arctan x = proj₁ (arctan-pt x)
  arctan-∈ : ∀ x → arctan x ∈[ - cut (bnd x) , cut (bnd x) ]
  arctan-∈ x = proj₁ (proj₂ (arctan-pt x))

  private
    ∣∣<-window : ∀ {K y} → y ∈[ - cut K , cut K ] → ∣ y ∣ < π/2
    ∣∣<-window {K} {y} (mk∈ lo hi) =
      ≤-<-trans {∣ y ∣} {cut K} {π/2} (∣∣≤-intro hi (≤-respʳ-≈ (-‿involutive (cut K)) (-‿anti-≤ lo))) (cut<π/2 K)

  ∣arctan∣<π/2 : ∀ x → ∣ arctan x ∣ < π/2
  ∣arctan∣<π/2 x = ∣∣<-window {bnd x} (arctan-∈ x)

  cos-arctan : ∀ x → 0# < cos (arctan x)
  cos-arctan x = pos-window (<⇒≤ (0<cut (bnd x))) (cut<π/2 (bnd x)) (arctan-∈ x)

  tan-arctan : ∀ x (p : 0# < cos (arctan x)) → tan (arctan x) p ≈ x
  tan-arctan x p = trans (sym (tanW-spec (<⇒≤ (0<cut (bnd x))) (cut<π/2 (bnd x)) (arctan-∈ x) p))
                         (proj₂ (proj₂ (arctan-pt x)))

  arctan-≈tan : ∀ t x (h : ∣ x ∣ < π/2) (p : 0# < cos x) → t ≈ tan x p → arctan t ≈ x
  arctan-≈tan t x h p e = tan-injective {arctan t} {x} (∣arctan∣<π/2 t) h (cos-arctan t) p
                            (trans (tan-arctan t (cos-arctan t)) e)

  arctan-tan : ∀ x (h : ∣ x ∣ < π/2) (p : 0# < cos x) → arctan (tan x p) ≈ x
  arctan-tan x h p = arctan-≈tan _ x h p refl

  arctan-cong : ∀ {x y} → x ≈ y → arctan x ≈ arctan y
  arctan-cong {x} {y} e = tan-injective {arctan x} {arctan y} (∣arctan∣<π/2 x) (∣arctan∣<π/2 y) (cos-arctan x) (cos-arctan y)
                            (trans (tan-arctan x (cos-arctan x)) (trans e (sym (tan-arctan y (cos-arctan y)))))

  arctan-0 : arctan 0# ≈ 0#
  arctan-0 = tan-injective {arctan 0#} {0#} (∣arctan∣<π/2 0#) ∣0∣<π/2 (cos-arctan 0#) p0
               (trans (tan-arctan 0# (cos-arctan 0#)) (sym (tan-0 p0)))
    where
    p0 : 0# < cos 0#
    p0 = <-respʳ-≈ (sym cos-0) 0<1

    ∣0∣<π/2 : ∣ 0# ∣ < π/2
    ∣0∣<π/2 = <-respˡ-≈ (sym (abs-nonneg ≤-refl)) 0<π/2

  arctan-neg : ∀ x → arctan (- x) ≈ (- arctan x)
  arctan-neg x = tan-injective {arctan (- x)} {(- arctan x)} (∣arctan∣<π/2 (- x)) h₂ (cos-arctan (- x)) p₂
                   (trans (tan-arctan (- x) (cos-arctan (- x)))
                          (sym (trans (tan-neg (arctan x) (cos-arctan x) p₂) (-‿cong (tan-arctan x (cos-arctan x))))))
    where
    h₂ : ∣ - arctan x ∣ < π/2
    h₂ = <-respˡ-≈ (sym (∣-x∣≈∣x∣ (arctan x))) (∣arctan∣<π/2 x)

    p₂ : 0# < cos (- arctan x)
    p₂ = <-respʳ-≈ (sym (cos-neg (arctan x))) (cos-arctan x)

  arctan-reflects-< : ∀ {x y} → arctan x < arctan y → x < y
  arctan-reflects-< {x} {y} lt =
    <-respˡ-≈ (tan-arctan x (cos-arctan x)) (<-respʳ-≈ (tan-arctan y (cos-arctan y))
      (tan-mono-< (∣arctan∣<π/2 x) (∣arctan∣<π/2 y) (cos-arctan x) (cos-arctan y) lt))

  arctan-mono-< : ∀ {x y} → x < y → arctan x < arctan y
  arctan-mono-< {x} {y} lt =
    tan-reflects-< (∣arctan∣<π/2 x) (∣arctan∣<π/2 y) (cos-arctan x) (cos-arctan y)
      (<-respˡ-≈ (sym (tan-arctan x (cos-arctan x))) (<-respʳ-≈ (sym (tan-arctan y (cos-arctan y))) lt))

  arctan-mono-≤ : ∀ {x y} → x ≤ y → arctan x ≤ arctan y
  arctan-mono-≤ le lt = le (arctan-reflects-< lt)

  -- the window of a common bound
  arctan-in-window : ∀ {x K′} → ∣ x ∣ ≤ fromℕ K′ → arctan x ∈[ - cut K′ , cut K′ ]
  arctan-in-window {x} {K′} h = mk∈ lo hi
    where
    pc : 0# < cos (cut K′)
    pc = 0<cos-cut K′

    pc′ : 0# < cos (- cut K′)
    pc′ = <-respʳ-≈ (sym (cos-neg (cut K′))) pc

    ∣-c∣<π/2 : ∣ - cut K′ ∣ < π/2
    ∣-c∣<π/2 = <-respˡ-≈ (sym (∣-x∣≈∣x∣ (cut K′))) (∣cut∣<π/2 K′)

    tc : A
    tc = tan (cut K′) pc

    tx : tan (arctan x) (cos-arctan x) ≈ x
    tx = tan-arctan x (cos-arctan x)

    ∣x∣≤tc : ∣ x ∣ ≤ tc
    ∣x∣≤tc = ∣x∣≤tan-cut {x} {K′} h

    hi : arctan x ≤ cut K′
    hi c<y = ≤-trans {x} {∣ x ∣} {tc} (x≤∣x∣ x) ∣x∣≤tc
               (<-respʳ-≈ tx (tan-mono-< (∣cut∣<π/2 K′) (∣arctan∣<π/2 x) pc (cos-arctan x) c<y))

    lo : (- cut K′) ≤ arctan x
    lo y<-c = proj₁ (Equivalence.to ∣∣≤⇔ ∣x∣≤tc)
                (<-respˡ-≈ tx
                  (<-respʳ-≈ (tan-neg (cut K′) pc pc′)
                    (tan-mono-< (∣arctan∣<π/2 x) ∣-c∣<π/2 (cos-arctan x) pc′ y<-c)))

  fT-arctan : ∀ {x K′} → ∣ x ∣ ≤ fromℕ K′ → fT K′ (arctan x) ≈ x
  fT-arctan {x} {K′} h =
    trans (tanW-spec (<⇒≤ (0<cut K′)) (cut<π/2 K′) (arctan-in-window {x} {K′} h) (cos-arctan x))
          (tan-arctan x (cos-arctan x))
