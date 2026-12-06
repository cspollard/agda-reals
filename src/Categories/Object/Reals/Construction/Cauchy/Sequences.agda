{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8, part 1: linearly regular sequences in an ordered field F.
--
-- x is K-regular (LinReg K x) when, at every stage,
--
--   |x m − x n| ≤ K (1/(m+1) + 1/(n+1)).
--
-- Pointwise sums, negatives and products of such sequences are again
-- linearly regular, with explicit constants, so the ring laws hold on
-- the nose for representatives. A K-regular x is bounded by
--
--   bound K x = (1 + x₀²) + 2K.
--
-- Two sequences are equivalent (Null x y) when x − y converges to 0;
-- this is an equivalence relation respected by the operations, and for
-- regular sequences (K = 1) it is Bishop's |x n − y n| ≤ 2/(n+1).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Construction.Cauchy.Sequences
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; +-mono-<-≤; ≤⇒0≤-; 0≤-⇒≤; <⇒0<-; dense; 0<1′)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
open import Categories.Object.Reals.Analysis.Products regular extensive pnno F using (choose; mkSmall)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (r-anti; r≤2r)
open import Categories.Object.Reals.Analysis.Cauchy regular extensive pnno F using (small)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ E : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F

neg-0 : - 0# {Γ} ≈ 0#
neg-0 {Γ} = solve 0 (:- con (+ 0) := con (+ 0)) refl
  where open RS Γ

pos∘ : ∀ {x : Γ ⇒ Carrier} (k : Δ ⇒ Γ) → 0# < x → 0# < x ∘ k
pos∘ k p = <-resp-≈ (∘-0 k) refl (<-stable k p)

nonneg∘ : ∀ {x : Γ ⇒ Carrier} (k : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ k
nonneg∘ k p = ≤-resp-≈ F (∘-0 k) refl (≤-stable k p)

-- a point of a sequence, moved along a stage
pt-∘ : ∀ (x : Γ ×ᶜ N ⇒ Carrier) (g : Δ ⇒ Γ) (n : Δ ⇒ N) (h : E ⇒ Δ) →
       (x ∘ ⟨ g , n ⟩) ∘ h ≈ x ∘ ⟨ g ∘ h , n ∘ h ⟩
pt-∘ x g n h = pullʳ ⟨⟩∘

------------------------------------------------------------------------
-- 1/(n+1)

r-∘ : ∀ (n : Γ ⇒ N) (h : Δ ⇒ Γ) → 1/[1+ n ] ∘ h ≈ 1/[1+ n ∘ h ]
r-∘ n h = assoc

r2-∘ : ∀ (n : Γ ⇒ N) (h : Δ ⇒ Γ) → 2/[1+ n ] ∘ h ≈ 2/[1+ n ∘ h ]
r2-∘ {Δ = Δ} n h = ∘-+ _ _ h ○ H.+-cong Δ assoc assoc

r-nonneg : ∀ (n : Γ ⇒ N) → 0# ≤ 1/[1+ n ]
r-nonneg n = <⇒≤ (r-pos n)

rr-nonneg : ∀ (m n : Γ ⇒ N) → 0# ≤ 1/[1+ m ] + 1/[1+ n ]
rr-nonneg {Γ} m n = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F (r-nonneg m) (r-nonneg n))

r≤1 : ∀ (n : Γ ⇒ N) → 1/[1+ n ] ≤ 1#
r≤1 n = ≤-resp-≈ F (refl⟩∘⟨ ℕ.+-identityˡ n) (Spec.1/[1+0] F) (r-anti ℕ.zero n)

r2-anti : ∀ (n j : Γ ⇒ N) → 2/[1+ n ℕ.+ j ] ≤ 2/[1+ n ]
r2-anti n j = +-mono-≤ F (r-anti n j) (r-anti n j)

------------------------------------------------------------------------
-- Approximate inequalities

-- a ≤ b once a ≤ b + δ (locally) for every δ > 0
≤-approx : ∀ {a b : Γ ⇒ Carrier} →
           (∀ {Δ} (g : Δ ⇒ Γ) (δ : Δ ⇒ Carrier) → 0# < δ →
              Locally (λ k → (a ∘ g) ∘ k ≤ (b ∘ g) ∘ k + δ ∘ k)) →
           a ≤ b
≤-approx {Γ} {a} {b} h = mk≤ λ {Δ} g p →
  let (m , 0<m , m<t) = dense F (<⇒0<- F p)
  in go g m m<t (h g m 0<m)
  where
  go : ∀ {Δ} (g : Δ ⇒ Γ) (m : Δ ⇒ Carrier) → m < a ∘ g - b ∘ g →
       Locally (λ k → (a ∘ g) ∘ k ≤ (b ∘ g) ∘ k + m ∘ k) → IsInitial Δ
  go g m m<t (c ▸ le) = initial-local c (<-irrefl (<-≤-trans lt le′))
    where
    k = Cover.cover c
    D = Cover.Γ′ c
    A B M : D ⇒ Carrier
    A = (a ∘ g) ∘ k
    B = (b ∘ g) ∘ k
    M = m ∘ k
    lt : M < A - B
    lt = <-resp-≈ refl (∘-− (a ∘ g) (b ∘ g) k) (<-stable k m<t)
    le′ : A - B ≤ M
    le′ = 0≤-⇒≤ F (≤-resp-≈ F refl (solve 3 (λ A B M → (B :+ M) :- A := M :- (A :- B)) refl A B M)
                     (≤⇒0≤- F le))
      where open RS D

within-approx : ∀ {ε a b : Γ ⇒ Carrier} →
                (∀ {Δ} (g : Δ ⇒ Γ) (δ : Δ ⇒ Carrier) → 0# < δ →
                   Locally (λ k → W ((ε ∘ g) ∘ k + δ ∘ k) ((a ∘ g) ∘ k) ((b ∘ g) ∘ k))) →
                W ε a b
within-approx {Γ} {ε} {a} {b} h = mkWithin
  (≤-approx λ g δ p → mapᴸ (λ k w → ≤-resp-≈ F (⟺ (eq a b g k)) refl (Within.upper w)) (h g δ p))
  (≤-approx λ g δ p → mapᴸ (λ k w → ≤-resp-≈ F (⟺ (eq b a g k)) refl (Within.lower w)) (h g δ p))
  where
  eq : ∀ (u v : Γ ⇒ Carrier) {Δ D} (g : Δ ⇒ Γ) (k : D ⇒ Δ) → ((u - v) ∘ g) ∘ k ≈ (u ∘ g) ∘ k - (v ∘ g) ∘ k
  eq u v g k = (∘-− u v g ⟩∘⟨refl) ○ ∘-− _ _ k

------------------------------------------------------------------------
-- Linear regularity

record LinReg {Γ} (K : Γ ⇒ Carrier) (x : Γ ×ᶜ N ⇒ Carrier) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkLinReg
  field
    linreg : ∀ {Δ} (g : Δ ⇒ Γ) (m n : Δ ⇒ N) →
             W ((K ∘ g) · (1/[1+ m ] + 1/[1+ n ])) (x ∘ ⟨ g , m ⟩) (x ∘ ⟨ g , n ⟩)

open LinReg public

module _ {K : Γ ⇒ Carrier} {x : Γ ×ᶜ N ⇒ Carrier} where

  linreg-resp : ∀ {K′ x′} → K ≈ K′ → x ≈ x′ → LinReg K x → LinReg K′ x′
  linreg-resp pK px r = mkLinReg λ {Δ} g m n →
    within-resp (H.*-congʳ Δ (pK ⟩∘⟨refl)) (px ⟩∘⟨refl) (px ⟩∘⟨refl) (linreg r g m n)

  linreg-mono : ∀ {K′} → K ≤ K′ → LinReg K x → LinReg K′ x
  linreg-mono p r = mkLinReg λ g m n → within-mono (·-monoʳ-≤ (rr-nonneg m n) (≤-stable g p)) (linreg r g m n)

  linreg-stable : (h : Δ ⇒ Γ) → LinReg K x → LinReg (K ∘ h) (x ∘ (h ⁂ id))
  linreg-stable {Δ} h r = mkLinReg λ {E} g m n →
    within-resp (H.*-congʳ E sym-assoc) (at g m) (at g n) (linreg r (h ∘ g) m n)
    where
    at : ∀ {E} (g : E ⇒ Δ) (m : E ⇒ N) → x ∘ ⟨ h ∘ g , m ⟩ ≈ (x ∘ (h ⁂ id)) ∘ ⟨ g , m ⟩
    at g m = ⟺ (assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)))

  -- K ≤ 1 + K², so the constant can always be taken positive
  linreg-pos : LinReg K x → LinReg (1# + K · K) x
  linreg-pos = linreg-mono (≤-resp-≈ F (solve 1 (λ K → K :- con (+ 0) := K) refl K) refl
                              (Within.upper (sq-bound K)))
    where open RS Γ

0<1+sq : ∀ (K : Γ ⇒ Carrier) → 0# < 1# + K · K
0<1+sq {Γ} K = <-resp-≈ (H.+-identityʳ Γ 0#) refl (+-mono-<-≤ F (0<1′ F) (0≤-sq K))

linreg-const : ∀ (c : Γ ⇒ Carrier) → LinReg 0# (c ∘ π₁)
linreg-const c = mkLinReg λ {Δ} g m n →
  within-resp (⟺ (H.*-congʳ Δ (∘-0 g) ○ H.zeroˡ Δ _)) (⟺ (pullʳ project₁)) (⟺ (pullʳ project₁))
    (within-refl ≤-refl)

linreg-neg : ∀ {K} {x : Γ ×ᶜ N ⇒ Carrier} → LinReg K x → LinReg K (- x)
linreg-neg {x = x} r = mkLinReg λ g m n →
  within-resp refl (⟺ (∘-- x _)) (⟺ (∘-- x _)) (within-neg (linreg r g m n))

linreg-+ : ∀ {K L} {x y : Γ ×ᶜ N ⇒ Carrier} → LinReg K x → LinReg L y → LinReg (K + L) (x + y)
linreg-+ {K = K} {L} {x} {y} rx ry = mkLinReg λ {Δ} g m n →
  within-resp (⟺ (H.*-congʳ Δ (∘-+ K L g) ○ H.distribʳ Δ _ _ _)) (⟺ (∘-+ x y _)) (⟺ (∘-+ x y _))
    (within-+ (linreg rx g m n) (linreg ry g m n))

------------------------------------------------------------------------
-- Bounds

head : (x : Γ ×ᶜ N ⇒ Carrier) → Γ ⇒ Carrier
head x = x ∘ ⟨ id , ℕ.zero ⟩

bound : (K : Γ ⇒ Carrier) (x : Γ ×ᶜ N ⇒ Carrier) → Γ ⇒ Carrier
bound K x = (1# + head x · head x) + (K + K)

bound-∘ : ∀ (K : Γ ⇒ Carrier) (x : Γ ×ᶜ N ⇒ Carrier) (g : Δ ⇒ Γ) →
          bound K x ∘ g ≈ (1# + x ∘ ⟨ g , ℕ.zero ⟩ · x ∘ ⟨ g , ℕ.zero ⟩) + (K ∘ g + K ∘ g)
bound-∘ {Δ = Δ} K x g =
  ∘-+ _ _ g ○ H.+-cong Δ (∘-+ _ _ g ○ H.+-cong Δ (∘-1 g) (∘-· _ _ g ○ H.*-cong Δ hd hd)) (∘-+ K K g)
  where
  hd : head x ∘ g ≈ x ∘ ⟨ g , ℕ.zero ⟩
  hd = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (ℕ.∘-zero g))

bound-pos : ∀ {K : Γ ⇒ Carrier} {x : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ K → 0# < bound K x
bound-pos {Γ} {K} {x} 0≤K = <-resp-≈ (H.+-identityʳ Γ 0#) refl
  (+-mono-<-≤ F (0<1+sq (head x)) (≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F 0≤K 0≤K)))

linreg-bound : ∀ {K : Γ ⇒ Carrier} {x : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ K → LinReg K x →
               ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (bound K x ∘ g) (x ∘ ⟨ g , n ⟩) 0#
linreg-bound {K = K} {x} 0≤K r {Δ} g n =
  within-mono le (within-trans (linreg r g n ℕ.zero) (sq-bound x₀))
  where
  open RS Δ
  x₀ = x ∘ ⟨ g , ℕ.zero ⟩
  Kg = K ∘ g
  step : Kg · (1/[1+ n ] + 1/[1+ ℕ.zero ]) ≤ Kg + Kg
  step = ≤-resp-≈ F refl (solve 1 (λ k → k :* (con (+ 1) :+ con (+ 1)) := k :+ k) refl Kg)
           (·-monoˡ-≤ (nonneg∘ g 0≤K) (+-mono-≤ F (r≤1 n) (r≤1 ℕ.zero)))
  le : Kg · (1/[1+ n ] + 1/[1+ ℕ.zero ]) + (1# + x₀ · x₀) ≤ bound K x ∘ g
  le = ≤-resp-≈ F (H.+-comm Δ _ _) (⟺ (bound-∘ K x g)) (+-monoˡ-≤ F (1# + x₀ · x₀) step)

-- x m y m − x n y n = x m (y m − y n) + y n (x m − x n)
linreg-· : ∀ {K L : Γ ⇒ Carrier} {x y : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ K → 0# ≤ L →
           LinReg K x → LinReg L y → LinReg (bound K x · L + bound L y · K) (x · y)
linreg-· {K = K} {L} {x} {y} 0≤K 0≤L rx ry = mkLinReg λ {Δ} g m n →
  let open RS Δ
      s = 1/[1+ m ] + 1/[1+ n ]
      xm = x ∘ ⟨ g , m ⟩
      xn = x ∘ ⟨ g , n ⟩
      ym = y ∘ ⟨ g , m ⟩
      yn = y ∘ ⟨ g , n ⟩
      w₁ : W ((bound K x ∘ g) · ((L ∘ g) · s)) (xm · (ym - yn)) 0#
      w₁ = bound-· (to within-0 (linreg ry g m n)) (linreg-bound 0≤K rx g m)
      w₂ : W ((bound L y ∘ g) · ((K ∘ g) · s)) (yn · (xm - xn)) 0#
      w₂ = bound-· (to within-0 (linreg rx g m n)) (linreg-bound 0≤L ry g n)
      eqε = solve 5 (λ bx l by k s → bx :* (l :* s) :+ by :* (k :* s) := (bx :* l :+ by :* k) :* s)
                    refl (bound K x ∘ g) (L ∘ g) (bound L y ∘ g) (K ∘ g) s
          ○ H.*-congʳ Δ (⟺ (∘-+ _ _ g ○ H.+-cong Δ (∘-· _ _ g) (∘-· _ _ g)))
      eqv = solve 4 (λ xm ym xn yn → xm :* (ym :- yn) :+ yn :* (xm :- xn) := xm :* ym :- xn :* yn)
                    refl xm ym xn yn
          ○ ⟺ (H.+-cong Δ (∘-· x y _) (H.-‿cong Δ (∘-· x y _)))
  in from within-0 (within-resp eqε eqv (H.+-identityʳ Δ 0#) (within-+ w₁ w₂))

------------------------------------------------------------------------
-- Reindexing: x (n + d n)

reindex : (x : Γ ×ᶜ N ⇒ Carrier) (d : Γ ×ᶜ N ⇒ N) → Γ ×ᶜ N ⇒ Carrier
reindex x d = x ∘ ⟨ π₁ , π₂ ℕ.+ d ⟩

reindex-at : ∀ (x : Γ ×ᶜ N ⇒ Carrier) (d : Γ ×ᶜ N ⇒ N) (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
             reindex x d ∘ ⟨ g , n ⟩ ≈ x ∘ ⟨ g , n ℕ.+ d ∘ ⟨ g , n ⟩ ⟩
reindex-at x d g n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-+ π₂ d _ ○ ℕ.+-cong project₂ refl))

linreg-reindex : ∀ {K} {x : Γ ×ᶜ N ⇒ Carrier} (d : Γ ×ᶜ N ⇒ N) → 0# ≤ K → LinReg K x →
                 LinReg K (reindex x d)
linreg-reindex {x = x} d 0≤K r = mkLinReg λ g m n →
  within-resp refl (⟺ (reindex-at x d g m)) (⟺ (reindex-at x d g n))
    (within-mono (·-monoˡ-≤ (nonneg∘ g 0≤K) (+-mono-≤ F (r-anti m _) (r-anti n _)))
      (linreg r g (m ℕ.+ d ∘ ⟨ g , m ⟩) (n ℕ.+ d ∘ ⟨ g , n ⟩)))

------------------------------------------------------------------------
-- Null sequences and the equivalence

Null : (x y : Γ ×ᶜ N ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
Null x y = Converges (x - y) 0#

module _ {Γ} where
  open RS (Γ ×ᶜ N)

  null-refl : ∀ (x : Γ ×ᶜ N ⇒ Carrier) → Null x x
  null-refl x = limit-resp (∘-0 π₁ ○ ⟺ (H.-‿inverseʳ _ x)) refl (limit-const 0#)

  null-sym : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} → Null x y → Null y x
  null-sym {x} {y} p = limit-resp (solve 2 (λ x y → :- (x :- y) := y :- x) refl x y)
    neg-0 (limit-neg p)

  null-trans : ∀ {x y z : Γ ×ᶜ N ⇒ Carrier} → Null x y → Null y z → Null x z
  null-trans {x} {y} {z} p q = limit-resp (solve 3 (λ x y z → (x :- y) :+ (y :- z) := x :- z) refl x y z)
    (H.+-identityʳ Γ 0#) (limit-+ p q)

  null-resp : ∀ {x x′ y y′ : Γ ×ᶜ N ⇒ Carrier} → x ≈ x′ → y ≈ y′ → Null x y → Null x′ y′
  null-resp px py = limit-resp (H.+-cong _ px (H.-‿cong _ py)) refl

  null-+ : ∀ {x x′ y y′ : Γ ×ᶜ N ⇒ Carrier} → Null x x′ → Null y y′ → Null (x + y) (x′ + y′)
  null-+ {x} {x′} {y} {y′} p q =
    limit-resp (solve 4 (λ x x′ y y′ → (x :- x′) :+ (y :- y′) := (x :+ y) :- (x′ :+ y′)) refl x x′ y y′)
      (H.+-identityʳ Γ 0#) (limit-+ p q)

  null-neg : ∀ {x x′ : Γ ×ᶜ N ⇒ Carrier} → Null x x′ → Null (- x) (- x′)
  null-neg {x} {x′} p = limit-resp (solve 2 (λ x x′ → :- (x :- x′) := (:- x) :- (:- x′)) refl x x′)
    neg-0 (limit-neg p)

null-stable : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} (h : Δ ⇒ Γ) → Null x y → Null (x ∘ (h ⁂ id)) (y ∘ (h ⁂ id))
null-stable {x = x} {y} h p = limit-resp (∘-− x y (h ⁂ id)) (∘-0 h) (limit-stable h p)

-- bounded times null is null
null-scale : ∀ {b z : Γ ×ᶜ N ⇒ Carrier} (B : Γ ⇒ Carrier) → 0# < B →
             (∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (B ∘ g) (b ∘ ⟨ g , n ⟩) 0#) →
             Converges z 0# → Converges (b · z) 0#
null-scale {Γ} {b} {z} B 0<B bb cz {Δ} g ε p =
  let mkSmall η 0<η _ Bη≤ε _ = choose (pos∘ g 0<B) p
  in mapᴸ (λ k (M , t) → M , mkTail λ h j →
           within-resp refl (⟺ (∘-· b z _)) (⟺ (∘-0 _))
             (within-mono (le η Bη≤ε k h)
               (bound-· (within-resp refl refl (∘-0 _) (tail t h j)) (bb ((g ∘ k) ∘ h) (M ∘ h ℕ.+ j)))))
          (cz g η 0<η)
  where
  le : ∀ {D E} (η : Δ ⇒ Carrier) → (B ∘ g) · η ≤ ε → (k : D ⇒ Δ) (h : E ⇒ D) →
       (B ∘ (g ∘ k) ∘ h) · ((η ∘ k) ∘ h) ≤ (ε ∘ k) ∘ h
  le {E = E} η q k h = ≤-resp-≈ F (∘-· _ _ _ ○ H.*-cong E (assoc ○ (refl⟩∘⟨ sym-assoc)) sym-assoc) sym-assoc
                         (≤-stable (k ∘ h) q)

-- x y − x′ y′ = x (y − y′) + y′ (x − x′)
null-· : ∀ {K L : Γ ⇒ Carrier} {x x′ y y′ : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ K → 0# ≤ L →
         LinReg K x → LinReg L y′ → Null x x′ → Null y y′ → Null (x · y) (x′ · y′)
null-· {Γ} {K} {L} {x} {x′} {y} {y′} 0≤K 0≤L rx ry′ p q =
  limit-resp (solve 4 (λ x x′ y y′ → x :* (y :- y′) :+ y′ :* (x :- x′) := x :* y :- x′ :* y′) refl x x′ y y′)
    (H.+-identityʳ Γ 0#)
    (limit-+ (null-scale (bound K x) (bound-pos 0≤K) (linreg-bound 0≤K rx) q)
             (null-scale (bound L y′) (bound-pos 0≤L) (linreg-bound 0≤L ry′) p))
  where open RS (Γ ×ᶜ N)

------------------------------------------------------------------------
-- In an Archimedean field

module _ (arch : IsArchimedean F) where

  -- K · 2/(M+1) is eventually below every ε > 0
  index : ∀ {K ε : Γ ⇒ Carrier} → 0# < K → 0# < ε →
          Locally (λ k → Σ[ M ∈ _ ⇒ N ] (K ∘ k) · 2/[1+ M ] ≤ ε ∘ k)
  index {Γ} {K} {ε} 0<K p =
    let mkSmall η 0<η _ Kη≤ε _ = choose 0<K p
    in mapᴸ (λ k (M , s) → M , ≤-trans (·-monoˡ-≤ (nonneg∘ k (<⇒≤ 0<K)) s)
                                  (≤-resp-≈ F (∘-· K η k) refl (≤-stable k Kη≤ε)))
            (small arch 0<η)

  -- |z (n + j)| ≤ K · 2/(n+1) gives z → 0
  dominated : ∀ {z : Γ ×ᶜ N ⇒ Carrier} (K : Γ ⇒ Carrier) → 0# < K →
              (∀ {Δ} (g : Δ ⇒ Γ) (n j : Δ ⇒ N) → W ((K ∘ g) · 2/[1+ n ]) (z ∘ ⟨ g , n ℕ.+ j ⟩) 0#) →
              Converges z 0#
  dominated {Γ} {z} K 0<K dom {Δ} g ε p =
    mapᴸ (λ k (M , s) → M , mkTail λ h j →
           within-resp refl refl (⟺ (∘-0 _)) (within-mono (le k M s h) (dom ((g ∘ k) ∘ h) (M ∘ h) j)))
         (index (pos∘ g 0<K) p)
    where
    le : ∀ {D E} (k : D ⇒ Δ) (M : D ⇒ N) → ((K ∘ g) ∘ k) · 2/[1+ M ] ≤ ε ∘ k → (h : E ⇒ D) →
         (K ∘ (g ∘ k) ∘ h) · 2/[1+ M ∘ h ] ≤ (ε ∘ k) ∘ h
    le {E = E} k M s h = ≤-resp-≈ F (∘-· _ _ h ○ H.*-cong E (assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)) (r2-∘ M h))
                           refl (≤-stable h s)

  -- a reindexing x (n + d n) of a regular x is equivalent to x
  null-reindex : ∀ {K} {x : Γ ×ᶜ N ⇒ Carrier} (d : Γ ×ᶜ N ⇒ N) → 0# < K → LinReg K x →
                 Null x (reindex x d)
  null-reindex {Γ} {K} {x} d 0<K r = dominated K 0<K λ {Δ} g n j →
    let i = n ℕ.+ j
        d′ = d ∘ ⟨ g , i ⟩
        le : 1/[1+ i ] + 1/[1+ i ℕ.+ d′ ] ≤ 2/[1+ n ]
        le = +-mono-≤ F (r-anti n j) (≤-resp-≈ F (refl⟩∘⟨ ⟺ (ℕ.+-assoc n j d′)) refl (r-anti n (j ℕ.+ d′)))
    in within-resp refl (⟺ (∘-− x (reindex x d) _ ○ H.+-congˡ Δ (H.-‿cong Δ (reindex-at x d g i)))) refl
         (within-mono (·-monoˡ-≤ (nonneg∘ g (<⇒≤ 0<K)) le) (to within-0 (linreg r g i (i ℕ.+ d′))))

  -- Bishop's criterion, one way: |x n − y n| ≤ 2/(n+1) gives x ~ y
  close⇒null : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} →
               (∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W 2/[1+ n ] (x ∘ ⟨ g , n ⟩) (y ∘ ⟨ g , n ⟩)) → Null x y
  close⇒null {Γ} {x} {y} c = dominated 1# (0<1′ F) λ {Δ} g n j →
    within-resp (⟺ (H.*-congʳ Δ (∘-1 g) ○ H.*-identityˡ Δ _)) (⟺ (∘-− x y _)) refl
      (within-mono (r2-anti n j) (to within-0 (c g (n ℕ.+ j))))

  -- |x ν − y ν| ≤ (K + L)/(ν+1) + 2η, from |x j − y j| ≤ η and (K + L)/(j+1) ≤ η
  bishop-step : ∀ {K L : Γ ⇒ Carrier} {x y : Γ ×ᶜ N ⇒ Carrier} → LinReg K x → LinReg L y →
                ∀ {D} (G : D ⇒ Γ) (ν j : D ⇒ N) (η : D ⇒ Carrier) →
                W η (x ∘ ⟨ G , j ⟩) (y ∘ ⟨ G , j ⟩) → ((K + L) ∘ G) · 1/[1+ j ] ≤ η →
                W (((K + L) ∘ G) · 1/[1+ ν ] + (η + η)) (x ∘ ⟨ G , ν ⟩) (y ∘ ⟨ G , ν ⟩)
  bishop-step {K = K} {L} {x} {y} rx ry {D} G ν j η wj le =
    within-mono le′ (within-trans (within-trans (linreg rx G ν j) wj) (linreg ry G j ν))
    where
    open RS D
    S = (K + L) ∘ G
    eS : S ≈ K ∘ G + L ∘ G
    eS = ∘-+ K L G
    e₁ : ((K ∘ G) · (1/[1+ ν ] + 1/[1+ j ]) + η) + (L ∘ G) · (1/[1+ j ] + 1/[1+ ν ])
         ≈ S · 1/[1+ ν ] + (S · 1/[1+ j ] + η)
    e₁ = solve 5 (λ kg lg rv rj η → (kg :* (rv :+ rj) :+ η) :+ lg :* (rj :+ rv)
                                   := (kg :+ lg) :* rv :+ ((kg :+ lg) :* rj :+ η))
                 refl (K ∘ G) (L ∘ G) 1/[1+ ν ] 1/[1+ j ] η
       ○ ⟺ (H.+-cong D (H.*-congʳ D eS) (H.+-congʳ D (H.*-congʳ D eS)))
    le′ : ((K ∘ G) · (1/[1+ ν ] + 1/[1+ j ]) + η) + (L ∘ G) · (1/[1+ j ] + 1/[1+ ν ])
          ≤ S · 1/[1+ ν ] + (η + η)
    le′ = ≤-resp-≈ F (⟺ e₁) refl (+-monoˡ-≤ F (S · 1/[1+ ν ]) (+-monoʳ-≤ F η le))

  -- Bishop's criterion, the other way: x ~ y gives |x n − y n| ≤ (K + L)/(n+1)
  null⇒within : ∀ {K L : Γ ⇒ Carrier} {x y : Γ ×ᶜ N ⇒ Carrier} → 0# < K + L →
                LinReg K x → LinReg L y → Null x y →
                ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
                W (((K + L) ∘ g) · 1/[1+ n ]) (x ∘ ⟨ g , n ⟩) (y ∘ ⟨ g , n ⟩)
  null⇒within {Γ} {K} {L} {x} {y} 0<KL rx ry p {Δ} g n = within-approx λ {Δ′} g′ δ 0<δ →
    let 0<δ₂ = ·-pos 0<δ half-pos
    in p (g ∘ g′) (δ · half) 0<δ₂ >>=ᴸ λ k₁ (M₁ , t) →
       mapᴸ (λ k₂ (M₂ , s) → fin g′ δ k₁ k₂ M₁ M₂ t s)
            (index (pos∘ ((g ∘ g′) ∘ k₁) 0<KL) (pos∘ k₁ 0<δ₂))
    where
    fin : ∀ {Δ′ D₁ D} (g′ : Δ′ ⇒ Δ) (δ : Δ′ ⇒ Carrier) (k₁ : D₁ ⇒ Δ′) (k₂ : D ⇒ D₁) (M₁ : D₁ ⇒ N) (M₂ : D ⇒ N) →
          Tail (x - y) 0# ((g ∘ g′) ∘ k₁) ((δ · half) ∘ k₁) M₁ →
          (((K + L) ∘ (g ∘ g′) ∘ k₁) ∘ k₂) · 2/[1+ M₂ ] ≤ ((δ · half) ∘ k₁) ∘ k₂ →
          W (((((K + L) ∘ g) · 1/[1+ n ]) ∘ g′) ∘ (k₁ ∘ k₂) + δ ∘ (k₁ ∘ k₂))
            (((x ∘ ⟨ g , n ⟩) ∘ g′) ∘ (k₁ ∘ k₂)) (((y ∘ ⟨ g , n ⟩) ∘ g′) ∘ (k₁ ∘ k₂))
    fin {D = D} g′ δ k₁ k₂ M₁ M₂ t s = within-resp eε (ept x) (ept y) step
      where
      kk = k₁ ∘ k₂
      G = ((g ∘ g′) ∘ k₁) ∘ k₂
      ν = (n ∘ g′) ∘ kk
      j = M₁ ∘ k₂ ℕ.+ M₂
      η = ((δ · half) ∘ k₁) ∘ k₂
      wj : W η (x ∘ ⟨ G , j ⟩) (y ∘ ⟨ G , j ⟩)
      wj = from within-0 (within-resp refl (∘-− x y _) (∘-0 _) (tail t k₂ M₂))
      rj : 1/[1+ j ] ≤ 2/[1+ M₂ ]
      rj = ≤-trans (≤-resp-≈ F (refl⟩∘⟨ ℕ.+-comm M₂ (M₁ ∘ k₂)) refl (r-anti M₂ (M₁ ∘ k₂))) (r≤2r M₂)
      le : ((K + L) ∘ G) · 1/[1+ j ] ≤ η
      le = ≤-trans (≤-resp-≈ F (H.*-congʳ D assoc) refl
                      (·-monoˡ-≤ (nonneg∘ k₂ (nonneg∘ _ (<⇒≤ 0<KL))) rj)) s
      step = bishop-step rx ry G ν j η wj le
      ept : ∀ (z : Γ ×ᶜ N ⇒ Carrier) → z ∘ ⟨ G , ν ⟩ ≈ ((z ∘ ⟨ g , n ⟩) ∘ g′) ∘ kk
      ept z = ⟺ ((pt-∘ z g n g′ ⟩∘⟨refl) ○ pt-∘ z _ _ kk ○ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl))
      eη : η ≈ (δ ∘ kk) · half
      eη = assoc ○ ∘-· δ half kk ○ H.*-congˡ D (half-∘ kk)
      eK : (((K + L) ∘ g) ∘ g′) ∘ kk ≈ (K + L) ∘ G
      eK = (assoc ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ sym-assoc)
      eε : ((K + L) ∘ G) · 1/[1+ ν ] + (η + η) ≈ ((((K + L) ∘ g) · 1/[1+ n ]) ∘ g′) ∘ kk + δ ∘ kk
      eε = H.+-cong D (⟺ ((∘-· _ _ g′ ⟩∘⟨refl) ○ ∘-· _ _ kk
                           ○ H.*-cong D eK ((r-∘ n g′ ⟩∘⟨refl) ○ r-∘ _ kk)))
                      (H.+-cong D eη eη ○ halves (δ ∘ kk))

  -- for regular sequences (K = L = 1): |x n − y n| ≤ 2/(n+1)
  null⇒close : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} → LinReg 1# x → LinReg 1# y → Null x y →
               ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W 2/[1+ n ] (x ∘ ⟨ g , n ⟩) (y ∘ ⟨ g , n ⟩)
  null⇒close rx ry p {Δ} g n = within-resp two refl refl (null⇒within 0<2 rx ry p g n)
    where
    two : ((1# + 1#) ∘ g) · 1/[1+ n ] ≈ 2/[1+ n ]
    two = H.*-congʳ Δ (∘-+ _ _ g ○ H.+-cong Δ (∘-1 g) (∘-1 g)) ○ H.distribʳ Δ _ _ _
      ○ H.+-cong Δ (H.*-identityˡ Δ _) (H.*-identityˡ Δ _)
