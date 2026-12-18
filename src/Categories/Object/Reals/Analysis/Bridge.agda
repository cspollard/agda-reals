{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The specification's limits and ε–N limits.
--
-- IsLimit x l (Categories.Object.Reals.Specification) is |x n − l| ≤ 1/(n+1) for every n.
-- Since 1/(n+1) decreases (r-anti, from ι m ≤ ι (m + i) by induction
-- on N), such a limit has the rate μ = π₂ (limit⇒rate), and so is an
-- ε–N limit in an Archimedean field (limit⇒converges). Conversely a
-- limit with any rate μ is an IsLimit of the subsequence
-- n ↦ x (μ (2n + 1)) (rate⇒limit), using ι (m + n) = ι m + ι n.
-- A rate, or regularity, also gives a Cauchy modulus (rate⇒cauchy,
-- regular⇒cauchy).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Analysis.Bridge
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; <+1; inv-pos; <⇒0<-)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-suc; fromℕᴿ-zero)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (IsLimit; IsRegular; IsArchimedean; fromℕ-suc-pos; positivesInvertible)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (0≤-·; ·-monoˡ-≤)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F using (Converges)
open import Categories.Object.Reals.Analysis.Cauchy regular extensive pnno F using (LimitRate; mkRate; rate; rate⇒converges; small; CauchyModulus; mkCauchy)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Spec.Within F


------------------------------------------------------------------------
-- Two inductions on N

private
  -- x stays below a non-decreasing u
  climb : ∀ {A} (x : A ⇒ Carrier) (u : A ×ᶜ N ⇒ Carrier) →
          (∀ {Δ} (a : Δ ⇒ A) → x ∘ a < u ∘ ⟨ a , ℕ.zero ⟩) →
          (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≤ u ∘ ⟨ a , ℕ.suc n ⟩) →
          ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → x ∘ a < u ∘ ⟨ a , n ⟩
  climb {A} x u base step a n =
    out a n (N-ind-⊩ φ (λ b → into b ℕ.zero (base b))
                       (λ b m q → into b (ℕ.suc m) (<-≤-trans (out b m q) (step b m))) a n)
    where
    ψ : A ×ᶜ N ⇒ Carrier ×ᶜ Carrier
    ψ = ⟨ x ∘ π₁ , u ⟩
    φ : Sub (A ×ᶜ N)
    φ = ψ ^* <ₛ
    ψ-at : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → ψ ∘ ⟨ b , m ⟩ ≈ ⟨ x ∘ b , u ∘ ⟨ b , m ⟩ ⟩
    ψ-at b m = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) refl
    into : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → x ∘ b < u ∘ ⟨ b , m ⟩ → ⟨ b , m ⟩ ⊩ φ
    into b m p = from (⊩-^* ψ {<ₛ}) (⊩-resp-≈ {φ = <ₛ} (⟺ (ψ-at b m)) p)
    out : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → ⟨ b , m ⟩ ⊩ φ → x ∘ b < u ∘ ⟨ b , m ⟩
    out b m q = ⊩-resp-≈ {φ = <ₛ} (ψ-at b m) (to (⊩-^* ψ {<ₛ}) q)

-- two sequences with the same start and the same steps are equal
≈-ind : ∀ {A} (u v : A ×ᶜ N ⇒ Carrier) →
        (∀ {Δ} (a : Δ ⇒ A) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩) →
        (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩ →
           u ∘ ⟨ a , ℕ.suc n ⟩ ≈ v ∘ ⟨ a , ℕ.suc n ⟩) →
        ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩
≈-ind {A} u v base step a n =
  out a n (N-ind-⊩ φ (λ b → into b ℕ.zero (base b))
                     (λ b m q → into b (ℕ.suc m) (step b m (out b m q))) a n)
  where
  E = Eqₛ Carrier
  φ : Sub (A ×ᶜ N)
  φ = ⟨ u , v ⟩ ^* E
  into : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → u ∘ ⟨ b , m ⟩ ≈ v ∘ ⟨ b , m ⟩ → ⟨ b , m ⟩ ⊩ φ
  into b m p = from (⊩-^* ⟨ u , v ⟩ {E}) (⊩-resp-≈ {φ = E} (⟺ ⟨⟩∘) (from ⊩-Eq p))
  out : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → ⟨ b , m ⟩ ⊩ φ → u ∘ ⟨ b , m ⟩ ≈ v ∘ ⟨ b , m ⟩
  out b m q = to ⊩-Eq (⊩-resp-≈ {φ = E} ⟨⟩∘ (to (⊩-^* ⟨ u , v ⟩ {E}) q))

------------------------------------------------------------------------
-- The naturals in F

ι-suc : ∀ (n : Γ ⇒ N) → ι ∘ ℕ.suc n ≈ ι ∘ n + 1#
ι-suc = fromℕᴿ-suc {commutativeRing}

ι-mono : ∀ (m i : Γ ⇒ N) → ι ∘ m ≤ ι ∘ (m ℕ.+ i)
ι-mono {Γ} m i = mk≤ λ {Δ} g p →
  <-irrefl (<-resp-≈ identityʳ (fin g) (climb (x g) (u g) (base g p) (step g) id (i ∘ g)))
  where
  x : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ Carrier
  x g = (ι ∘ (m ℕ.+ i)) ∘ g
  u : ∀ {Δ} → Δ ⇒ Γ → Δ ×ᶜ N ⇒ Carrier
  u g = ι ∘ ((m ∘ g ∘ π₁) ℕ.+ π₂)
  u-at : ∀ {Δ E} (g : Δ ⇒ Γ) (a : E ⇒ Δ) (n : E ⇒ N) → u g ∘ ⟨ a , n ⟩ ≈ ι ∘ ((m ∘ g ∘ a) ℕ.+ n)
  u-at g a n = pullʳ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ (pullʳ project₁)) project₂)
  base : ∀ {Δ} (g : Δ ⇒ Γ) → (ι ∘ (m ℕ.+ i)) ∘ g < (ι ∘ m) ∘ g →
         ∀ {E} (a : E ⇒ Δ) → x g ∘ a < u g ∘ ⟨ a , ℕ.zero ⟩
  base g p a = <-resp-≈ refl (assoc ○ assoc ○ ⟺ (u-at g a ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ _))) (<-stable a p)
  step : ∀ {Δ} (g : Δ ⇒ Γ) {E} (a : E ⇒ Δ) (n : E ⇒ N) → u g ∘ ⟨ a , n ⟩ ≤ u g ∘ ⟨ a , ℕ.suc n ⟩
  step g a n = <⇒≤ (<-resp-≈ (⟺ (u-at g a n))
                 (⟺ (u-at g a (ℕ.suc n) ○ (refl⟩∘⟨ ℕ.+-sucʳ _ _) ○ ι-suc _)) (<+1 F _))
  fin : ∀ {Δ} (g : Δ ⇒ Γ) → u g ∘ ⟨ id , i ∘ g ⟩ ≈ x g
  fin g = u-at g id (i ∘ g) ○ (refl⟩∘⟨ (ℕ.+-cong (refl⟩∘⟨ identityʳ) refl ○ ⟺ (ℕ.∘-+ m i g))) ○ sym-assoc

ι-nonneg : ∀ (n : Γ ⇒ N) → 0# ≤ ι ∘ n
ι-nonneg n = ≤-resp-≈ F (fromℕᴿ-zero {commutativeRing}) (refl⟩∘⟨ ℕ.+-identityˡ n) (ι-mono ℕ.zero n)

ι-+ : ∀ (m n : Γ ⇒ N) → ι ∘ (m ℕ.+ n) ≈ ι ∘ m + ι ∘ n
ι-+ m n = ⟺ (u-at m n) ○ ≈-ind u v base step m n ○ v-at m n
  where
  u v : N ×ᶜ N ⇒ Carrier
  u = ι ∘ (π₁ ℕ.+ π₂)
  v = ι ∘ π₁ + ι ∘ π₂
  u-at : ∀ {Δ} (a k : Δ ⇒ N) → u ∘ ⟨ a , k ⟩ ≈ ι ∘ (a ℕ.+ k)
  u-at a k = pullʳ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₁ project₂)
  v-at : ∀ {Δ} (a k : Δ ⇒ N) → v ∘ ⟨ a , k ⟩ ≈ ι ∘ a + ι ∘ k
  v-at {Δ} a k = ∘-+ _ _ _ ○ H.+-cong Δ (pullʳ project₁) (pullʳ project₂)
  base : ∀ {Δ} (a : Δ ⇒ N) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩
  base {Δ} a = u-at a ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ a) ○ ⟺ (H.+-identityʳ Δ _)
             ○ H.+-congˡ Δ (⟺ (fromℕᴿ-zero {commutativeRing})) ○ ⟺ (v-at a ℕ.zero)
  step : ∀ {Δ} (a k : Δ ⇒ N) → u ∘ ⟨ a , k ⟩ ≈ v ∘ ⟨ a , k ⟩ → u ∘ ⟨ a , ℕ.suc k ⟩ ≈ v ∘ ⟨ a , ℕ.suc k ⟩
  step {Δ} a k h = u-at a (ℕ.suc k) ○ (refl⟩∘⟨ ℕ.+-sucʳ a k) ○ ι-suc _
                 ○ H.+-congʳ Δ (⟺ (u-at a k) ○ h ○ v-at a k) ○ H.+-assoc Δ _ _ _
                 ○ H.+-congˡ Δ (⟺ (ι-suc k)) ○ ⟺ (v-at a (ℕ.suc k))

ι-· : ∀ (m n : Γ ⇒ N) → ι ∘ (m ℕ.· n) ≈ ι ∘ m · ι ∘ n
ι-· m n = ⟺ (u-at m n) ○ ≈-ind u v base step m n ○ v-at m n
  where
  u v : N ×ᶜ N ⇒ Carrier
  u = ι ∘ (π₁ ℕ.· π₂)
  v = ι ∘ π₁ · ι ∘ π₂
  u-at : ∀ {Δ} (a k : Δ ⇒ N) → u ∘ ⟨ a , k ⟩ ≈ ι ∘ (a ℕ.· k)
  u-at a k = pullʳ (ℕ.∘-· _ _ _ ○ ℕ.·-cong project₁ project₂)
  v-at : ∀ {Δ} (a k : Δ ⇒ N) → v ∘ ⟨ a , k ⟩ ≈ ι ∘ a · ι ∘ k
  v-at {Δ} a k = ∘-· _ _ _ ○ H.*-cong Δ (pullʳ project₁) (pullʳ project₂)
  base : ∀ {Δ} (a : Δ ⇒ N) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩
  base {Δ} a = u-at a ℕ.zero ○ (refl⟩∘⟨ ℕ.·-zeroʳ a) ○ fromℕᴿ-zero {commutativeRing}
             ○ ⟺ (H.zeroʳ Δ _) ○ H.*-congˡ Δ (⟺ (fromℕᴿ-zero {commutativeRing})) ○ ⟺ (v-at a ℕ.zero)
  step : ∀ {Δ} (a k : Δ ⇒ N) → u ∘ ⟨ a , k ⟩ ≈ v ∘ ⟨ a , k ⟩ → u ∘ ⟨ a , ℕ.suc k ⟩ ≈ v ∘ ⟨ a , ℕ.suc k ⟩
  step {Δ} a k h = u-at a (ℕ.suc k) ○ (refl⟩∘⟨ ℕ.·-sucʳ a k) ○ ι-+ _ _
                 ○ H.+-congʳ Δ (⟺ (u-at a k) ○ h ○ v-at a k)
                 ○ solve 2 (λ x y → x :* y :+ x := x :* (y :+ con (+ 1))) refl (ι ∘ a) (ι ∘ k)
                 ○ H.*-congˡ Δ (⟺ (ι-suc k)) ○ ⟺ (v-at a (ℕ.suc k))
    where open RS Δ

------------------------------------------------------------------------
-- 1/(n+1)

r-anti : ∀ (m i : Γ ⇒ N) → 1/[1+ m ℕ.+ i ] ≤ 1/[1+ m ]
r-anti {Γ} m i = 0≤-⇒≤ F (≤-resp-≈ F refl (⟺ eq)
                   (0≤-· (≤⇒0≤- F a≤b) (<⇒≤ (·-pos (r-pos m) (r-pos (m ℕ.+ i))))))
  where
  open RS Γ
  a b ra rb : Γ ⇒ Carrier
  a = ι ∘ ℕ.suc m
  b = ι ∘ ℕ.suc (m ℕ.+ i)
  ra = 1/[1+ m ]
  rb = 1/[1+ m ℕ.+ i ]
  a≤b : a ≤ b
  a≤b = ≤-resp-≈ F refl (refl⟩∘⟨ ℕ.+-sucˡ m i) (ι-mono (ℕ.suc m) i)
  eq : ra - rb ≈ (b - a) · (ra · rb)
  eq = ⟺ (solve 4 (λ a b ra rb → (b :- a) :* (ra :* rb) := (b :* rb) :* ra :- (a :* ra) :* rb) refl a b ra rb
         ○ H.+-cong Γ (H.*-congʳ Γ (inv-at (m ℕ.+ i)) ○ H.*-identityˡ Γ ra)
                      (H.-‿cong Γ (H.*-congʳ Γ (inv-at m) ○ H.*-identityˡ Γ rb)))

-- 1/(P (n + 1) + n + 1) · L ≤ 1/(n + 1) when L ≤ P + 1: rescaling the
-- index by P + 1 absorbs a factor L.
r-scale : ∀ {P : Γ ⇒ N} (n : Γ ⇒ N) {L : Γ ⇒ Carrier} → L ≤ ι ∘ ℕ.suc P →
          1/[1+ (P ℕ.· ℕ.suc n) ℕ.+ n ] · L ≤ 1/[1+ n ]
r-scale {Γ} {P} n L≤ = ≤-resp-≈ F refl δp (·-monoˡ-≤ (<⇒≤ (r-pos Ω)) L≤)
  where
  open RS Γ
  Ω = (P ℕ.· ℕ.suc n) ℕ.+ n
  -- ι (Ω + 1) = ι (P + 1) ι (n + 1)
  mult : ι ∘ ℕ.suc Ω ≈ ι ∘ ℕ.suc P · ι ∘ ℕ.suc n
  mult = ι-suc Ω ○ H.+-congʳ Γ (ι-+ _ _ ○ H.+-congʳ Γ (ι-· P (ℕ.suc n) ○ H.*-congˡ Γ (ι-suc n)))
       ○ solve 2 (λ p q → (p :* (q :+ con (+ 1)) :+ q) :+ con (+ 1) := (p :+ con (+ 1)) :* (q :+ con (+ 1)))
               refl (ι ∘ P) (ι ∘ n)
       ○ ⟺ (H.*-cong Γ (ι-suc P) (ι-suc n))
  r = 1/[1+ Ω ]
  δp : r · ι ∘ ℕ.suc P ≈ 1/[1+ n ]
  δp = ⟺ (H.*-identityʳ Γ _) ○ H.*-congˡ Γ (⟺ (inv-at n))
     ○ solve 4 (λ d p q r → (d :* p) :* (q :* r) := ((p :* q) :* d) :* r) refl r (ι ∘ ℕ.suc P) (ι ∘ ℕ.suc n) 1/[1+ n ]
     ○ H.*-congʳ Γ (H.*-congʳ Γ (⟺ mult) ○ inv-at Ω) ○ H.*-identityˡ Γ _

r≤2r : ∀ (n : Γ ⇒ N) → 1/[1+ n ] ≤ 2/[1+ n ]
r≤2r {Γ} n = ≤-resp-≈ F (H.+-identityˡ Γ _) refl (+-mono-≤ F (<⇒≤ (r-pos n)) ≤-refl)

-- 2/(2n + 2) = 1/(n + 1)
r-odd : ∀ (n : Γ ⇒ N) → 2/[1+ ℕ.suc (n ℕ.+ n) ] ≈ 1/[1+ n ]
r-odd {Γ} n =
    ⟺ (H.*-identityʳ Γ _) ○ H.*-congˡ Γ (⟺ (inv-at n))
  ○ solve 3 (λ h c rn → (h :+ h) :* (c :* rn) := ((c :+ c) :* h) :* rn) refl h c rn
  ○ H.*-congʳ Γ (H.*-congʳ Γ (⟺ t≈2c) ○ inv-at (ℕ.suc (n ℕ.+ n))) ○ H.*-identityˡ Γ rn
  where
  open RS Γ
  h c rn : Γ ⇒ Carrier
  h = 1/[1+ ℕ.suc (n ℕ.+ n) ]
  c = ι ∘ ℕ.suc n
  rn = 1/[1+ n ]
  t≈2c : ι ∘ ℕ.suc (ℕ.suc (n ℕ.+ n)) ≈ c + c
  t≈2c = ι-suc _ ○ H.+-congʳ Γ (ι-suc _ ○ H.+-congʳ Γ (ι-+ n n))
       ○ solve 1 (λ z → ((z :+ z) :+ con (+ 1)) :+ con (+ 1) := (z :+ con (+ 1)) :+ (z :+ con (+ 1))) refl (ι ∘ n)
       ○ ⟺ (H.+-cong Γ (ι-suc n) (ι-suc n))

------------------------------------------------------------------------
-- The bridge

limit⇒rate : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} → IsLimit F x l → LimitRate x l π₂
limit⇒rate {x = x} L = mkRate λ g k i →
  within-mono (≤-trans (r-anti k i) (r≤2r k))
    (within-resp refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ project₂) refl)) refl
      (IsLimit.converges L g (k ℕ.+ i)))

limit⇒converges : IsArchimedean F → ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} →
                  IsLimit F x l → Converges x l
limit⇒converges arch L = rate⇒converges arch (limit⇒rate L)

-- With a rate μ, the subsequence n ↦ x (μ (2n + 1)) has l as an IsLimit.
odd-sub : ∀ (x : Γ ×ᶜ N ⇒ Carrier) (μ : Γ ×ᶜ N ⇒ N) → Γ ×ᶜ N ⇒ Carrier
odd-sub x μ = x ∘ ⟨ π₁ , μ ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩ ⟩

rate⇒limit : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} →
             LimitRate x l μ → IsLimit F (odd-sub x μ) l
rate⇒limit {x = x} {l} {μ} L = record { converges = λ g n →
  within-resp (r-odd n) ((refl⟩∘⟨ ⟺ (inner g n)) ○ sym-assoc) refl (rate L g (ℕ.suc (n ℕ.+ n)) ℕ.zero) }
  where
  inner : ∀ {Δ} (g : Δ ⇒ _) (n : Δ ⇒ N) →
          ⟨ π₁ , μ ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩ ⟩ ∘ ⟨ g , n ⟩ ≈ ⟨ g , μ ∘ ⟨ g , ℕ.suc (n ℕ.+ n) ⟩ ℕ.+ ℕ.zero ⟩
  inner g n = ⟨⟩∘ ○ ⟨⟩-cong₂ project₁
    (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ (ℕ.∘-+ π₂ π₂ _ ○ ℕ.+-cong project₂ project₂))) ○ ⟺ (ℕ.+-zeroʳ _))

------------------------------------------------------------------------
-- Slack: in an Archimedean field, a bound that holds up to every
-- 1/(j+1) holds exactly.

≤-slack : IsArchimedean F → ∀ {a b : Γ ⇒ Carrier} →
          (∀ {Δ} (h : Δ ⇒ Γ) (j : Δ ⇒ N) → a ∘ h ≤ b ∘ h + 1/[1+ j ]) → a ≤ b
≤-slack arch {a} {b} bd = mk≤ λ g lt →
  runᴸ initial-descends (mapᴸ (λ k (j , le) → go g k j le (bd (g ∘ k) j)) (small arch (<⇒0<- F lt)))
  where
  go : ∀ {Δ D} (g : Δ ⇒ _) (k : D ⇒ Δ) (j : D ⇒ N) → 2/[1+ j ] ≤ (a ∘ g - b ∘ g) ∘ k →
       a ∘ g ∘ k ≤ b ∘ g ∘ k + 1/[1+ j ] → IsInitial D
  go {D = D} g k j le up = <-irrefl (≤-<-trans up (<-≤-trans lt₁ le₂))
    where
    open RS D
    B = b ∘ g ∘ k
    r<2r : 1/[1+ j ] < 2/[1+ j ]
    r<2r = <-resp-≈ (H.+-identityˡ D _) refl (+-mono-< 1/[1+ j ] (r-pos j))
    lt₁ : B + 1/[1+ j ] < B + 2/[1+ j ]
    lt₁ = <-resp-≈ (H.+-comm D _ _) (H.+-comm D _ _) (+-mono-< B r<2r)
    eq : B + (a ∘ g - b ∘ g) ∘ k ≈ a ∘ g ∘ k
    eq = H.+-congˡ D (∘-− (a ∘ g) (b ∘ g) k ○ H.+-cong D assoc (H.-‿cong D assoc))
       ○ solve 2 (λ A B → B :+ (A :- B) := A) refl (a ∘ g ∘ k) B
    le₂ : B + 2/[1+ j ] ≤ a ∘ g ∘ k
    le₂ = ≤-resp-≈ F refl eq (+-mono-≤ F ≤-refl le)

within-slack : IsArchimedean F → ∀ {ε a b : Γ ⇒ Carrier} →
               (∀ {Δ} (h : Δ ⇒ Γ) (j : Δ ⇒ N) → W (ε ∘ h + 1/[1+ j ]) (a ∘ h) (b ∘ h)) → W ε a b
within-slack arch {ε} {a} {b} w = Spec.mkWithin
  (≤-slack arch λ h j → ≤-resp-≈ F (⟺ (∘-− a b h)) refl (Spec.Within.upper (w h j)))
  (≤-slack arch λ h j → ≤-resp-≈ F (⟺ (∘-− b a h)) refl (Spec.Within.lower (w h j)))


------------------------------------------------------------------------
-- Rates and regularity give Cauchy moduli

private
  odd : ∀ {Δ} → Δ ⇒ N → Δ ⇒ N
  odd n = ℕ.suc (n ℕ.+ n)

  odd-cong : ∀ {Δ} {n n′ : Δ ⇒ N} → n ≈ n′ → odd n ≈ odd n′
  odd-cong p = refl⟩∘⟨ ℕ.+-cong p p

  odd-∘ : ∀ {Δ E} (n : Δ ⇒ N) (h : E ⇒ Δ) → odd n ∘ h ≈ odd (n ∘ h)
  odd-∘ n h = assoc ○ (refl⟩∘⟨ ℕ.∘-+ n n h)

  -- odd π₂ at a point
  odd-pt : ∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) → odd π₂ ∘ ⟨ g , k ⟩ ≈ odd k
  odd-pt g k = odd-∘ π₂ _ ○ odd-cong project₂

-- A sequence with a rate is Cauchy: both terms are within 1/(2k+2) of
-- the limit at index μ (4k + 3).
rate⇒cauchy : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} {μ : Γ ×ᶜ N ⇒ N} →
              LimitRate x l μ → CauchyModulus x (μ ∘ ⟨ π₁ , odd (odd π₂) ⟩)
rate⇒cauchy {x = x} {l} {μ} L = mkCauchy λ g k i j →
  within-resp (H.+-cong _ (r-odd (odd k)) (r-odd (odd k)) ○ r-odd k) (at g k i) (at g k j)
    (within-trans (rate L g (odd (odd k)) i) (within-sym (rate L g (odd (odd k)) j)))
  where
  at : ∀ {Δ} (g : Δ ⇒ _) (k i : Δ ⇒ N) →
       x ∘ ⟨ g , μ ∘ ⟨ g , odd (odd k) ⟩ ℕ.+ i ⟩ ≈ x ∘ ⟨ g , (μ ∘ ⟨ π₁ , odd (odd π₂) ⟩) ∘ ⟨ g , k ⟩ ℕ.+ i ⟩
  at g k i = refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁
               (odd-∘ (odd π₂) _ ○ odd-cong (odd-pt g k))))) refl)

-- A regular sequence is Cauchy with the modulus 2k + 1.
regular⇒cauchy : ∀ {x : Γ ×ᶜ N ⇒ Carrier} → IsRegular F x → CauchyModulus x (odd π₂)
regular⇒cauchy {x = x} R = mkCauchy λ g k i j →
  within-resp refl (at g k i) (at g k j)
    (within-mono (≤-resp-≈ F refl (r-odd k) (+-mono-≤ F (r-anti (odd k) i) (r-anti (odd k) j)))
      (IsRegular.modulus R g (odd k ℕ.+ i) (odd k ℕ.+ j)))
  where
  at : ∀ {Δ} (g : Δ ⇒ _) (k i : Δ ⇒ N) → x ∘ ⟨ g , odd k ℕ.+ i ⟩ ≈ x ∘ ⟨ g , odd π₂ ∘ ⟨ g , k ⟩ ℕ.+ i ⟩
  at g k i = refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (odd-pt g k)) refl)
