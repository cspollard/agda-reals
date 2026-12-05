{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Series: partial sums, the comparison test, the geometric series.
--
-- psum a (n) = a 0 + … + a (n − 1), by primitive recursion on N.
--
-- Inequalities are proved by induction on N through the equation
-- max u v = v (≤-ind): ≤ is not a subobject, but this equation is.
--
-- Comparison test (comparison): if |a n| ≤ b n and the partial sums of
-- b have a Cauchy modulus μ, those of a have the modulus
-- k ↦ μ (2k + 1). Through block-dom: |Σ_{m ≤ n < m+i} a n| ≤ Σ b n.
--
-- Geometric series (geometric): for 0 ≤ q < 1 in an Archimedean field,
-- Σ qⁿ converges to 1/(1 − q). The rate comes from Bernoulli's
-- inequality qⁿ (1 + n (1 − q)) ≤ 1 (bernoulli), and the closed form
-- (1 − q) Σ_{i<n} qⁱ = 1 − qⁿ (geo-closed).
--
-- Locally, an explicit rate (geo-rate): with 1/(1 − q)² < M from the
-- Archimedean property, the index M (k + 1) is within 1/(k + 1).
-- The alternating series test is in Alternating; it uses the blocks
-- blk s (m, i) = s m + … + s (m+i−1) exported here.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Series
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; <⇒0<-; inv-pos; 0<1′; neg-≤)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-suc; fromℕᴿ-zero)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (0≤-·; ·-monoˡ-≤)
open import Reals.Analysis.Limits regular extensive pnno F using (Converges; Tail; mkTail)
open import Reals.Analysis.Cauchy regular extensive pnno F using (CauchyModulus; mkCauchy; cauchy; LimitRate; mkRate)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-nonneg; ι-suc; ι-mono; ι-·; r-odd; r≤2r; ≈-ind; rate⇒cauchy)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Lattice.Lattice regular extensive F M using (max; max-∘; max-≤; ≤-maxˡ; ≤-maxʳ; max-right)

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  suc∘ : ∀ {Δ E} (m : Δ ⇒ N) (h : E ⇒ Δ) → ℕ.suc m ∘ h ≈ ℕ.suc (m ∘ h)
  suc∘ m h = assoc

  minus0 : ∀ (x : Γ ⇒ C) → x - 0# ≈ x
  minus0 {Γ} x = solve 1 (λ z → z :- con (+ 0) := z) refl x
    where open RS Γ

  zero-minus : ∀ (x : Γ ⇒ C) → 0# - x ≈ - x
  zero-minus {Γ} x = solve 1 (λ z → con (+ 0) :- z := :- z) refl x
    where open RS Γ

  -- evaluation at a pair
  at₁ : ∀ {A B X} (f : A ⇒ X) (p : Δ ⇒ A) (n : Δ ⇒ B) → (f ∘ π₁) ∘ ⟨ p , n ⟩ ≈ f ∘ p
  at₁ f p n = pullʳ project₁

------------------------------------------------------------------------
-- Induction on N for ≤ and ≈

private
  max⇒le : ∀ {x y : Γ ⇒ C} → max x y ≈ y → x ≤ y
  max⇒le {x = x} {y} eq = ≤-resp-≈ F refl eq (≤-maxˡ x y)

≤-ind : ∀ {A} (u v : A ×ᶜ N ⇒ C) →
        (∀ {Δ} (a : Δ ⇒ A) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ v ∘ ⟨ a , ℕ.zero ⟩) →
        (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≤ v ∘ ⟨ a , n ⟩ →
           u ∘ ⟨ a , ℕ.suc n ⟩ ≤ v ∘ ⟨ a , ℕ.suc n ⟩) →
        ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≤ v ∘ ⟨ a , n ⟩
≤-ind {A} u v base step a n =
  out a n (N-ind-⊩ φ (λ b → into b ℕ.zero (base b))
                     (λ b m q → into b (ℕ.suc m) (step b m (out b m q))) a n)
  where
  E = Eqₛ C
  w : A ×ᶜ N ⇒ C
  w = max u v
  φ : Sub (A ×ᶜ N)
  φ = ⟨ w , v ⟩ ^* E
  into : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → u ∘ ⟨ b , m ⟩ ≤ v ∘ ⟨ b , m ⟩ → ⟨ b , m ⟩ ⊩ φ
  into b m p = from (⊩-^* ⟨ w , v ⟩ {E}) (⊩-resp-≈ {φ = E} (⟺ ⟨⟩∘) (from ⊩-Eq (max-∘ u v _ ○ max-right p)))
  out : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → ⟨ b , m ⟩ ⊩ φ → u ∘ ⟨ b , m ⟩ ≤ v ∘ ⟨ b , m ⟩
  out b m q = max⇒le (⟺ (max-∘ u v _) ○ to ⊩-Eq (⊩-resp-≈ {φ = E} ⟨⟩∘ (to (⊩-^* ⟨ w , v ⟩ {E}) q)))


------------------------------------------------------------------------
-- Domination: if x and y start at 0 and grow by c and d with |c| ≤ d,
-- then |x| ≤ y.

dominate : ∀ {A} (x y c d : A ×ᶜ N ⇒ C) →
  (∀ {Δ} (a : Δ ⇒ A) → x ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#) →
  (∀ {Δ} (a : Δ ⇒ A) → y ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → x ∘ ⟨ a , ℕ.suc n ⟩ ≈ x ∘ ⟨ a , n ⟩ + c ∘ ⟨ a , n ⟩) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → y ∘ ⟨ a , ℕ.suc n ⟩ ≈ y ∘ ⟨ a , n ⟩ + d ∘ ⟨ a , n ⟩) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → W (d ∘ ⟨ a , n ⟩) (c ∘ ⟨ a , n ⟩) 0#) →
  ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → W (y ∘ ⟨ a , n ⟩) (x ∘ ⟨ a , n ⟩) 0#
dominate {A} x y c d x0 y0 xs ys cd a n =
  mkWithin (≤-resp-≈ F (⟺ (minus0 _)) refl (≤-ind x y base₁ step₁ a n))
           (≤-resp-≈ F (∘-- x _ ○ ⟺ (zero-minus _)) refl (≤-ind (- x) y base₂ step₂ a n))
  where
  c≤d : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → c ∘ ⟨ a , n ⟩ ≤ d ∘ ⟨ a , n ⟩
  c≤d a n = ≤-resp-≈ F (minus0 _) refl (Within.upper (cd a n))
  -c≤d : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → - (c ∘ ⟨ a , n ⟩) ≤ d ∘ ⟨ a , n ⟩
  -c≤d a n = ≤-resp-≈ F (zero-minus _) refl (Within.lower (cd a n))
  base₁ : ∀ {Δ} (a : Δ ⇒ A) → x ∘ ⟨ a , ℕ.zero ⟩ ≤ y ∘ ⟨ a , ℕ.zero ⟩
  base₁ a = ≤-resp-≈ F (⟺ (x0 a)) (⟺ (y0 a)) ≤-refl
  step₁ : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → x ∘ ⟨ a , n ⟩ ≤ y ∘ ⟨ a , n ⟩ →
          x ∘ ⟨ a , ℕ.suc n ⟩ ≤ y ∘ ⟨ a , ℕ.suc n ⟩
  step₁ a n p = ≤-resp-≈ F (⟺ (xs a n)) (⟺ (ys a n)) (+-mono-≤ F p (c≤d a n))
  base₂ : ∀ {Δ} (a : Δ ⇒ A) → (- x) ∘ ⟨ a , ℕ.zero ⟩ ≤ y ∘ ⟨ a , ℕ.zero ⟩
  base₂ {Δ} a = ≤-resp-≈ F (⟺ (H.-‿cong Δ (x0 a) ○ ⟺ (zero-minus {Δ} 0#) ○ minus0 {Δ} 0#) ○ ⟺ (∘-- x _))
                           (⟺ (y0 a)) ≤-refl
  step₂ : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → (- x) ∘ ⟨ a , n ⟩ ≤ y ∘ ⟨ a , n ⟩ →
          (- x) ∘ ⟨ a , ℕ.suc n ⟩ ≤ y ∘ ⟨ a , ℕ.suc n ⟩
  step₂ {Δ} a n p =
    ≤-resp-≈ F (⟺ (∘-- x _ ○ H.-‿cong Δ (xs a n) ○ neg-+ _ _ ○ H.+-congʳ Δ (⟺ (∘-- x _)))) (⟺ (ys a n))
      (+-mono-≤ F p (-c≤d a n))
    where
    neg-+ : ∀ (u v : Δ ⇒ C) → - (u + v) ≈ - u + - v
    neg-+ u v = solve 2 (λ u v → :- (u :+ v) := :- u :+ :- v) refl u v
      where open RS Δ

------------------------------------------------------------------------
-- Partial sums

module _ {Γ} (a : Γ ×ᶜ N ⇒ C) where

  psum : Γ ×ᶜ N ⇒ C
  psum = ℕ.primrec 0# (π₂ ∘ π₂ + a ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩)

  psum-zero : ∀ {Δ} (g : Δ ⇒ Γ) → psum ∘ ⟨ g , ℕ.zero ⟩ ≈ 0#
  psum-zero g = ℕ.primrec-zero g ○ ∘-0 g

  psum-suc : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
             psum ∘ ⟨ g , ℕ.suc n ⟩ ≈ psum ∘ ⟨ g , n ⟩ + a ∘ ⟨ g , n ⟩
  psum-suc {Δ} g n = ℕ.primrec-suc g n ○ ∘-+ _ _ _
    ○ H.+-cong Δ (pullʳ project₂ ○ project₂)
                 (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂ ○ project₁)))

------------------------------------------------------------------------
-- Blocks: sequences over A = Γ × N, the second component the block's
-- start. blk s (m, i) = s m + … + s (m+i−1), grown by sh s (m, i) = s (m+i).

module _ {Γ : Obj} where

  sh : Γ ×ᶜ N ⇒ C → (Γ ×ᶜ N) ×ᶜ N ⇒ C
  sh s = s ∘ ⟨ π₁ ∘ π₁ , (π₂ ∘ π₁) ℕ.+ π₂ ⟩

  sh-at : ∀ (s : Γ ×ᶜ N ⇒ C) {Δ} (p : Δ ⇒ Γ ×ᶜ N) (n : Δ ⇒ N) →
          sh s ∘ ⟨ p , n ⟩ ≈ s ∘ ⟨ π₁ ∘ p , (π₂ ∘ p) ℕ.+ n ⟩
  sh-at s p n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))

  blk : Γ ×ᶜ N ⇒ C → (Γ ×ᶜ N) ×ᶜ N ⇒ C
  blk s = sh (psum s) - psum s ∘ π₁

  blk-at : ∀ (s : Γ ×ᶜ N ⇒ C) {Δ} (p : Δ ⇒ Γ ×ᶜ N) (n : Δ ⇒ N) →
           blk s ∘ ⟨ p , n ⟩ ≈ psum s ∘ ⟨ π₁ ∘ p , (π₂ ∘ p) ℕ.+ n ⟩ - psum s ∘ p
  blk-at s {Δ} p n = ∘-− _ _ _ ○ H.+-cong Δ (sh-at (psum s) p n) (H.-‿cong Δ (at₁ (psum s) p n))

  blk-zero : ∀ (s : Γ ×ᶜ N ⇒ C) {Δ} (p : Δ ⇒ Γ ×ᶜ N) → blk s ∘ ⟨ p , ℕ.zero ⟩ ≈ 0#
  blk-zero s {Δ} p = blk-at s p ℕ.zero
    ○ H.+-congʳ Δ ((refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-zeroʳ _)) ○ ⟨⟩-η-at)
    ○ H.-‿inverseʳ Δ _
    where
    ⟨⟩-η-at : psum s ∘ ⟨ π₁ ∘ p , π₂ ∘ p ⟩ ≈ psum s ∘ p
    ⟨⟩-η-at = refl⟩∘⟨ g-η

  blk-suc : ∀ (s : Γ ×ᶜ N ⇒ C) {Δ} (p : Δ ⇒ Γ ×ᶜ N) (n : Δ ⇒ N) →
            blk s ∘ ⟨ p , ℕ.suc n ⟩ ≈ blk s ∘ ⟨ p , n ⟩ + sh s ∘ ⟨ p , n ⟩
  blk-suc s {Δ} p n = blk-at s p (ℕ.suc n)
    ○ H.+-congʳ Δ ((refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _)) ○ psum-suc s _ _)
    ○ solve 3 (λ u v w → (u :+ v) :- w := (u :- w) :+ v) refl _ _ _
    ○ H.+-cong Δ (⟺ (blk-at s p n)) (⟺ (sh-at s p n))
    where open RS Δ

  -- at a pair ⟨ g , m ⟩
  sh-pt : ∀ (s : Γ ×ᶜ N ⇒ C) {Δ} (g : Δ ⇒ Γ) (m n : Δ ⇒ N) →
          sh s ∘ ⟨ ⟨ g , m ⟩ , n ⟩ ≈ s ∘ ⟨ g , m ℕ.+ n ⟩
  sh-pt s g m n = sh-at s _ n ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.+-cong project₂ refl))

  blk-pt : ∀ (s : Γ ×ᶜ N ⇒ C) {Δ} (g : Δ ⇒ Γ) (m n : Δ ⇒ N) →
           blk s ∘ ⟨ ⟨ g , m ⟩ , n ⟩ ≈ psum s ∘ ⟨ g , m ℕ.+ n ⟩ - psum s ∘ ⟨ g , m ⟩
  blk-pt s {Δ} g m n = blk-at s _ n ○ H.+-congʳ Δ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.+-cong project₂ refl))

------------------------------------------------------------------------
-- A block of a series is dominated by the same block of its bound

module _ {Γ} {a b : Γ ×ᶜ N ⇒ C}
         (dom : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (b ∘ ⟨ g , n ⟩) (a ∘ ⟨ g , n ⟩) 0#) where

  -- |a m + … + a (m+i−1)| ≤ b m + … + b (m+i−1)
  block-dom : ∀ {Δ} (g : Δ ⇒ Γ) (m i : Δ ⇒ N) →
    W (psum b ∘ ⟨ g , m ℕ.+ i ⟩ - psum b ∘ ⟨ g , m ⟩) (psum a ∘ ⟨ g , m ℕ.+ i ⟩ - psum a ∘ ⟨ g , m ⟩) 0#
  block-dom g m i = within-resp (blk-at b p i ○ ev b) (blk-at a p i ○ ev a) refl
    (dominate (blk a) (blk b) (sh a) (sh b) (blk-zero a) (blk-zero b) (blk-suc a) (blk-suc b)
              (λ q n → within-resp (⟺ (sh-at b q n)) (⟺ (sh-at a q n)) refl (dom _ _)) p i)
    where
    p = ⟨ g , m ⟩
    ev : ∀ (s : Γ ×ᶜ N ⇒ C) → psum s ∘ ⟨ π₁ ∘ p , (π₂ ∘ p) ℕ.+ i ⟩ - psum s ∘ p ≈
                             psum s ∘ ⟨ g , m ℕ.+ i ⟩ - psum s ∘ ⟨ g , m ⟩
    ev s = H.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (ℕ.+-cong project₂ refl))

------------------------------------------------------------------------
-- The comparison test

  comparison : ∀ {μ : Γ ×ᶜ N ⇒ N} → CauchyModulus (psum b) μ →
               CauchyModulus (psum a) (μ ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩)
  comparison {μ} cb = mkCauchy λ g k i j →
    within-resp (H.+-cong _ refl refl ○ r-odd k) (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (μ′-at g k)) refl))
                (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-cong (⟺ (μ′-at g k)) refl))
      (within-trans (half g k i) (within-sym (half g k j)))
    where
    k′ : ∀ {Δ} → Δ ⇒ N → Δ ⇒ N
    k′ k = ℕ.suc (k ℕ.+ k)
    μ′-at : ∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) → (μ ∘ ⟨ π₁ , ℕ.suc (π₂ ℕ.+ π₂) ⟩) ∘ ⟨ g , k ⟩ ≈ μ ∘ ⟨ g , k′ k ⟩
    μ′-at g k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (suc∘ _ _ ○ (refl⟩∘⟨ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ project₂))))
    half : ∀ {Δ} (g : Δ ⇒ Γ) (k i : Δ ⇒ N) →
           W 1/[1+ k′ k ] (psum a ∘ ⟨ g , μ ∘ ⟨ g , k′ k ⟩ ℕ.+ i ⟩) (psum a ∘ ⟨ g , μ ∘ ⟨ g , k′ k ⟩ ⟩)
    half {Δ} g k i = from within-0 (chain (block-dom g m i) bnd)
      where
      m = μ ∘ ⟨ g , k′ k ⟩
      bnd : W 1/[1+ k′ k ] (psum b ∘ ⟨ g , m ℕ.+ i ⟩ - psum b ∘ ⟨ g , m ⟩) 0#
      bnd = to within-0 (within-resp refl refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-zeroʳ m)) (cauchy cb g (k′ k) i ℕ.zero))
      chain : ∀ {ε t d : Δ ⇒ C} → W t d 0# → W ε t 0# → W ε d 0#
      chain {ε} {t} {d} w v = mkWithin (≤-trans (Within.upper w) t≤ε) (≤-trans (Within.lower w) t≤ε)
        where
        t≤ε : t ≤ ε
        t≤ε = ≤-resp-≈ F (minus0 t) refl (Within.upper v)

------------------------------------------------------------------------
-- Small facts about ≤ used below

private
  0≤-+ : ∀ {x y : Γ ⇒ C} → 0# ≤ x → 0# ≤ y → 0# ≤ x + y
  0≤-+ {Γ} px py = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F px py)

  0≤1 : 0# {Γ} ≤ 1#
  0≤1 = <⇒≤ (0<1′ F)

  0≤∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# ≤ x → 0# ≤ x ∘ h
  0≤∘ h p = ≤-resp-≈ F (∘-0 h) refl (≤-stable h p)

  -- if 0 ≤ y then x − y ≤ x
  sub-≤ : ∀ {x y : Γ ⇒ C} → 0# ≤ y → x - y ≤ x
  sub-≤ {Γ} {x} {y} p = 0≤-⇒≤ F (≤-resp-≈ F refl (solve 2 (λ x y → y := x :- (x :- y)) refl x y) p)
    where open RS Γ

------------------------------------------------------------------------
-- Powers and the geometric series

module _ {Γ} (q : Γ ⇒ C) where

  pow : Γ ×ᶜ N ⇒ C
  pow = ℕ.primrec 1# (π₂ ∘ π₂ · q ∘ π₁)

  pow-zero : ∀ {Δ} (g : Δ ⇒ Γ) → pow ∘ ⟨ g , ℕ.zero ⟩ ≈ 1#
  pow-zero g = ℕ.primrec-zero g ○ ∘-1 g

  pow-suc : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → pow ∘ ⟨ g , ℕ.suc n ⟩ ≈ pow ∘ ⟨ g , n ⟩ · q ∘ g
  pow-suc {Δ} g n = ℕ.primrec-suc g n ○ ∘-· _ _ _
    ○ H.*-cong Δ (pullʳ project₂ ○ project₂) (pullʳ project₁)

  -- (1 − q) (1 + q + … + qⁿ⁻¹) = 1 − qⁿ
  geo-closed : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
               (1# - q ∘ g) · psum pow ∘ ⟨ g , n ⟩ ≈ 1# - pow ∘ ⟨ g , n ⟩
  geo-closed g n = ⟺ (u-at g n) ○ ≈-ind u v base step g n ○ v-at g n
    where
    u v : Γ ×ᶜ N ⇒ C
    u = (1# - q ∘ π₁) · psum pow
    v = 1# - pow
    u-at : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ (1# - q ∘ a) · psum pow ∘ ⟨ a , n ⟩
    u-at {Δ} a n = ∘-· _ _ _ ○ H.*-congʳ Δ (∘-− _ _ _ ○ H.+-cong Δ (∘-1 _) (H.-‿cong Δ (at₁ q a n)))
    v-at : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) → v ∘ ⟨ a , n ⟩ ≈ 1# - pow ∘ ⟨ a , n ⟩
    v-at {Δ} a n = ∘-− _ _ _ ○ H.+-congʳ Δ (∘-1 _)
    base : ∀ {Δ} (a : Δ ⇒ Γ) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩
    base {Δ} a = u-at a ℕ.zero ○ H.*-congˡ Δ (psum-zero pow a)
      ○ solve 1 (λ q → (con (+ 1) :- q) :* con (+ 0) := con (+ 1) :- con (+ 1)) refl (q ∘ a)
      ○ H.+-congˡ Δ (H.-‿cong Δ (⟺ (pow-zero a))) ○ ⟺ (v-at a ℕ.zero)
      where open RS Δ
    step : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩ →
           u ∘ ⟨ a , ℕ.suc n ⟩ ≈ v ∘ ⟨ a , ℕ.suc n ⟩
    step {Δ} a n h = u-at a (ℕ.suc n) ○ H.*-congˡ Δ (psum-suc pow a n)
      ○ solve 3 (λ q S P → (con (+ 1) :- q) :* (S :+ P) := (con (+ 1) :- q) :* S :+ (P :- P :* q)) refl (q ∘ a) S P
      ○ H.+-congʳ Δ (⟺ (u-at a n) ○ h ○ v-at a n)
      ○ solve 2 (λ q P → (con (+ 1) :- P) :+ (P :- P :* q) := con (+ 1) :- P :* q) refl (q ∘ a) P
      ○ H.+-congˡ Δ (H.-‿cong Δ (⟺ (pow-suc a n))) ○ ⟺ (v-at a (ℕ.suc n))
      where
      open RS Δ
      S P : Δ ⇒ C
      S = psum pow ∘ ⟨ a , n ⟩
      P = pow ∘ ⟨ a , n ⟩

  module _ (0≤q : 0# ≤ q) (q<1 : q < 1#) where

    pow-nonneg : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → 0# ≤ pow ∘ ⟨ g , n ⟩
    pow-nonneg g n = ≤-resp-≈ F (∘-0 _) refl (≤-ind 0# pow base step g n)
      where
      base : ∀ {Δ} (a : Δ ⇒ Γ) → 0# ∘ ⟨ a , ℕ.zero ⟩ ≤ pow ∘ ⟨ a , ℕ.zero ⟩
      base a = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (pow-zero a)) 0≤1
      step : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) → 0# ∘ ⟨ a , n ⟩ ≤ pow ∘ ⟨ a , n ⟩ →
             0# ∘ ⟨ a , ℕ.suc n ⟩ ≤ pow ∘ ⟨ a , ℕ.suc n ⟩
      step a n p = ≤-resp-≈ F (⟺ (∘-0 _)) (⟺ (pow-suc a n))
                     (0≤-· (≤-resp-≈ F (∘-0 _) refl p) (0≤∘ a 0≤q))

    -- Bernoulli: qⁿ (1 + n (1 − q)) ≤ 1
    bernoulli : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
                pow ∘ ⟨ g , n ⟩ · (1# + ι ∘ n · (1# - q ∘ g)) ≤ 1#
    bernoulli g n = ≤-resp-≈ F (u-at g n) (∘-1 _) (≤-ind u 1# base step g n)
      where
      u : Γ ×ᶜ N ⇒ C
      u = pow · (1# + ι ∘ π₂ · (1# - q ∘ π₁))
      u-at : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) →
             u ∘ ⟨ a , n ⟩ ≈ pow ∘ ⟨ a , n ⟩ · (1# + ι ∘ n · (1# - q ∘ a))
      u-at {Δ} a n = ∘-· _ _ _ ○ H.*-congˡ Δ (∘-+ _ _ _ ○ H.+-cong Δ (∘-1 _)
        (∘-· _ _ _ ○ H.*-cong Δ (pullʳ project₂)
          (∘-− _ _ _ ○ H.+-cong Δ (∘-1 _) (H.-‿cong Δ (at₁ q a n)))))
      base : ∀ {Δ} (a : Δ ⇒ Γ) → u ∘ ⟨ a , ℕ.zero ⟩ ≤ 1# ∘ ⟨ a , ℕ.zero ⟩
      base {Δ} a = ≤-resp-≈ F e₀ (⟺ (∘-1 _)) ≤-refl
        where
        open RS Δ
        e₀ : 1# ≈ u ∘ ⟨ a , ℕ.zero ⟩
        e₀ = ⟺ (u-at a ℕ.zero ○ H.*-cong Δ (pow-zero a)
                 (H.+-congˡ Δ (H.*-congʳ Δ (fromℕᴿ-zero {commutativeRing})))
               ○ solve 1 (λ q → con (+ 1) :* (con (+ 1) :+ con (+ 0) :* (con (+ 1) :- q)) := con (+ 1)) refl (q ∘ a))
      step : ∀ {Δ} (a : Δ ⇒ Γ) (n : Δ ⇒ N) → u ∘ ⟨ a , n ⟩ ≤ 1# ∘ ⟨ a , n ⟩ →
             u ∘ ⟨ a , ℕ.suc n ⟩ ≤ 1# ∘ ⟨ a , ℕ.suc n ⟩
      step {Δ} a n p = ≤-resp-≈ F (⟺ e₁) (⟺ (∘-1 _))
        (≤-trans (sub-≤ Y≥0) (≤-resp-≈ F (u-at a n) (∘-1 _) p))
        where
        open RS Δ
        P Q K : Δ ⇒ C
        P = pow ∘ ⟨ a , n ⟩
        Q = q ∘ a
        K = ι ∘ n
        Y : Δ ⇒ C
        Y = P · ((ι ∘ ℕ.suc n) · ((1# - Q) · (1# - Q)))
        Y≥0 : 0# ≤ Y
        Y≥0 = 0≤-· (pow-nonneg a n) (0≤-· (ι-nonneg (ℕ.suc n)) (0≤-· t≥0 t≥0))
          where
          t≥0 : 0# ≤ 1# - Q
          t≥0 = <⇒≤ (<⇒0<- F (<-resp-≈ refl (∘-1 a) (<-stable a q<1)))
        e₁ : u ∘ ⟨ a , ℕ.suc n ⟩ ≈ P · (1# + K · (1# - Q)) - Y
        e₁ = u-at a (ℕ.suc n)
          ○ H.*-cong Δ (pow-suc a n) (H.+-congˡ Δ (H.*-congʳ Δ (ι-suc n)))
          ○ solve 3 (λ P Q K → (P :* Q) :* (con (+ 1) :+ (K :+ con (+ 1)) :* (con (+ 1) :- Q))
                      := P :* (con (+ 1) :+ K :* (con (+ 1) :- Q))
                         :- P :* ((K :+ con (+ 1)) :* ((con (+ 1) :- Q) :* (con (+ 1) :- Q)))) refl P Q K
          ○ H.+-congˡ Δ (H.-‿cong Δ (H.*-congˡ Δ (H.*-congʳ Δ (⟺ (ι-suc n)))))

    -- the tail bound: qⁿ/(1 − q) ≤ η once η (1 − q)² n ≥ 1
    module _ {ρ : Γ ⇒ C} (inv : (1# - q) · ρ ≈ 1#) where

      private
        t : Γ ⇒ C
        t = 1# - q

        0<t : 0# < t
        0<t = <⇒0<- F q<1

        0≤ρ : 0# ≤ ρ
        0≤ρ = <⇒≤ (inv-pos F 0<t inv)

        t-at : ∀ {Δ} (g : Δ ⇒ Γ) → t ∘ g ≈ 1# - q ∘ g
        t-at {Δ} g = ∘-− _ _ _ ○ H.+-congʳ Δ (∘-1 g)

      geo-tail : ∀ {Δ} (g : Δ ⇒ Γ) (η : Δ ⇒ C) (n : Δ ⇒ N) → 0# ≤ η →
                 1# ≤ (η · (t ∘ g · t ∘ g)) · ι ∘ n →
                 pow ∘ ⟨ g , n ⟩ · ρ ∘ g ≤ η
      geo-tail {Δ} g η n 0≤η big = 0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Δ 0#) (⟺ eq)
          (+-mono-≤ F (0≤-+ (0≤-· 0≤η A≥0) (0≤-· (0≤-· (pow-nonneg g n) (0≤∘ g 0≤ρ)) (≤⇒0≤- F big)))
                      (≤-reflexive (⟺ (H.*-congˡ Δ tρ0 ○ H.zeroʳ Δ _)))))
        where
        open RS Δ
        P R T K : Δ ⇒ C
        P = pow ∘ ⟨ g , n ⟩
        R = ρ ∘ g
        T = t ∘ g
        K = ι ∘ n
        ≤-reflexive : ∀ {x y : Δ ⇒ C} → x ≈ y → x ≤ y
        ≤-reflexive p = ≤-resp-≈ F refl p ≤-refl
        tρ0 : 1# - T · R ≈ 0#
        tρ0 = H.+-congˡ Δ (H.-‿cong Δ (⟺ (∘-· t ρ g) ○ (inv ⟩∘⟨refl) ○ ∘-1 g)) ○ H.-‿inverseʳ Δ 1#
        -- 1 − n t qⁿ ≥ 0, from Bernoulli
        A≥0 : 0# ≤ 1# - K · T · P
        A≥0 = ≤-resp-≈ F (H.+-identityʳ Δ 0#)
                (solve 3 (λ P K T → (con (+ 1) :- P :* (con (+ 1) :+ K :* T)) :+ P := con (+ 1) :- K :* T :* P) refl P K T)
                (+-mono-≤ F (≤⇒0≤- F (≤-resp-≈ F (H.*-congˡ Δ (H.+-congˡ Δ (H.*-congˡ Δ (⟺ (t-at g))))) refl (bernoulli g n)))
                            (pow-nonneg g n))
        eq : η - P · R ≈ (η · (1# - K · T · P) + (P · R) · ((η · (T · T)) · K - 1#)) + η · K · P · T · (1# - T · R)
        eq = solve 5 (λ η P R T K → η :- P :* R
                := (η :* (con (+ 1) :- K :* T :* P) :+ (P :* R) :* ((η :* (T :* T)) :* K :- con (+ 1)))
                   :+ η :* K :* P :* T :* (con (+ 1) :- T :* R)) refl η P R T K

      -- |Σ_{i<n} qⁱ − 1/(1 − q)| ≤ η once η (1 − q)² n ≥ 1
      geo-within : ∀ {D} (G : D ⇒ Γ) (η : D ⇒ C) (n : D ⇒ N) → 0# ≤ η →
                   1# ≤ (η · (t ∘ G · t ∘ G)) · ι ∘ n →
                   W η (psum pow ∘ ⟨ G , n ⟩) (ρ ∘ G)
      geo-within {D} G η n 0≤η big =
        mkWithin (≤-trans (≤-resp-≈ F (⟺ eqS) neg0 (neg-≤ F 0≤PR)) 0≤η)
                 (≤-resp-≈ F (⟺ eqS′) refl (geo-tail G η n 0≤η big))
        where
        open RS D
        S P R Q : D ⇒ C
        S = psum pow ∘ ⟨ G , n ⟩
        P = pow ∘ ⟨ G , n ⟩
        R = ρ ∘ G
        Q = q ∘ G
        0≤PR : 0# ≤ P · R
        0≤PR = 0≤-· (pow-nonneg G n) (0≤∘ G 0≤ρ)
        neg0 : - 0# ≈ 0#
        neg0 = solve 0 (:- con (+ 0) := con (+ 0)) refl
        tR : 1# - (1# - Q) · R ≈ 0#
        tR = H.+-congˡ D (H.-‿cong D (H.*-congʳ D (⟺ (t-at G)) ○ ⟺ (∘-· t ρ G) ○ (inv ⟩∘⟨refl) ○ ∘-1 G))
           ○ H.-‿inverseʳ D 1#
        eqS : S - R ≈ - (P · R)
        eqS = solve 3 (λ Q S R → S :- R := ((con (+ 1) :- Q) :* S) :* R :- R :+ S :* (con (+ 1) :- (con (+ 1) :- Q) :* R))
                refl Q S R
            ○ H.+-cong D (H.+-congʳ D (H.*-congʳ D (geo-closed G n))) (H.*-congˡ D tR)
            ○ solve 3 (λ P R S → (con (+ 1) :- P) :* R :- R :+ S :* con (+ 0) := :- (P :* R)) refl P R S
        eqS′ : R - S ≈ P · R
        eqS′ = solve 2 (λ S R → R :- S := :- (S :- R)) refl S R ○ H.-‿cong D eqS
             ○ solve 1 (λ y → :- (:- y) := y) refl (P · R)

      -- Σ qⁿ = 1/(1 − q)
      geometric : IsArchimedean F → Converges (psum pow) ρ
      geometric arch {Δ} g ε 0<ε =
        mapᴸ (λ k (M , x<M) → M , mkTail λ h j → bound k M x<M h j)
             (IsArchimedean.archimedean arch x)
        where
        c : Δ ⇒ C
        c = ε · (t ∘ g · t ∘ g)
        0<c : 0# < c
        0<c = ·-pos 0<ε (·-pos 0<tg 0<tg)
          where
          0<tg : 0# < t ∘ g
          0<tg = <-resp-≈ (∘-0 g) refl (<-stable g 0<t)
        x : Δ ⇒ C
        x = proj₁ (inverse (#-inr 0<c))
        cx : c · x ≈ 1#
        cx = proj₂ (inverse (#-inr 0<c))

        bound : ∀ {E} (k : E ⇒ Δ) (M : E ⇒ N) → x ∘ k < ι ∘ M →
                ∀ {D} (h : D ⇒ E) (j : D ⇒ N) →
                W ((ε ∘ k) ∘ h) (psum pow ∘ ⟨ (g ∘ k) ∘ h , M ∘ h ℕ.+ j ⟩) (ρ ∘ (g ∘ k) ∘ h)
        bound {E} k M x<M {D} h j = geo-within G η n 0≤η big
          where
          open RS D
          G : D ⇒ Γ
          G = (g ∘ k) ∘ h
          η : D ⇒ C
          η = (ε ∘ k) ∘ h
          n : D ⇒ N
          n = M ∘ h ℕ.+ j
          0≤η : 0# ≤ η
          0≤η = 0≤∘ h (0≤∘ k (<⇒≤ 0<ε))
          -- 1 = c x ≤ c n
          c′ : D ⇒ C
          c′ = η · (t ∘ G · t ∘ G)
          c-at : c ∘ (k ∘ h) ≈ c′
          c-at = ∘-· _ _ _ ○ H.*-cong D sym-assoc (∘-· _ _ _ ○ H.*-cong D tg tg)
            where
            tg : (t ∘ g) ∘ (k ∘ h) ≈ t ∘ G
            tg = assoc ○ (refl⟩∘⟨ sym-assoc)
          cx′ : c′ · ((x ∘ k) ∘ h) ≈ 1#
          cx′ = H.*-cong D (⟺ c-at) assoc ○ ⟺ (∘-· c x (k ∘ h)) ○ (cx ⟩∘⟨refl) ○ ∘-1 _
          x≤n : (x ∘ k) ∘ h ≤ ι ∘ n
          x≤n = ≤-trans (≤-resp-≈ F refl assoc (<⇒≤ (<-stable h x<M))) (ι-mono (M ∘ h) j)
          big : 1# ≤ c′ · ι ∘ n
          big = ≤-resp-≈ F cx′ refl (0≤-⇒≤ F (≤-resp-≈ F refl
                  (solve 3 (λ c a b → c :* (b :- a) := c :* b :- c :* a) refl c′ ((x ∘ k) ∘ h) (ι ∘ n))
                  (0≤-· (0≤-· 0≤η (0≤-· (0≤∘ G (<⇒≤ 0<t)) (0≤∘ G (<⇒≤ 0<t)))) (≤⇒0≤- F x≤n))))

      -- An explicit rate, locally: with 1/(1 − q)² < M, the index
      -- μ k = M (k + 1) gives |Σ_{i<μ k + j} qⁱ − 1/(1 − q)| ≤ 1/(k + 1).
      -- M comes from the Archimedean property, so only locally.
      geo-μ : ∀ {E} → E ⇒ N → E ×ᶜ N ⇒ N
      geo-μ M = (M ∘ π₁) ℕ.· ℕ.suc π₂

      geo-rate : IsArchimedean F →
                 Locally (λ {E} (k : E ⇒ Γ) → Σ[ M ∈ E ⇒ N ]
                   LimitRate (psum pow ∘ (k ⁂ id)) (ρ ∘ k) (geo-μ M))
      geo-rate arch = mapᴸ (λ k (M , x<M) → M , mkRate λ g j i →
                        within-resp refl (⟺ (at k g)) sym-assoc
                          (within-mono (r≤2r j) (bound k M x<M g j i)))
                      (IsArchimedean.archimedean arch x)
        where
        tt : Γ ⇒ C
        tt = t · t
        0<tt : 0# < tt
        0<tt = ·-pos 0<t 0<t
        x : Γ ⇒ C
        x = proj₁ (inverse (#-inr 0<tt))
        ttx : tt · x ≈ 1#
        ttx = proj₂ (inverse (#-inr 0<tt))

        at : ∀ {E D} (k : E ⇒ Γ) (g : D ⇒ E) {n : D ⇒ N} →
             (psum pow ∘ (k ⁂ id)) ∘ ⟨ g , n ⟩ ≈ psum pow ∘ ⟨ k ∘ g , n ⟩
        at k g = assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))

        bound : ∀ {E} (k : E ⇒ Γ) (M : E ⇒ N) → x ∘ k < ι ∘ M →
                ∀ {D} (g : D ⇒ E) (j i : D ⇒ N) →
                W 1/[1+ j ] (psum pow ∘ ⟨ k ∘ g , geo-μ M ∘ ⟨ g , j ⟩ ℕ.+ i ⟩) (ρ ∘ (k ∘ g))
        bound {E} k M x<M {D} g j i = geo-within G η n (<⇒≤ (r-pos j)) big
          where
          open RS D
          G : D ⇒ Γ
          G = k ∘ g
          η : D ⇒ C
          η = 1/[1+ j ]
          m : D ⇒ N
          m = geo-μ M ∘ ⟨ g , j ⟩
          n : D ⇒ N
          n = m ℕ.+ i
          T X I J : D ⇒ C
          T = t ∘ G
          X = x ∘ G
          I = ι ∘ (M ∘ g)
          J = ι ∘ ℕ.suc j
          0≤TT : 0# ≤ T · T
          0≤TT = 0≤-· (0≤∘ G (<⇒≤ 0<t)) (0≤∘ G (<⇒≤ 0<t))
          TTX : (T · T) · X ≈ 1#
          TTX = H.*-congʳ D (⟺ (∘-· t t G)) ○ ⟺ (∘-· tt x G) ○ (ttx ⟩∘⟨refl) ○ ∘-1 G
          X≤I : X ≤ I
          X≤I = ≤-resp-≈ F assoc assoc (<⇒≤ (<-stable g x<M))
          m-at : ι ∘ m ≈ I · J
          m-at = (refl⟩∘⟨ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₂))) ○ ι-· (M ∘ g) (ℕ.suc j)
          -- (η T²) ι n ≥ (η T²) I J = T² I ≥ T² X = 1
          eqJ : (η · (T · T)) · (I · J) ≈ (T · T) · I
          eqJ = solve 4 (λ η S I J → (η :* S) :* (I :* J) := (S :* I) :* (J :* η)) refl η (T · T) I J
            ○ H.*-congˡ D (inv-at j) ○ H.*-identityʳ D _
          big : 1# ≤ (η · (T · T)) · ι ∘ n
          big = ≤-trans (≤-resp-≈ F TTX refl (·-monoˡ-≤ 0≤TT X≤I))
                  (≤-resp-≈ F eqJ refl (·-monoˡ-≤ (0≤-· (<⇒≤ (r-pos j)) 0≤TT)
                    (≤-resp-≈ F m-at refl (ι-mono m i))))

      geo-cauchy : IsArchimedean F →
                   Locally (λ {E} (k : E ⇒ Γ) → Σ[ μ ∈ E ×ᶜ N ⇒ N ] CauchyModulus (psum pow ∘ (k ⁂ id)) μ)
      geo-cauchy arch = mapᴸ (λ k (M , L) → _ , rate⇒cauchy L) (geo-rate arch)
