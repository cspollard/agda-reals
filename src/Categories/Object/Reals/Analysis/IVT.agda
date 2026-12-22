{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The approximate intermediate value theorem (Bishop–Bridges,
-- Constructive Analysis 2.4.8 in its approximate form).
--
-- For f continuous (Continuity), a ≤ b, f a < 0 < f b and 0 < ε there
-- is, locally, an x with a ≤ x ≤ b and |f x| ≤ ε (approx-ivt; at the
-- stage itself approx-ivt′, for f a > 0 > f b approx-ivt-rev, and for
-- f a ≤ 0 ≤ f b approx-ivt≤, gluing cases with Logic.glueᴸ). The
-- exact theorem fails constructively (it implies LLPO).
--
-- The proof walks along the grid x i = min b (a + i δ), where δ is
-- the modulus of continuity at ε: consecutive values f (x i) are
-- within ε of each other, and the grid reaches b after m steps
-- (Archimedean). By induction on N (walk),
--
--   (∃ i. −ε < f (x i) < ε)  ∨  f (x n) < 0,
--
-- the step using cotransitivity at −ε < 0. At n = m the right case
-- contradicts 0 < f b, so its piece of the cover is initial. No
-- countable choice and no bisection: the walk only ever moves forward.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.IVT
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)
import Categories.Internal.Formula as Formula
open Formula regular extensive
  using (∙; _▹_; Fm; Var; var; ∃ⁿ; _∧ᶠ_; _∈ᶠ_; ⟦_⟧ᶠ; sound)
open import Categories.Internal.Term
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-mono-≤-<; <⇒0<-; 0<-⇒<; ·-monoʳ-<; neg-≤; neg-<; ≤-split)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-suc; fromℕᴿ-zero)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (sq-bound; within-nonneg; 0≤-·)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (ι-nonneg; ι-suc)
open import Categories.Object.Reals.Analysis.Continuity regular extensive pnno F M using (Continuous; modulus; modulus-pos; continuous; pt; neg-cont)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open Cocartesian (Extensive.cocartesian extensive) using ([_,_]; inject₁; inject₂; ∘[])
open BinaryCover using (e₁; e₂)
open OF.OrderedField F
open Lattice.Lattice regular extensive F M using (max; min; min-≤ˡ; min-≤ʳ; ≤-min; min-cong; min-left; min-right)

private
  variable
    Γ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

------------------------------------------------------------------------
-- The walk: an induction on N along a sequence with bounded steps up

module _ {A : Obj} (y : A ×ᶜ N ⇒ C) (lo hi : A ⇒ C) where

  -- some term of the sequence lies strictly between lo and hi
  Found : ∀ {Δ} → Δ ⇒ A → Set (o ⊔ ℓ ⊔ e)
  Found {Δ} a = Locally (λ {E} (k : E ⇒ Δ) →
    Σ[ i ∈ E ⇒ N ] (lo ∘ (a ∘ k) < y ∘ ⟨ a ∘ k , i ⟩ × y ∘ ⟨ a ∘ k , i ⟩ < hi ∘ (a ∘ k)))

  private
    α : Var 0
    α = var 0

    Foundᶠ : Fm (∙ ▹ A ▹ N)
    Foundᶠ = ∃ᶠ[ i ∶ N ] (‵⟨ lo ⊚ α , y ⊚ ‵⟨ α , i ⟩ ⟩ ∈ᶠ <ₛ ∧ᶠ ‵⟨ y ⊚ ‵⟨ α , i ⟩ , hi ⊚ α ⟩ ∈ᶠ <ₛ)

    Found⁺ Neg⁺ Walk : Sub (A ×ᶜ N)
    Found⁺ = ⟦ Foundᶠ ⟧ᶠ
    Neg⁺   = ⟨ y , 0# ⟩ ^* <ₛ
    Walk   = Found⁺ ∨ₛ Neg⁺

    found-intro : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Found a → ⟨ a , n ⟩ ⊩ Found⁺
    found-intro a n = from (sound Foundᶠ ((tt , a) , n))

    found-elim : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → ⟨ a , n ⟩ ⊩ Found⁺ → Found a
    found-elim a n = to (sound Foundᶠ ((tt , a) , n))

    -- Found does not look at n
    found-at : ∀ {Δ} {a : Δ ⇒ A} {n n′ : Δ ⇒ N} {p : Δ ⇒ A ×ᶜ N} → p ≈ ⟨ a , n ⟩ →
               ⟨ a , n′ ⟩ ⊩ Found⁺ → p ⊩ Found⁺
    found-at {a = a} {n} {n′} eq q =
      ⊩-resp-≈ {φ = Found⁺} (⟺ eq) (found-intro a n (found-elim a n′ q))

    ⊩-Neg : ∀ {Δ} (p : Δ ⇒ A ×ᶜ N) → p ⊩ Neg⁺ ⇔ y ∘ p < 0#
    ⊩-Neg p = mk⇔ (λ q → ⊩-resp-≈ {φ = <ₛ} eq (to (⊩-^* ⟨ y , 0# ⟩ {<ₛ}) q))
                  (λ q → from (⊩-^* ⟨ y , 0# ⟩ {<ₛ}) (⊩-resp-≈ {φ = <ₛ} (⟺ eq) q))
      where
      eq : ⟨ y , 0# ⟩ ∘ p ≈ ⟨ y ∘ p , 0# ⟩
      eq = ⟨⟩∘ ○ ⟨⟩-cong₂ refl (∘-0 p)

    suc∘ : ∀ {Δ E} (m : Δ ⇒ N) (h : E ⇒ Δ) → ℕ.suc m ∘ h ≈ ℕ.suc (m ∘ h)
    suc∘ m h = assoc

  walk : (∀ {Δ} (a : Δ ⇒ A) → lo ∘ a < 0#) →
         (∀ {Δ} (a : Δ ⇒ A) → y ∘ ⟨ a , ℕ.zero ⟩ < 0#) →
         (∀ {Δ} (a : Δ ⇒ A) (i : Δ ⇒ N) → y ∘ ⟨ a , i ⟩ < 0# → y ∘ ⟨ a , ℕ.suc i ⟩ < hi ∘ a) →
         ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → 0# < y ∘ ⟨ a , n ⟩ → Found a
  walk lo<0 y₀ step a n pos = go (to (⊩-∨ {φ = Found⁺} {Neg⁺}) (N-ind-⊩ Walk base step′ a n))
    where
    base : ∀ {Δ} (b : Δ ⇒ A) → ⟨ b , ℕ.zero ⟩ ⊩ Walk
    base b = ⊩-∨₂ {φ = Found⁺} {Neg⁺} (from (⊩-Neg _) (y₀ b))

    step′ : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → ⟨ b , m ⟩ ⊩ Walk → ⟨ b , ℕ.suc m ⟩ ⊩ Walk
    step′ {Δ} b m q = split (to (⊩-∨ {φ = Found⁺} {Neg⁺}) q)
      where
      split : Σ[ c ∈ BinaryCover Δ ] (⟨ b , m ⟩ ∘ e₁ c ⊩ Found⁺ × ⟨ b , m ⟩ ∘ e₂ c ⊩ Neg⁺) →
              ⟨ b , ℕ.suc m ⟩ ⊩ Walk
      split (c , l , r) =
        ⊩-glue {φ = Walk} c
          (⊩-∨₁ {φ = Found⁺} {Neg⁺} (found-at ⟨⟩∘ (⊩-resp-≈ {φ = Found⁺} ⟨⟩∘ l)))
          (right (<-resp-≈ (refl⟩∘⟨ ⟨⟩∘) refl (to (⊩-Neg _) r)))
        where
        b₂ = b ∘ e₂ c
        m₂ = m ∘ e₂ c
        z = y ∘ ⟨ b₂ , ℕ.suc m₂ ⟩
        pt₂ : ⟨ b , ℕ.suc m ⟩ ∘ e₂ c ≈ ⟨ b₂ , ℕ.suc m₂ ⟩
        pt₂ = ⟨⟩∘ ○ ⟨⟩-cong₂ refl (suc∘ m (e₂ c))
        right : y ∘ ⟨ b₂ , m₂ ⟩ < 0# → ⟨ b , ℕ.suc m ⟩ ∘ e₂ c ⊩ Walk
        right neg = cases (<-cotrans (lo<0 b₂) z)
          where
          z<hi : z < hi ∘ b₂
          z<hi = step b₂ m₂ neg
          cases : Σ[ d ∈ BinaryCover _ ] ((lo ∘ b₂) ∘ e₁ d < z ∘ e₁ d × z ∘ e₂ d < 0# ∘ e₂ d) →
                  ⟨ b , ℕ.suc m ⟩ ∘ e₂ c ⊩ Walk
          cases (d , l₁ , r₁) =
            ⊩-glue {φ = Walk} d
              (⊩-∨₁ {φ = Found⁺} {Neg⁺} (found-at {n = ℕ.suc m₂ ∘ e₁ d} ((pt₂ ⟩∘⟨refl) ○ ⟨⟩∘)
                (found-intro (b₂ ∘ e₁ d) (ℕ.suc m₂ ∘ e₁ d)
                  (pureᴸ (ℕ.suc m₂ ∘ e₁ d
                         , <-resp-≈ (assoc ○ ⟺ (refl⟩∘⟨ identityʳ)) (zd ○ ⟺ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)) l₁
                         , <-resp-≈ (zd ○ ⟺ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)) (assoc ○ ⟺ (refl⟩∘⟨ identityʳ))
                                    (<-stable (e₁ d) z<hi))))))
              (⊩-∨₂ {φ = Found⁺} {Neg⁺} (from (⊩-Neg _)
                (<-resp-≈ (assoc ○ (refl⟩∘⟨ (⟺ pt₂ ⟩∘⟨refl))) (∘-0 _) r₁)))
            where
            zd : z ∘ e₁ d ≈ y ∘ ⟨ b₂ ∘ e₁ d , ℕ.suc m₂ ∘ e₁ d ⟩
            zd = pullʳ ⟨⟩∘

    go : Σ[ c ∈ BinaryCover _ ] (⟨ a , n ⟩ ∘ e₁ c ⊩ Found⁺ × ⟨ a , n ⟩ ∘ e₂ c ⊩ Neg⁺) → Found a
    go (c , l , r) = found-elim a n (⊩-glue {φ = Found⁺} c l (⊩-initial {φ = Found⁺} init))
      where
      init : IsInitial (BinaryCover.Γ₂ c)
      init = <-irrefl (<-trans (<-resp-≈ (∘-0 _) refl (<-stable (e₂ c) pos))
                               (<-resp-≈ sym-assoc refl (to (⊩-Neg _) r)))

------------------------------------------------------------------------
-- Small facts

private
  -- strictly between −ε and ε
  within-between : ∀ {ε z : Γ ⇒ C} → - ε < z → z < ε → W ε z 0#
  within-between {Γ} {ε} {z} l u = mkWithin
    (≤-resp-≈ F (solve 1 (λ z → z := z :- con (+ 0)) refl z) refl (<⇒≤ u))
    (≤-resp-≈ F (solve 1 (λ z → :- z := con (+ 0) :- z) refl z) (solve 1 (λ ε → :- (:- ε) := ε) refl ε)
      (<⇒≤ (neg-< F l)))
    where open RS Γ

  -- between −ε and ε, non-strictly
  within-le : ∀ {ε z : Γ ⇒ C} → - ε ≤ z → z ≤ ε → W ε z 0#
  within-le {Γ} {ε} {z} l u = mkWithin
    (≤-resp-≈ F (solve 1 (λ z → z := z :- con (+ 0)) refl z) refl u)
    (≤-resp-≈ F (solve 1 (λ z → :- z := con (+ 0) :- z) refl z) (solve 1 (λ ε → :- (:- ε) := ε) refl ε)
      (neg-≤ F l))
    where open RS Γ

  neg-0# : - 0# {Γ} ≈ 0#
  neg-0# {Γ} = solve 0 (:- con (+ 0) := con (+ 0)) refl
    where open RS Γ

  -- a point of [a, b] is bounded by bounds of a and b
  between-bound : ∀ {Ka Kb a b x : Γ ⇒ C} → W Ka a 0# → W Kb b 0# → a ≤ x → x ≤ b → W (Ka + Kb) x 0#
  between-bound {Γ} {Ka} {Kb} {a} {b} {x} wa@(mkWithin ua la) wb@(mkWithin ub lb) a≤x x≤b = mkWithin
    (≤-trans (+-mono-≤ F x≤b ≤-refl) (≤-trans ub (≤-resp-≈ F (H.+-identityˡ Γ Kb) refl
       (+-mono-≤ F (within-nonneg wa) ≤-refl))))
    (≤-trans (+-mono-≤ F ≤-refl (neg-≤ F a≤x)) (≤-trans la (≤-resp-≈ F (H.+-identityʳ Γ Ka) refl
       (+-mono-≤ F ≤-refl (within-nonneg wb)))))

------------------------------------------------------------------------
-- The approximate intermediate value theorem

module _ {Γ} {f : Γ ×ᶜ C ⇒ C} where

  -- At a fixed stage, given a step δ that is fine enough for ε on
  -- [a, b] and a number of steps m that reaches b.
  ivt-core : ∀ {Δ} (g : Δ ⇒ Γ) {a b ε δ : Δ ⇒ C} (m : Δ ⇒ N) →
    a ≤ b → f ∘ ⟨ g , a ⟩ < 0# → 0# < f ∘ ⟨ g , b ⟩ → 0# < ε → 0# ≤ δ → b ≤ a + ι ∘ m · δ →
    (∀ {E} (j : E ⇒ Δ) {x x′ : E ⇒ C} → a ∘ j ≤ x → x ≤ b ∘ j → a ∘ j ≤ x′ → x′ ≤ b ∘ j →
       W (δ ∘ j) x x′ → W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) (f ∘ ⟨ g ∘ j , x′ ⟩)) →
    Locally (λ {E} (j : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) 0#))
  ivt-core {Δ} g {a} {b} {ε} {δ} m a≤b fa<0 0<fb 0<ε 0≤δ reach cont =
    mapᴸ fin (walk y (- ε) ε lo<0 y₀ step id m pos)
    where
    u : ∀ {E} → E ⇒ Δ → E ⇒ N → E ⇒ C
    u j i = a ∘ j + ι ∘ i · δ ∘ j

    P : ∀ {E} → E ⇒ Δ → E ⇒ N → E ⇒ C
    P j i = min (b ∘ j) (u j i)

    y : Δ ×ᶜ N ⇒ C
    y = f ∘ ⟨ g ∘ π₁ , P π₁ π₂ ⟩

    y-at : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → y ∘ ⟨ j , i ⟩ ≈ f ∘ ⟨ g ∘ j , P j i ⟩
    y-at {E} j i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) u-at)))
      where
      u-at : u π₁ π₂ ∘ ⟨ j , i ⟩ ≈ u j i
      u-at = ∘-+ _ _ _ ○ H.+-cong E (pullʳ project₁) (∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (pullʳ project₁))

    0≤δ∘ : ∀ {E} (j : E ⇒ Δ) → 0# ≤ δ ∘ j
    0≤δ∘ j = ≤-resp-≈ F (∘-0 j) refl (≤-stable j 0≤δ)

    lower : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → a ∘ j ≤ P j i
    lower {E} j i = from ≤-min (≤-stable j a≤b , ≤-resp-≈ F (H.+-identityʳ E _) refl
                      (+-mono-≤ F ≤-refl (0≤-· (ι-nonneg i) (0≤δ∘ j))))

    upper : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → P j i ≤ b ∘ j
    upper j i = min-≤ˡ _ _

    u-suc : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → u j (ℕ.suc i) ≈ u j i + δ ∘ j
    u-suc {E} j i = H.+-congˡ E (H.*-congʳ E (ι-suc i))
                  ○ solve 3 (λ a t d → a :+ (t :+ con (+ 1)) :* d := (a :+ t :* d) :+ d) refl (a ∘ j) (ι ∘ i) (δ ∘ j)
      where open RS E

    lo<0 : ∀ {E} (j : E ⇒ Δ) → (- ε) ∘ j < 0#
    lo<0 {E} j = <-resp-≈ (⟺ (∘-- ε j)) (solve 0 (:- con (+ 0) := con (+ 0)) refl)
                   (neg-< F (<-resp-≈ (∘-0 j) refl (<-stable j 0<ε)))
      where open RS E

    y₀ : ∀ {E} (j : E ⇒ Δ) → y ∘ ⟨ j , ℕ.zero ⟩ < 0#
    y₀ {E} j = <-resp-≈ (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ P₀)) ○ ⟺ (y-at j ℕ.zero)) (∘-0 j) (<-stable j fa<0)
      where
      P₀ : P j ℕ.zero ≈ a ∘ j
      P₀ = min-cong refl (H.+-congˡ E (H.*-congʳ E (fromℕᴿ-zero {commutativeRing}) ○ H.zeroˡ E _)
                         ○ H.+-identityʳ E _)
         ○ min-right (≤-stable j a≤b)

    step : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → y ∘ ⟨ j , i ⟩ < 0# → y ∘ ⟨ j , ℕ.suc i ⟩ < ε ∘ j
    step {E} j i neg = <-resp-≈ (solve 2 (λ Y Y′ → (Y′ :- Y) :+ Y := Y′) refl Y Y′ ○ ⟺ (y-at j (ℕ.suc i)))
                                (H.+-identityʳ E _)
                                (+-mono-≤-< F l (<-resp-≈ (y-at j i) refl neg))
      where
      open RS E
      Y Y′ : E ⇒ C
      Y  = f ∘ ⟨ g ∘ j , P j i ⟩
      Y′ = f ∘ ⟨ g ∘ j , P j (ℕ.suc i) ⟩
      w : W (ε ∘ j) Y Y′
      w = cont j (lower j i) (upper j i) (lower j (ℕ.suc i)) (upper j (ℕ.suc i))
               (min-within M (0≤δ∘ j) (within-resp refl refl (⟺ (u-suc j i)) (within-step (0≤δ∘ j))))
      l : Y′ - Y ≤ ε ∘ j
      l = Within.lower w

    pos : 0# < y ∘ ⟨ id , m ⟩
    pos = <-resp-≈ refl (⟺ (y-at id m ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ Pm))) 0<fb
      where
      Pm : P id m ≈ b
      Pm = min-left (≤-resp-≈ F (⟺ identityʳ) (H.+-cong Δ (⟺ identityʳ) (H.*-congˡ Δ (⟺ identityʳ))) reach)
         ○ identityʳ

    fin : ∀ {E} (j : E ⇒ Δ) →
          Σ[ i ∈ E ⇒ N ] ((- ε) ∘ (id ∘ j) < y ∘ ⟨ id ∘ j , i ⟩ × y ∘ ⟨ id ∘ j , i ⟩ < ε ∘ (id ∘ j)) →
          Σ[ x ∈ E ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) 0#)
    fin j (i , l , h) = P j i , lower j i , upper j i
      , within-between (<-resp-≈ ((refl⟩∘⟨ identityˡ) ○ ∘-- ε j) yj l) (<-resp-≈ yj (refl⟩∘⟨ identityˡ) h)
      where
      yj : y ∘ ⟨ id ∘ j , i ⟩ ≈ f ∘ ⟨ g ∘ j , P j i ⟩
      yj = (refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl) ○ y-at j i

  -- Continuous f, a ≤ b, f a < 0 < f b, 0 < ε: locally some x ∈ [a, b] has |f x| ≤ ε.
  approx-ivt : IsArchimedean F → Continuous f → ∀ {Δ} (g : Δ ⇒ Γ) {a b ε : Δ ⇒ C} →
    a ≤ b → f ∘ ⟨ g , a ⟩ < 0# → 0# < f ∘ ⟨ g , b ⟩ → 0# < ε →
    Locally (λ {E} (j : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) 0#))
  approx-ivt arch cf {Δ} g {a} {b} {ε} a≤b fa<0 0<fb 0<ε =
    IsArchimedean.archimedean arch t >>=ᴸ λ k (m , t<m) →
      mapᴸ (λ j (x , l , h , w) → x , ≤-resp-≈ F assoc refl l , ≤-resp-≈ F refl assoc h
                                    , within-resp assoc (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl) refl w)
        (ivt-core (g ∘ k) m (≤-stable k a≤b) (at< k fa<0) (<at k 0<fb)
           (<-resp-≈ (∘-0 k) refl (<-stable k 0<ε)) (<⇒≤ (0<ω∘ k)) (reach k m t<m) (cont k))
    where
    Ka Kb K : Δ ⇒ C
    Ka = 1# + a · a
    Kb = 1# + b · b
    K  = Ka + Kb

    ω : Δ ⇒ C
    ω = modulus cf ∘ pt g K ε

    0<ω : 0# < ω
    0<ω = modulus-pos cf g K 0<ε

    0<ω∘ : ∀ {D} (k : D ⇒ Δ) → 0# < ω ∘ k
    0<ω∘ k = <-resp-≈ (∘-0 k) refl (<-stable k 0<ω)

    inv = inverse (#-inr 0<ω)

    ρ : Δ ⇒ C
    ρ = proj₁ inv

    t : Δ ⇒ C
    t = (b - a) · ρ

    at< : ∀ {D} (k : D ⇒ Δ) {x : Δ ⇒ C} → f ∘ ⟨ g , x ⟩ < 0# → f ∘ ⟨ g ∘ k , x ∘ k ⟩ < 0#
    at< k p = <-resp-≈ (pullʳ ⟨⟩∘) (∘-0 k) (<-stable k p)

    <at : ∀ {D} (k : D ⇒ Δ) {x : Δ ⇒ C} → 0# < f ∘ ⟨ g , x ⟩ → 0# < f ∘ ⟨ g ∘ k , x ∘ k ⟩
    <at k p = <-resp-≈ (∘-0 k) (pullʳ ⟨⟩∘) (<-stable k p)

    -- (b − a) ρ < m gives b < a + m ω
    reach : ∀ {D} (k : D ⇒ Δ) (m : D ⇒ N) → t ∘ k < Spec.⌜_⌝ℕ F m → b ∘ k ≤ a ∘ k + ι ∘ m · ω ∘ k
    reach {D} k m lt = <⇒≤ (0<-⇒< F (<-resp-≈ refl eq₂ (<⇒0<- F (<-resp-≈ eq₁ refl (·-monoʳ-< F (0<ω∘ k) lt)))))
      where
      open RS D
      B A R Dk T : D ⇒ C
      B = b ∘ k
      A = a ∘ k
      R = ρ ∘ k
      Dk = ω ∘ k
      T = ι ∘ m · Dk
      dr : Dk · R ≈ 1#
      dr = ⟺ (∘-· ω ρ k) ○ (proj₂ inv ⟩∘⟨refl) ○ ∘-1 k
      eq₁ : t ∘ k · Dk ≈ B - A
      eq₁ = H.*-congʳ D (∘-· _ ρ k ○ H.*-congʳ D (∘-+ b (- a) k ○ H.+-congˡ D (∘-- a k)))
          ○ solve 4 (λ B A R Dk → (B :- A) :* R :* Dk := (B :- A) :* (Dk :* R)) refl B A R Dk
          ○ H.*-congˡ D dr ○ H.*-identityʳ D _
      eq₂ : T - (B - A) ≈ (A + T) - B
      eq₂ = solve 3 (λ T B A → T :- (B :- A) := (A :+ T) :- B) refl T B A

    cont : ∀ {D} (k : D ⇒ Δ) {E} (j : E ⇒ D) {x x′ : E ⇒ C} →
           (a ∘ k) ∘ j ≤ x → x ≤ (b ∘ k) ∘ j → (a ∘ k) ∘ j ≤ x′ → x′ ≤ (b ∘ k) ∘ j →
           W ((ω ∘ k) ∘ j) x x′ → W ((ε ∘ k) ∘ j) (f ∘ ⟨ (g ∘ k) ∘ j , x ⟩) (f ∘ ⟨ (g ∘ k) ∘ j , x′ ⟩)
    cont {D} k {E} j {x} {x′} l h l′ h′ w =
      within-resp (⟺ assoc) (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ assoc) refl) (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ assoc) refl)
        (continuous cf (g ∘ hk) (<-resp-≈ (∘-0 hk) refl (<-stable hk 0<ε)) (bnd l h) (bnd l′ h′)
          (within-resp (assoc ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ refl ⟨⟩∘)) refl refl w))
      where
      hk : E ⇒ Δ
      hk = k ∘ j
      wa : W (Ka ∘ hk) (a ∘ hk) 0#
      wa = within-resp refl refl (∘-0 hk) (within-stable hk (sq-bound a))
      wb : W (Kb ∘ hk) (b ∘ hk) 0#
      wb = within-resp refl refl (∘-0 hk) (within-stable hk (sq-bound b))
      bnd : ∀ {z : E ⇒ C} → (a ∘ k) ∘ j ≤ z → z ≤ (b ∘ k) ∘ j → W (K ∘ hk) z 0#
      bnd p q = within-resp (⟺ (∘-+ Ka Kb hk)) refl refl
                  (between-bound wa wb (≤-resp-≈ F assoc refl p) (≤-resp-≈ F refl assoc q))

  -- The same at the stage Γ itself (g = id).
  approx-ivt′ : IsArchimedean F → Continuous f → ∀ {a b ε : Γ ⇒ C} →
    a ≤ b → f ∘ ⟨ id , a ⟩ < 0# → 0# < f ∘ ⟨ id , b ⟩ → 0# < ε →
    Locally (λ {E} (j : E ⇒ Γ) → Σ[ x ∈ E ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ j , x ⟩) 0#))
  approx-ivt′ arch cf a≤b fa<0 0<fb 0<ε =
    mapᴸ (λ j (x , l , h , w) → x , l , h , within-resp refl (refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl) refl w)
      (approx-ivt arch cf id a≤b fa<0 0<fb 0<ε)

module _ {Γ} {f : Γ ×ᶜ C ⇒ C} where
  -- The other orientation, f a > 0 > f b, by applying approx-ivt to − f.
  approx-ivt-rev : IsArchimedean F → Continuous f → ∀ {Δ} (g : Δ ⇒ Γ) {a b ε : Δ ⇒ C} →
    a ≤ b → 0# < f ∘ ⟨ g , a ⟩ → f ∘ ⟨ g , b ⟩ < 0# → 0# < ε →
    Locally (λ {E} (j : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) 0#))
  approx-ivt-rev arch cf {Δ} g a≤b 0<fa fb<0 0<ε =
    mapᴸ (λ {E} j (x , l , h , w) → x , l , h ,
            within-resp refl (H.-‿cong E (∘-- f _) ○ neg-neg E (f ∘ _)) (neg-0 E) (within-neg w))
      (approx-ivt {f = - f} arch (neg-cont cf) g a≤b
         (<-resp-≈ (⟺ (∘-- f _)) (neg-0 Δ) (neg-< F 0<fa))
         (<-resp-≈ (neg-0 Δ) (⟺ (∘-- f _)) (neg-< F fb<0)) 0<ε)
    where
    neg-neg : ∀ E (u : E ⇒ C) → - (- u) ≈ u
    neg-neg E u = solve 1 (λ u → :- (:- u) := u) refl u
      where open RS E
    neg-0 : ∀ E → - 0# ≈ 0#
    neg-0 E = solve 0 (:- con (+ 0) := con (+ 0)) refl
      where open RS E

------------------------------------------------------------------------
-- Non-strict endpoint signs

module _ {Γ} {f : Γ ×ᶜ C ⇒ C} where
  -- f a ≤ 0 ≤ f b. Cotransitivity at −ε < 0 splits the stage: where
  -- −ε < f a, a itself is a solution; where f a < 0, cotransitivity at
  -- 0 < ε splits again: where f b < ε, b is a solution, and where
  -- 0 < f b, approx-ivt applies. The pieces glue (glueᴸ), since
  -- solutions glue over coproducts of stages (≤-split, within-split).
  approx-ivt≤ : IsArchimedean F → Continuous f → ∀ {Δ} (g : Δ ⇒ Γ) {a b ε : Δ ⇒ C} →
    a ≤ b → f ∘ ⟨ g , a ⟩ ≤ 0# → 0# ≤ f ∘ ⟨ g , b ⟩ → 0# < ε →
    Locally (λ {E} (j : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) 0#))
  approx-ivt≤ arch cf {Δ} g {a} {b} {ε} a≤b fa≤0 0≤fb 0<ε =
    let (c , l , r) = <-cotrans -ε<0 (f ∘ ⟨ g , a ⟩)
    in glueᴸ glues c (pureᴸ (sol-resp (⟺ identityʳ) (at-a (e₁ c) (<⇒≤ (<-resp-≈ (∘-- ε _) (fpt _) l)))))
                     (second c r)
    where
    Sol : ∀ {E} → E ⇒ Δ → Set (o ⊔ ℓ ⊔ e)
    Sol j = Σ[ x ∈ _ ⇒ C ] (a ∘ j ≤ x × x ≤ b ∘ j × W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) 0#)

    fpt : ∀ {D} (m : D ⇒ Δ) {x : Δ ⇒ C} → (f ∘ ⟨ g , x ⟩) ∘ m ≈ f ∘ ⟨ g ∘ m , x ∘ m ⟩
    fpt m = pullʳ ⟨⟩∘

    sol-resp : ∀ {E} {j j′ : E ⇒ Δ} → j ≈ j′ → Sol j → Sol j′
    sol-resp p (x , l , h , w) = x , ≤-resp-≈ F (refl⟩∘⟨ p) refl l , ≤-resp-≈ F refl (refl⟩∘⟨ p) h
                               , within-resp (refl⟩∘⟨ p) (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ p) refl) refl w

    glues : Glues Sol
    glues (x₁ , l₁ , h₁ , w₁) (x₂ , l₂ , h₂ , w₂) =
        [ x₁ , x₂ ]
      , ≤-split F (≤-resp-≈ F (⟺ (pullʳ inject₁)) (⟺ inject₁) l₁) (≤-resp-≈ F (⟺ (pullʳ inject₂)) (⟺ inject₂) l₂)
      , ≤-split F (≤-resp-≈ F (⟺ inject₁) (⟺ (pullʳ inject₁)) h₁) (≤-resp-≈ F (⟺ inject₂) (⟺ (pullʳ inject₂)) h₂)
      , within-split (within-resp (⟺ (pullʳ inject₁)) (⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ inject₁) inject₁))) (⟺ (∘-0 _)) w₁)
                     (within-resp (⟺ (pullʳ inject₂)) (⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ inject₂) inject₂))) (⟺ (∘-0 _)) w₂)

    glues-at : ∀ {D} (m : D ⇒ Δ) → Glues (λ k → Sol (m ∘ k))
    glues-at m s₁ s₂ = sol-resp (⟺ ∘[]) (glues s₁ s₂)

    0<ε∘ : ∀ {D} (m : D ⇒ Δ) → 0# < ε ∘ m
    0<ε∘ m = <-resp-≈ (∘-0 m) refl (<-stable m 0<ε)

    -ε<0 : - ε < 0#
    -ε<0 = <-resp-≈ refl neg-0# (neg-< F 0<ε)

    -- the endpoints, where f is within ε of 0
    at-a : ∀ {D} (m : D ⇒ Δ) → - (ε ∘ m) ≤ f ∘ ⟨ g ∘ m , a ∘ m ⟩ → Sol m
    at-a m lo = a ∘ m , ≤-refl , ≤-stable m a≤b
              , within-le lo (≤-trans (≤-resp-≈ F (fpt m) (∘-0 m) (≤-stable m fa≤0)) (<⇒≤ (0<ε∘ m)))

    at-b : ∀ {D} (m : D ⇒ Δ) → f ∘ ⟨ g ∘ m , b ∘ m ⟩ ≤ ε ∘ m → Sol m
    at-b m hi = b ∘ m , ≤-stable m a≤b , ≤-refl
              , within-le (≤-trans (≤-resp-≈ F refl neg-0# (neg-≤ F (<⇒≤ (0<ε∘ m))))
                                   (≤-resp-≈ F (∘-0 m) (fpt m) (≤-stable m 0≤fb))) hi

    -- where f a < 0
    second : (c : BinaryCover Δ) → (f ∘ ⟨ g , a ⟩) ∘ e₂ c < 0# ∘ e₂ c → Locally (λ k → Sol (e₂ c ∘ k))
    second c fa<0 =
      let (d , l , r) = <-cotrans (0<ε∘ (e₂ c)) ((f ∘ ⟨ g , b ⟩) ∘ e₂ c)
          m = e₂ c ∘ e₁ d
          m′ = e₂ c ∘ e₂ d
      in glueᴸ (glues-at (e₂ c)) d
           (mapᴸ (λ j (x , lo , hi , w) → sol-resp assoc
                    (x , ≤-resp-≈ F assoc refl lo , ≤-resp-≈ F refl assoc hi
                       , within-resp assoc (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl) refl w))
              (approx-ivt arch cf (g ∘ m) (≤-stable m a≤b)
                 (<-resp-≈ (assoc ○ fpt m) (assoc ○ ∘-0 m) (<-stable (e₁ d) fa<0))
                 (<-resp-≈ (∘-0 _) (assoc ○ fpt m) l)
                 (0<ε∘ m)))
           (pureᴸ (sol-resp (refl⟩∘⟨ ⟺ identityʳ) (at-b m′ (<⇒≤ (<-resp-≈ (assoc ○ fpt m′) assoc r)))))
