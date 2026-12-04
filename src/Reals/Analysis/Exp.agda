{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The exponential function, as the sum of its series.
--
-- term (x, n) = xⁿ/n! by primitive recursion (term (x, n+1) =
-- term (x, n) · x/(n+1)), and expS (x, n) = Σ_{i<n} xⁱ/i!.
--
-- In a Cauchy-complete Archimedean field expS converges at every x
-- (exp-local), but the proof chooses things locally:
--
--   * Archimedes gives K > 2 (1 + x²), so the ratio |x|/(n+1) is at
--     most ½ from n = K on (hK);
--   * Archimedes again gives L > 1 + |term (x, K)|² (hL);
--   * the tail a i = term (x, K + i) / (L + 1) then passes the ratio
--     test (Ratio.ratio-test), so its partial sums have a Cauchy modulus
--     and, by completeness, a limit l, locally;
--   * expS (x, K + i) = expS (x, K) + (L + 1) Σ_{j<i} a j (shifted), so
--     expS converges at x to expS (x, K) + (L + 1) l (limit-unshift).
--
-- Limits are unique, so these local limits descend to a global
-- morphism exp : C ⇒ C (Descent.limit-descend), with
-- Converges expS exp (exp-converges).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Exp
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; ≤⇒0≤-; 0≤-⇒≤; 0<1′; +-mono-≤; +-monoˡ-≤)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (sq-bound; bound-·; 0≤-·)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; Tail; mkTail; tail; limit-resp; limit-const; limit-+)
open import Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Reals.Analysis.Cauchy regular extensive pnno F using (cauchy-limit; rate⇒converges)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-suc; ι-mono; inv-at; r-pos)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; psum-zero; psum-suc; ≈-ind)
open import Reals.Analysis.Ratio regular extensive pnno F M using (half; two-half; half-pos; ratio-test)
open import Reals.Analysis.Descent regular extensive pnno F using (limit-descend)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; π₁∘⁂; π₂∘⁂; η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  ι : N ⇒ C
  ι = fromℕᴿ commutativeRing

  r : N ⇒ C
  r = proj₁ (Spec.positivesInvertible F)

  1/[1+_] : Γ ⇒ N → Γ ⇒ C
  1/[1+ n ] = r ∘ n

  ≤-·-nonneg : ∀ {x y z : Γ ⇒ C} → x ≤ y → 0# ≤ z → x · z ≤ y · z
  ≤-·-nonneg {Γ} {x} {y} {z} p q = 0≤-⇒≤ F (≤-resp-≈ F refl
    (solve 3 (λ x y z → (y :- x) :* z := y :* z :- x :* z) refl x y z) (0≤-· (≤⇒0≤- F p) q))
    where open RS Γ

  -- |y| ≤ y for 0 ≤ y
  within-self : ∀ {y : Γ ⇒ C} → 0# ≤ y → W y y 0#
  within-self {Γ} {y} p = mkWithin (≤-resp-≈ F (⟺ y-0) refl (≤-refl {x = y}))
    (0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Γ 0#) y+y (+-mono-≤ F p p)))
    where
    open RS Γ
    y-0 : y - 0# ≈ y
    y-0 = solve 1 (λ y → y :- con (+ 0) := y) refl y
    y+y : y + y ≈ y - (0# - y)
    y+y = solve 1 (λ y → y :+ y := y :- (con (+ 0) :- y)) refl y

  le-suc : ∀ (m : Γ ⇒ N) → ι ∘ m ≤ ι ∘ ℕ.suc m
  le-suc {Γ} m = ≤-resp-≈ F (H.+-identityʳ Γ _) (⟺ (ι-suc m)) (+-monoˡ-≤ F (ι ∘ m) (<⇒≤ (0<1′ F)))

  -- Y ≤ n + 1 gives Y / (n + 1) ≤ 1
  scale : ∀ {Y : Γ ⇒ C} (m : Γ ⇒ N) → Y ≤ ι ∘ ℕ.suc m → Y · 1/[1+ m ] ≤ 1#
  scale m p = ≤-resp-≈ F refl (inv-at m) (≤-·-nonneg p (<⇒≤ (r-pos m)))

  -- 2 Y ≤ n + 1 gives Y / (n + 1) ≤ ½
  small : ∀ {Y : Γ ⇒ C} (m : Γ ⇒ N) → (1# + 1#) · Y ≤ ι ∘ ℕ.suc m → Y · 1/[1+ m ] ≤ half
  small {Γ} {Y} m p = ≤-resp-≈ F eq (H.*-identityˡ Γ half) (≤-·-nonneg (scale m p) (<⇒≤ half-pos))
    where
    open RS Γ
    eq : (((1# + 1#) · Y) · 1/[1+ m ]) · half ≈ Y · 1/[1+ m ]
    eq = solve 3 (λ Y R h → (((con (+ 1) :+ con (+ 1)) :* Y) :* R) :* h := (Y :* R) :* ((con (+ 1) :+ con (+ 1)) :* h))
           refl Y 1/[1+ m ] half
       ○ H.*-congˡ Γ two-half ○ H.*-identityʳ Γ _

------------------------------------------------------------------------
-- The terms xⁿ/n! and the partial sums

term : C ×ᶜ N ⇒ C
term = ℕ.primrec 1# ((π₂ ∘ π₂ · π₁) · r ∘ (π₁ ∘ π₂))

term-zero : ∀ (x : Δ ⇒ C) → term ∘ ⟨ x , ℕ.zero ⟩ ≈ 1#
term-zero x = ℕ.primrec-zero x ○ ∘-1 x

term-suc : ∀ (x : Δ ⇒ C) (n : Δ ⇒ N) → term ∘ ⟨ x , ℕ.suc n ⟩ ≈ (term ∘ ⟨ x , n ⟩ · x) · 1/[1+ n ]
term-suc {Δ} x n = ℕ.primrec-suc x n ○ ∘-· _ _ _
  ○ H.*-cong Δ (∘-· _ _ _ ○ H.*-cong Δ (pullʳ project₂ ○ project₂) project₁) (pullʳ (pullʳ project₂ ○ project₁))

expS : C ×ᶜ N ⇒ C
expS = psum term

------------------------------------------------------------------------
-- Shifting the index of a convergent sequence

limit-unshift : ∀ {y : Γ ×ᶜ N ⇒ C} {l : Γ ⇒ C} (K : Γ ⇒ N) →
                Converges (y ∘ ⟨ π₁ , (K ∘ π₁) ℕ.+ π₂ ⟩) l → Converges y l
limit-unshift {y = y} {l} K cy g ε p =
  mapᴸ (λ k (Mx , t) → (K ∘ (g ∘ k)) ℕ.+ Mx , mkTail λ h j → within-resp refl (eqy k Mx h j) refl (tail t h j))
       (cy g ε p)
  where
  eqy : ∀ {E D} (k : E ⇒ _) (Mx : E ⇒ N) (h : D ⇒ E) (j : D ⇒ N) →
        (y ∘ ⟨ π₁ , (K ∘ π₁) ℕ.+ π₂ ⟩) ∘ ⟨ (g ∘ k) ∘ h , Mx ∘ h ℕ.+ j ⟩ ≈
        y ∘ ⟨ (g ∘ k) ∘ h , ((K ∘ (g ∘ k)) ℕ.+ Mx) ∘ h ℕ.+ j ⟩
  eqy k Mx h j = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
    ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.+-assoc _ _ _) ○ ℕ.+-cong (⟺ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong assoc refl)) refl))

------------------------------------------------------------------------
-- Convergence, locally

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  private
    module Tail-at {Γ} (x : Γ ⇒ C) (K L : Γ ⇒ N)
      (hK : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W half (x ∘ g · 1/[1+ K ∘ g ℕ.+ n ]) 0#)
      (hL : W 1# (term ∘ ⟨ x , K ⟩ · 1/[1+ L ]) 0#) where

      -- a i = term (x, K + i) / (L + 1)
      a : Γ ×ᶜ N ⇒ C
      a = term ∘ ⟨ x ∘ π₁ , (K ∘ π₁) ℕ.+ π₂ ⟩ · 1/[1+ L ] ∘ π₁

      at-shift : ∀ {Y} (f : C ×ᶜ N ⇒ Y) {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
                 (f ∘ ⟨ x ∘ π₁ , (K ∘ π₁) ℕ.+ π₂ ⟩) ∘ ⟨ g , n ⟩ ≈ f ∘ ⟨ x ∘ g , K ∘ g ℕ.+ n ⟩
      at-shift f g n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))

      a-at : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → a ∘ ⟨ g , n ⟩ ≈ term ∘ ⟨ x ∘ g , K ∘ g ℕ.+ n ⟩ · 1/[1+ L ∘ g ]
      a-at {Δ} g n = ∘-· _ _ _ ○ H.*-cong Δ (at-shift term g n) (pullʳ project₁ ○ assoc)

      a-start : ∀ {Δ} (g : Δ ⇒ Γ) → W 1# (a ∘ ⟨ g , ℕ.zero ⟩) 0#
      a-start {Δ} g = within-resp (∘-1 g) eq (∘-0 g) (within-stable g hL)
        where
        eq : (term ∘ ⟨ x , K ⟩ · 1/[1+ L ]) ∘ g ≈ a ∘ ⟨ g , ℕ.zero ⟩
        eq = ∘-· _ _ _ ○ H.*-cong Δ (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.+-zeroʳ _)))) assoc
           ○ ⟺ (a-at g ℕ.zero)

      a-step : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) {ε : Δ ⇒ C} →
             W ε (a ∘ ⟨ g , n ⟩) 0# → W (ε · half) (a ∘ ⟨ g , ℕ.suc n ⟩) 0#
      a-step {Δ} g n {ε} w = within-resp (H.*-comm Δ _ _) eq refl (bound-· w (hK g n))
        where
        open RS Δ
        eq : (x ∘ g · 1/[1+ K ∘ g ℕ.+ n ]) · a ∘ ⟨ g , n ⟩ ≈ a ∘ ⟨ g , ℕ.suc n ⟩
        eq = H.*-congˡ Δ (a-at g n)
           ○ solve 4 (λ X R T Q → (X :* R) :* (T :* Q) := ((T :* X) :* R) :* Q) refl
               (x ∘ g) 1/[1+ K ∘ g ℕ.+ n ] (term ∘ ⟨ x ∘ g , K ∘ g ℕ.+ n ⟩) 1/[1+ L ∘ g ]
           ○ H.*-congʳ Δ (⟺ (term-suc _ _) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.+-sucʳ _ _))))
           ○ ⟺ (a-at g (ℕ.suc n))

      -- expS (x, K + i) = expS (x, K) + (L + 1) Σ_{j<i} a j
      shifted : expS ∘ ⟨ x ∘ π₁ , (K ∘ π₁) ℕ.+ π₂ ⟩ ≈
                (expS ∘ ⟨ x , K ⟩) ∘ π₁ + (ι ∘ ℕ.suc L) ∘ π₁ · psum a
      shifted = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η) ○ ≈-ind u v base stp π₁ π₂ ○ (refl⟩∘⟨ η) ○ identityʳ
        where
        u v : Γ ×ᶜ N ⇒ C
        u = expS ∘ ⟨ x ∘ π₁ , (K ∘ π₁) ℕ.+ π₂ ⟩
        v = (expS ∘ ⟨ x , K ⟩) ∘ π₁ + (ι ∘ ℕ.suc L) ∘ π₁ · psum a
        PT : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ C
        PT g = expS ∘ ⟨ x ∘ g , K ∘ g ⟩
        Ig : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ C
        Ig g = (ι ∘ ℕ.suc L) ∘ g
        v-at : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → v ∘ ⟨ g , n ⟩ ≈ PT g + Ig g · psum a ∘ ⟨ g , n ⟩
        v-at {Δ} g n = ∘-+ _ _ _ ○ H.+-cong Δ (pullʳ project₁ ○ pullʳ ⟨⟩∘)
                                              (∘-· _ _ _ ○ H.*-congʳ Δ (pullʳ project₁))
        base : ∀ {Δ} (g : Δ ⇒ Γ) → u ∘ ⟨ g , ℕ.zero ⟩ ≈ v ∘ ⟨ g , ℕ.zero ⟩
        base {Δ} g = at-shift expS g ℕ.zero ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-zeroʳ _))
          ○ ⟺ (v-at g ℕ.zero ○ H.+-congˡ Δ (H.*-congˡ Δ (psum-zero a g) ○ H.zeroʳ Δ _) ○ H.+-identityʳ Δ _)
        stp : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u ∘ ⟨ g , n ⟩ ≈ v ∘ ⟨ g , n ⟩ →
              u ∘ ⟨ g , ℕ.suc n ⟩ ≈ v ∘ ⟨ g , ℕ.suc n ⟩
        stp {Δ} g n h = at-shift expS g (ℕ.suc n) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-sucʳ _ _))
          ○ psum-suc term (x ∘ g) _
          ○ H.+-congʳ Δ (⟺ (at-shift expS g n) ○ h ○ v-at g n)
          ○ solve 5 (λ P I A T Q → (P :+ I :* A) :+ T := (P :+ I :* (A :+ T :* Q)) :+ T :* (con (+ 1) :- I :* Q))
              refl (PT g) (Ig g) (psum a ∘ ⟨ g , n ⟩) (term ∘ ⟨ x ∘ g , K ∘ g ℕ.+ n ⟩) 1/[1+ L ∘ g ]
          ○ H.+-congˡ Δ (H.*-congˡ Δ (H.+-congˡ Δ (H.-‿cong Δ IQ) ○ H.-‿inverseʳ Δ 1#) ○ H.zeroʳ Δ _)
          ○ H.+-identityʳ Δ _
          ○ H.+-congˡ Δ (H.*-congˡ Δ (H.+-congˡ Δ (⟺ (a-at g n)) ○ ⟺ (psum-suc a g n)))
          ○ ⟺ (v-at g (ℕ.suc n))
          where
          open RS Δ
          IQ : Ig g · 1/[1+ L ∘ g ] ≈ 1#
          IQ = H.*-congʳ Δ (assoc ○ (refl⟩∘⟨ assoc)) ○ inv-at (L ∘ g)

      conv : Locally (λ k → Σ[ l ∈ _ ⇒ C ] Converges (expS ∘ ⟨ (x ∘ k) ∘ π₁ , π₂ ⟩) l)
      conv = mapᴸ (λ k (l , R) → (expS ∘ ⟨ x , K ⟩) ∘ k + ((ι ∘ ℕ.suc L) ∘ k) · l
                   , limit-unshift (K ∘ k)
                       (limit-resp (seq k) refl
                         (limit-+ (limit-const _) (limit-· (limit-const _) (rate⇒converges arch R)))))
                  (cauchy-limit cc (ratio-test a-start a-step))
        where
        π₁⁂ : ∀ {Y Z} (k : Z ⇒ Γ) (f : Γ ⇒ Y) → (f ∘ π₁) ∘ (k ⁂ id) ≈ (f ∘ k) ∘ π₁
        π₁⁂ k f = pullʳ π₁∘⁂ ○ sym-assoc
        seq : ∀ {Z} (k : Z ⇒ Γ) →
              ((expS ∘ ⟨ x , K ⟩) ∘ k) ∘ π₁ + (((ι ∘ ℕ.suc L) ∘ k) ∘ π₁) · (psum a ∘ (k ⁂ id)) ≈
              (expS ∘ ⟨ (x ∘ k) ∘ π₁ , π₂ ⟩) ∘ ⟨ π₁ , ((K ∘ k) ∘ π₁) ℕ.+ π₂ ⟩
        seq {Z} k = H.+-cong (Z ×ᶜ N) (⟺ (π₁⁂ k _)) (H.*-congʳ (Z ×ᶜ N) (⟺ (π₁⁂ k _)))
          ○ ⟺ (∘-+ _ _ _ ○ H.+-congˡ (Z ×ᶜ N) (∘-· _ _ _))
          ○ (⟺ shifted ⟩∘⟨refl)
          ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (π₁⁂ k x) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (π₁⁂ k K) (π₂∘⁂ ○ identityˡ)))
          ○ ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) project₂))


  private
    B : ∀ {Γ} → Γ ⇒ C → Γ ⇒ C
    B y = (1# + 1#) · (1# + y · y)

    B-∘ : ∀ {Γ Δ} (y : Γ ⇒ C) (h : Δ ⇒ Γ) → B y ∘ h ≈ B (y ∘ h)
    B-∘ {Δ = Δ} y h = ∘-· _ _ _ ○ H.*-cong Δ (∘-+ _ _ _ ○ H.+-cong Δ (∘-1 h) (∘-1 h))
                                             (∘-+ _ _ _ ○ H.+-cong Δ (∘-1 h) (∘-· _ _ _))

    -- From 2 (1 + x²) < K: |x| / (K + n + 1) ≤ ½.
    ratio-bound : ∀ {Γ} (x : Γ ⇒ C) (K : Γ ⇒ N) → B x < ι ∘ K →
                  ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W half (x ∘ g · 1/[1+ K ∘ g ℕ.+ n ]) 0#
    ratio-bound {Γ} x K p {Δ} g n =
      within-mono (small (K ∘ g ℕ.+ n) le)
        (within-resp (H.*-comm Δ _ _) (H.*-comm Δ _ _) refl
          (bound-· (sq-bound (x ∘ g)) (within-self (<⇒≤ (r-pos (K ∘ g ℕ.+ n))))))
      where
      le : B (x ∘ g) ≤ ι ∘ ℕ.suc (K ∘ g ℕ.+ n)
      le = ≤-trans (<⇒≤ (<-resp-≈ (B-∘ x g) assoc (<-stable g p)))
             (≤-trans (ι-mono (K ∘ g) n) (le-suc _))

    -- From 1 + t² < L: |t| / (L + 1) ≤ 1.
    unit-bound : ∀ {Γ} (t : Γ ⇒ C) (L : Γ ⇒ N) → 1# + t · t < ι ∘ L → W 1# (t · 1/[1+ L ]) 0#
    unit-bound {Γ} t L p =
      within-mono (scale L (≤-trans (<⇒≤ p) (le-suc L)))
        (within-resp (H.*-comm Γ _ _) (H.*-comm Γ _ _) refl
          (bound-· (sq-bound t) (within-self (<⇒≤ (r-pos L)))))

  open Spec.IsArchimedean arch using (archimedean)

  -- expS converges at every x, locally.
  exp-at : ∀ {Γ} (x : Γ ⇒ C) → Locally (λ k → Σ[ l ∈ _ ⇒ C ] Converges (expS ∘ ⟨ (x ∘ k) ∘ π₁ , π₂ ⟩) l)
  exp-at {Γ} x =
    archimedean (B x) >>=ᴸ λ k₁ (K , p₁) →
    archimedean (1# + t k₁ K · t k₁ K) >>=ᴸ λ k₂ (L , p₂) →
    mapᴸ (λ k₃ (l , cl) → l , limit-resp (refl⟩∘⟨ ⟨⟩-cong₂ (assoc ⟩∘⟨refl ○ (assoc ⟩∘⟨refl)) refl) refl cl)
      (Tail-at.conv ((x ∘ k₁) ∘ k₂) (K ∘ k₂) L
         (λ g n → within-resp refl (H.*-congʳ _ (⟺ assoc) ○ H.*-congˡ _ (refl⟩∘⟨ ℕ.+-cong (⟺ assoc) refl)) refl
                    (ratio-bound (x ∘ k₁) K (<-resp-≈ (B-∘ x k₁) refl p₁) (k₂ ∘ g) n))
         (unit-bound _ L (<-resp-≈ (∘-+ _ _ _ ○ H.+-cong _ (∘-1 k₂) (∘-· _ _ _ ○ H.*-cong _ tk tk)) refl p₂)))
    where
    t : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ N → Δ ⇒ C
    t k₁ K = term ∘ ⟨ x ∘ k₁ , K ⟩
    tk : ∀ {Δ E} {k₁ : Δ ⇒ Γ} {K : Δ ⇒ N} {k₂ : E ⇒ Δ} → t k₁ K ∘ k₂ ≈ term ∘ ⟨ (x ∘ k₁) ∘ k₂ , K ∘ k₂ ⟩
    tk = pullʳ ⟨⟩∘

  -- The local limits descend: exp : C ⇒ C.
  private
    exp-local : Locally (λ k → Σ[ l ∈ _ ⇒ C ] Converges (expS ∘ (k ⁂ id)) l)
    exp-local = mapᴸ (λ k (l , cl) → l , limit-resp (refl⟩∘⟨ ⟨⟩-cong₂ (identityˡ ⟩∘⟨refl) (⟺ identityˡ)) refl cl) (exp-at id)

  -- opaque: otherwise checking exp-converges unfolds the whole local
  -- construction (and exhausts 2 GB).
  opaque
    exp-sum : Σ[ l ∈ C ⇒ C ] Converges expS l
    exp-sum = limit-descend {x = expS} exp-local

  exp : C ⇒ C
  exp = proj₁ exp-sum

  exp-converges : Converges expS exp
  exp-converges = proj₂ exp-sum
