{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- exp (x + y) = exp x · exp y.
--
-- Binomial.Conv.gap writes E (x, n) E (y, n) − E (x + y, n) as
-- Σ_{i<n} t (x, i) (E (y, n) − E (y, n ∸ i)). For |x|, |y| ≤ K each term
-- is bounded by the same term for K, K (gap-dom, from tail-bound), so the
-- gap for x, y is bounded by the gap for K, K, which is at most
-- E (2K, 2n) − E (2K, n) (square): E (K, n)² sums t (K, i) t (K, j) over
-- i, j < n, and these all appear in E (2K, 2n). That tends to 0
-- (Limits.limit-double); the gap tends to exp x exp y − exp (x + y).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.ExpAdd
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; neg-≤)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (bound-·; 0≤-·)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-stable; limit-double; limit-neg; limit-−; limit-≤)
open import Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; psum-zero)
open import Reals.Analysis.Sums regular extensive pnno F M
  using (psum-cong; psum-split; psum-mono; psum-dominate; psum-extend; psum-bounded)
open import Reals.Analysis.Exp regular extensive pnno F M using (term; expS; exp; exp-converges)
open import Reals.Analysis.ExpContinuity regular extensive pnno F M using (term-bound; term-nonneg; expS-mono)
open import Reals.Analysis.Binomial regular extensive pnno F M
  using (tm; es; tm-cong; es-cong; tm∘; es∘; module Gen; module Conv)
open Lattice.Lattice regular extensive F M using (∣_∣; ∣∣-nonneg; ≤-∣∣; -≤-∣∣)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Gen

private
  variable
    Γ Δ E : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  diff∘ : ∀ (a b : Δ ⇒ C) (h : E ⇒ Δ) → (a - b) ∘ h ≈ a ∘ h - b ∘ h
  diff∘ {E = E} a b h = ∘-+ a (- b) h ○ H.+-congˡ E (∘-- b h)

------------------------------------------------------------------------
-- Estimates

private
  -- n = (n ∸ i) + (n ∸ (n ∸ i))
  ∸-split : ∀ (n i : Δ ⇒ N) → n ≈ (n ℕ.∸ i) ℕ.+ (n ℕ.∸ (n ℕ.∸ i))
  ∸-split n i = ⟺ (ℕ.max-sym (n ℕ.∸ i) n ○ ℕ.+-cong refl (ℕ.∸-+-comm n i n ○ ℕ.∸-+ˡ-zero n i) ○ ℕ.+-zeroʳ n)

  -- for i < n: n + (n ∸ i) = (n + n) ∸ i
  double-∸ : ∀ (i k : Δ ⇒ N) →
             (ℕ.suc k ℕ.+ i) ℕ.+ ((ℕ.suc k ℕ.+ i) ℕ.∸ i) ≈ ((ℕ.suc k ℕ.+ i) ℕ.+ (ℕ.suc k ℕ.+ i)) ℕ.∸ i
  double-∸ i k = ℕ.+-cong refl (ℕ.+-∸ (ℕ.suc k) i)
    ○ ⟺ (ℕ.∸-cong (⟺ (ℕ.+-assoc _ (ℕ.suc k) i)) refl ○ ℕ.+-∸ _ i)

  minus0 : ∀ (u : Δ ⇒ C) → u - 0# ≈ u
  minus0 {Δ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Δ

  neg-sub : ∀ (u : Δ ⇒ C) → - (0# - u) ≈ u
  neg-sub {Δ} u = solve 1 (λ u → :- (con (+ 0) :- u) := u) refl u
    where open RS Δ

  neg-self : ∀ (u : Δ ⇒ C) → - (u - u) ≈ 0#
  neg-self {Δ} u = solve 1 (λ u → :- (u :- u) := con (+ 0)) refl u
    where open RS Δ

  from-gap : ∀ {p s : Δ ⇒ C} → p - s ≈ 0# → s ≈ p
  from-gap {Δ} {p} {s} e = solve 2 (λ p s → s := p :- (p :- s)) refl p s
    ○ H.+-congˡ Δ (H.-‿cong Δ e) ○ minus0 p
    where open RS Δ

  ≤-·-nonneg : ∀ {p q z : Δ ⇒ C} → p ≤ q → 0# ≤ z → z · p ≤ z · q
  ≤-·-nonneg {Δ} {p} {q} {z} le nz = 0≤-⇒≤ F (≤-resp-≈ F refl
    (solve 3 (λ p q z → z :* (q :- p) := z :* q :- z :* p) refl p q z) (0≤-· nz (≤⇒0≤- F le)))
    where open RS Δ

  -- |E (y, m + j) − E (y, m)| ≤ E (K, m + j) − E (K, m) for |y| ≤ K
  tail-bound : ∀ {K y : Γ ⇒ C} → W K y 0# → ∀ {E} (g : E ⇒ Γ) (m j : E ⇒ N) →
               W (es (K ∘ g) (m ℕ.+ j) - es (K ∘ g) m) (es (y ∘ g) (m ℕ.+ j) - es (y ∘ g) m) 0#
  tail-bound {Γ} {K} {y} hy {E} g m j =
    within-resp (⟺ (rest K)) (⟺ (rest y)) refl (psum-dominate T T ⟨ y ∘ g , m ⟩ ⟨ K ∘ g , m ⟩ dom j)
    where
    T : (C ×ᶜ N) ×ᶜ N ⇒ C
    T = term ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.+ π₂ ⟩
    rest : ∀ (z : Γ ⇒ C) → es (z ∘ g) (m ℕ.+ j) - es (z ∘ g) m ≈ psum T ∘ ⟨ ⟨ z ∘ g , m ⟩ , j ⟩
    rest z = H.+-congʳ E (psum-split term (z ∘ g) m j) ○ solve 2 (λ p q → (p :+ q) :- p := q) refl _ _
      where open RS E
    T-pt : ∀ {D} (z : Γ ⇒ C) (h : D ⇒ E) (i : D ⇒ N) →
           T ∘ ⟨ ⟨ z ∘ g , m ⟩ ∘ h , i ⟩ ≈ tm (z ∘ g ∘ h) (m ∘ h ℕ.+ i)
    T-pt z h i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁ ○ pullˡ project₁ ○ assoc)
                                       (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁ ○ pullˡ project₂) project₂))
    dom : ∀ {D} (h : D ⇒ E) (i : D ⇒ N) →
          W (T ∘ ⟨ ⟨ K ∘ g , m ⟩ ∘ h , i ⟩) (T ∘ ⟨ ⟨ y ∘ g , m ⟩ ∘ h , i ⟩) 0#
    dom h i = within-resp (⟺ (T-pt K h i)) (⟺ (T-pt y h i)) refl (term-bound hy (g ∘ h) _)

  -- the gap for x, y is bounded by the gap for K, K
  gap-dom : ∀ {K x y : Γ ⇒ C} → W K x 0# → W K y 0# → ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) →
            W (psum (Conv.Df K K) ∘ ⟨ ⟨ a , n ⟩ , n ⟩) (psum (Conv.Df x y) ∘ ⟨ ⟨ a , n ⟩ , n ⟩) 0#
  gap-dom {Γ = Γ} {Δ = Δ} {K = K} {x = x} {y = y} hx hy a n = psum-dominate (Conv.Df x y) (Conv.Df K K) ⟨ a , n ⟩ ⟨ a , n ⟩ dom n
    where
    dom : ∀ {D} (h : D ⇒ Δ) (i : D ⇒ N) →
          W (Conv.Df K K ∘ ⟨ ⟨ a , n ⟩ ∘ h , i ⟩) (Conv.Df x y ∘ ⟨ ⟨ a , n ⟩ ∘ h , i ⟩) 0#
    dom {D} h i = within-resp (⟺ (Conv.Df-pt K K _ i)) (⟺ (Conv.Df-pt x y _ i)) refl
      (bound-· (within-resp d d refl (tail-bound hy (π₁ ∘ ⟨ a , n ⟩ ∘ h) (m ℕ.∸ i) (m ℕ.∸ (m ℕ.∸ i))))
               (term-bound hx (π₁ ∘ ⟨ a , n ⟩ ∘ h) i))
      where
      m : D ⇒ N
      m = π₂ ∘ ⟨ a , n ⟩ ∘ h
      d : ∀ {z : D ⇒ C} → es z ((m ℕ.∸ i) ℕ.+ (m ℕ.∸ (m ℕ.∸ i))) - es z (m ℕ.∸ i) ≈ es z m - es z (m ℕ.∸ i)
      d = H.+-congʳ D (es-cong refl (⟺ (∸-split m i)))

  -- E (K, n)² ≤ E (2K, 2n) for 0 ≤ K
  square : ∀ {K : Γ ⇒ C} → 0# ≤ K → ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) →
           es (K ∘ a) n · es (K ∘ a) n ≤ es (K ∘ a + K ∘ a) (n ℕ.+ n)
  square {Γ = Γ} {Δ = Δ} {K = K} p a n =
    ≤-resp-≈ F (Conv.product K K a n) (psum-cong Hf (Conv.Rf K K) Q Q₂ eqr (n ℕ.+ n) ○ Conv.triangle K K a (n ℕ.+ n))
      (≤-trans (psum-mono Pf Gf Q Q mono n)
        (≤-resp-≈ F (⟺ (psum-bounded Gf Hf eqb a n)) refl (psum-extend Hf nn Q n n)))
    where
    Q Q₂ : Δ ⇒ Γ ×ᶜ N
    Q = ⟨ a , n ⟩
    Q₂ = ⟨ a , n ℕ.+ n ⟩
    Pf Gf Hf : (Γ ×ᶜ N) ×ᶜ N ⇒ C
    Pf = Conv.Pf K K
    Gf = tm (K ∘ 𝑎) 𝑖 · es (K ∘ 𝑎) (𝑛 ℕ.+ (𝑛 ℕ.∸ 𝑖))
    Hf = tm (K ∘ 𝑎) 𝑖 · es (K ∘ 𝑎) ((𝑛 ℕ.+ 𝑛) ℕ.∸ 𝑖)

    Gf-pt : ∀ {D} (b : D ⇒ Γ ×ᶜ N) (i : D ⇒ N) →
            Gf ∘ ⟨ b , i ⟩ ≈ tm (K ∘ π₁ ∘ b) i · es (K ∘ π₁ ∘ b) (π₂ ∘ b ℕ.+ (π₂ ∘ b ℕ.∸ i))
    Gf-pt {D} b i = ∘-· _ _ _ ○ H.*-cong D (tm∘ _ _ _ ○ tm-cong (𝑎-pt K) project₂)
      (es∘ _ _ _ ○ es-cong (𝑎-pt K) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong 𝑛-pt (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong 𝑛-pt project₂)))
    Hf-pt : ∀ {D} (b : D ⇒ Γ ×ᶜ N) (i : D ⇒ N) →
            Hf ∘ ⟨ b , i ⟩ ≈ tm (K ∘ π₁ ∘ b) i · es (K ∘ π₁ ∘ b) ((π₂ ∘ b ℕ.+ π₂ ∘ b) ℕ.∸ i)
    Hf-pt {D} b i = ∘-· _ _ _ ○ H.*-cong D (tm∘ _ _ _ ○ tm-cong (𝑎-pt K) project₂)
      (es∘ _ _ _ ○ es-cong (𝑎-pt K) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (ℕ.∘-+ _ _ _ ○ ℕ.+-cong 𝑛-pt 𝑛-pt) project₂))

    tm-nn : ∀ {D} (g : D ⇒ Γ) (i : D ⇒ N) → 0# ≤ tm (K ∘ g) i
    tm-nn g i = term-nonneg (≤-resp-≈ F (∘-0 g) refl (≤-stable g p)) i
    es-nn : ∀ {D} (g : D ⇒ Γ) (i : D ⇒ N) → 0# ≤ es (K ∘ g) i
    es-nn g i = ≤-resp-≈ F (psum-zero term _) (es-cong refl (ℕ.+-identityˡ i)) (expS-mono p g ℕ.zero i)

    mono : ∀ {D} (h : D ⇒ Δ) (i : D ⇒ N) → Pf ∘ ⟨ Q ∘ h , i ⟩ ≤ Gf ∘ ⟨ Q ∘ h , i ⟩
    mono {D} h i = ≤-resp-≈ F (H.*-comm D _ _ ○ ⟺ (Conv.Pf-pt K K _ i)) (⟺ (Gf-pt _ i))
      (≤-·-nonneg (expS-mono p (π₁ ∘ Q ∘ h) (π₂ ∘ Q ∘ h) (π₂ ∘ Q ∘ h ℕ.∸ i)) (tm-nn _ i))

    eqb : ∀ {D} (b : D ⇒ Γ) (i k : D ⇒ N) →
          Gf ∘ ⟨ ⟨ b , ℕ.suc k ℕ.+ i ⟩ , i ⟩ ≈ Hf ∘ ⟨ ⟨ b , ℕ.suc k ℕ.+ i ⟩ , i ⟩
    eqb {D} b i k = Gf-pt _ i
      ○ H.*-congˡ D (es-cong refl (ℕ.+-cong project₂ (ℕ.∸-cong project₂ refl) ○ double-∸ i k
                                   ○ ℕ.∸-cong (ℕ.+-cong (⟺ project₂) (⟺ project₂)) refl))
      ○ ⟺ (Hf-pt _ i)

    nn : ∀ {D} (b : D ⇒ Γ ×ᶜ N) (i : D ⇒ N) → 0# ≤ Hf ∘ ⟨ b , i ⟩
    nn b i = ≤-resp-≈ F refl (⟺ (Hf-pt b i)) (0≤-· (tm-nn (π₁ ∘ b) i) (es-nn (π₁ ∘ b) _))

    eqr : ∀ {D} (h : D ⇒ Δ) (i : D ⇒ N) → Hf ∘ ⟨ Q ∘ h , i ⟩ ≈ Conv.Rf K K ∘ ⟨ Q₂ ∘ h , i ⟩
    eqr {D} h i = Hf-pt _ i
      ○ H.*-cong D (tm-cong (refl⟩∘⟨ π₁-at a n (n ℕ.+ n) h) refl)
          (es-cong (refl⟩∘⟨ π₁-at a n (n ℕ.+ n) h)
             (ℕ.∸-cong (ℕ.+-cong (π₂-at a n h) (π₂-at a n h) ○ ⟺ (ℕ.∘-+ _ _ _) ○ ⟺ (π₂-at a (n ℕ.+ n) h)) refl))
      ○ ⟺ (Conv.Rf-pt K K _ i)

------------------------------------------------------------------------
-- exp (x + y) = exp x · exp y

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F) where

  private
    ex : C ⇒ C
    ex = exp cc arch

    S : Γ ⇒ C → Γ ×ᶜ N ⇒ C
    S z = expS ∘ (z ⁂ id)

    S-pt : ∀ (z : Γ ⇒ C) (g : Δ ⇒ Γ) (n : Δ ⇒ N) → S z ∘ ⟨ g , n ⟩ ≈ es (z ∘ g) n
    S-pt z g n = pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ)

    S-conv : ∀ (z : Γ ⇒ C) → Converges (S z) (ex ∘ z)
    S-conv z = limit-stable z (exp-converges cc arch)

  exp-+ : ∀ (x y : Γ ⇒ C) → ex ∘ (x + y) ≈ ex ∘ x · ex ∘ y
  exp-+ {Γ} x y = from-gap L≈0
    where
    K K₂ : Γ ⇒ C
    K = ∣ x ∣ + ∣ y ∣
    K₂ = K + K

    K≥0 : 0# ≤ K
    K≥0 = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F (∣∣-nonneg x) (∣∣-nonneg y))

    hx : W K x 0#
    hx = mkWithin (≤-resp-≈ F (⟺ (minus0 x)) refl (≤-trans (≤-∣∣ x) left))
                  (≤-resp-≈ F (⟺ (H.+-identityˡ Γ _)) refl (≤-trans (-≤-∣∣ x) left))
      where
      left : ∣ x ∣ ≤ K
      left = ≤-resp-≈ F (H.+-identityʳ Γ _) refl (+-mono-≤ F ≤-refl (∣∣-nonneg y))

    hy : W K y 0#
    hy = mkWithin (≤-resp-≈ F (⟺ (minus0 y)) refl (≤-trans (≤-∣∣ y) right))
                  (≤-resp-≈ F (⟺ (H.+-identityˡ Γ _)) refl (≤-trans (-≤-∣∣ y) right))
      where
      right : ∣ y ∣ ≤ K
      right = ≤-resp-≈ F (H.+-identityˡ Γ _) refl (+-mono-≤ F (∣∣-nonneg x) ≤-refl)

    seqD seqG : Γ ×ᶜ N ⇒ C
    seqD = S x · S y - S (x + y)
    seqG = S K₂ ∘ ⟨ π₁ , π₂ ℕ.+ π₂ ⟩ - S K₂

    cD : Converges seqD (ex ∘ x · ex ∘ y - ex ∘ (x + y))
    cD = limit-− (limit-· (S-conv x) (S-conv y)) (S-conv (x + y))

    cG : Converges seqG (ex ∘ K₂ - ex ∘ K₂)
    cG = limit-− (limit-double (S-conv K₂)) (S-conv K₂)

    D-pt : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → seqD ∘ ⟨ g , n ⟩ ≈ psum (Conv.Df x y) ∘ ⟨ ⟨ g , n ⟩ , n ⟩
    D-pt {Δ} g n = diff∘ _ _ _
      ○ H.+-cong Δ (∘-· _ _ _ ○ H.*-cong Δ (S-pt x g n) (S-pt y g n))
                   (H.-‿cong Δ (S-pt (x + y) g n ○ es-cong (∘-+ _ _ _) refl))
      ○ ⟺ (Conv.gap x y g n)

    G-pt : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
           seqG ∘ ⟨ g , n ⟩ ≈ es (K ∘ g + K ∘ g) (n ℕ.+ n) - es (K ∘ g + K ∘ g) n
    G-pt {Δ} g n = diff∘ _ _ _
      ○ H.+-cong Δ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ project₂))
                     ○ S-pt K₂ g _ ○ es-cong (∘-+ _ _ _) refl)
                   (H.-‿cong Δ (S-pt K₂ g n ○ es-cong (∘-+ _ _ _) refl))

    bound : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (seqG ∘ ⟨ g , n ⟩) (seqD ∘ ⟨ g , n ⟩) 0#
    bound g n = within-resp refl (⟺ (D-pt g n)) refl
      (within-mono (≤-resp-≈ F (⟺ (Conv.gap K K g n)) (⟺ (G-pt g n)) (+-mono-≤ F (square K≥0 g n) ≤-refl))
         (gap-dom hx hy g n))

    up : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → seqD ∘ ⟨ g , n ⟩ ≤ seqG ∘ ⟨ g , n ⟩
    up g n = ≤-resp-≈ F (minus0 _) refl (Within.upper (bound g n))

    lo : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → (- seqG) ∘ ⟨ g , n ⟩ ≤ seqD ∘ ⟨ g , n ⟩
    lo g n = ≤-resp-≈ F (⟺ (∘-- _ _)) (neg-sub _) (neg-≤ F (Within.lower (bound g n)))

    L≈0 : ex ∘ x · ex ∘ y - ex ∘ (x + y) ≈ 0#
    L≈0 = ≤-antisym (≤-resp-≈ F refl (H.-‿inverseʳ Γ _) (limit-≤ cD cG up))
                    (≤-resp-≈ F (neg-self _) refl (limit-≤ (limit-neg cG) cD lo))
