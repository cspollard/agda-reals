{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The binomial theorem for the exponential series, and the product of
-- partial sums.
--
-- Write t (z, n) = zⁿ/n! (Exp.term), E (z, n) = Σ_{i<n} t (z, i), and
--
--   tr (z, n, i) = [i ≤ n] t (z, n − i) = isz (i ∸ n) · t (z, n ∸ i)
--
-- (Sums.isz). Facts about tr hold for all n, i: each is proved by
-- Order.by-diag, which splits N × N along the diagonal.
--
-- Binomial theorem (Conv.binomial): the convolution
--
--   c (n) = Σ_{i<n+1} t (x, i) · tr (y, n, i)
--
-- is t (x + y, n). Induction on n, with step (n+1) c (n+1) = (x + y) c (n),
-- from n+1 = i + (n+1−i) under tr, i t (x, i) = x t (x, i−1) and
-- (n+1−i) tr (y, n+1, i) = y tr (y, n, i).
--
-- Triangle (Conv.triangle): Σ_{i<n} t (x, i) E (y, n ∸ i) = E (x + y, n),
-- from E (y, n+1 ∸ i) = E (y, n ∸ i) + tr (y, n, i) and the binomial
-- theorem. With Conv.product, E (x, n) E (y, n) = Σ_{i<n} E (y, n) t (x, i),
-- this gives the gap (Conv.gap):
--
--   E (x, n) E (y, n) − E (x + y, n) = Σ_{i<n} t (x, i) (E (y, n) − E (y, n ∸ i)).
--
-- ExpAdd bounds the gap and passes to the limit.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.Binomial
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open OF regular extensive using (cartesian)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-zero)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F using (ι; inv-at)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (ι-+; ≈-ind)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (psum; psum-zero; psum-suc)
open import Categories.Object.Reals.Analysis.Sums regular extensive pnno F M
  using (psum-cong; psum-+; psum-scale; psum-shift; isz; isz-zero; isz-suc)
open import Categories.Object.Reals.Analysis.Exp regular extensive pnno F M using (term; term-zero; term-suc; expS)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ E : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

------------------------------------------------------------------------
-- Terms, partial sums and truncated terms at generalised elements

tm es : Δ ⇒ C → Δ ⇒ N → Δ ⇒ C
tm z n = term ∘ ⟨ z , n ⟩
es z n = expS ∘ ⟨ z , n ⟩

tr : Δ ⇒ C → Δ ⇒ N → Δ ⇒ N → Δ ⇒ C
tr z n i = isz ∘ (i ℕ.∸ n) · tm z (n ℕ.∸ i)

tm-cong : ∀ {z z′ : Δ ⇒ C} {n n′ : Δ ⇒ N} → z ≈ z′ → n ≈ n′ → tm z n ≈ tm z′ n′
tm-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

es-cong : ∀ {z z′ : Δ ⇒ C} {n n′ : Δ ⇒ N} → z ≈ z′ → n ≈ n′ → es z n ≈ es z′ n′
es-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

tm∘ : ∀ (z : Δ ⇒ C) (n : Δ ⇒ N) (h : E ⇒ Δ) → tm z n ∘ h ≈ tm (z ∘ h) (n ∘ h)
tm∘ z n h = pullʳ ⟨⟩∘

es∘ : ∀ (z : Δ ⇒ C) (n : Δ ⇒ N) (h : E ⇒ Δ) → es z n ∘ h ≈ es (z ∘ h) (n ∘ h)
es∘ z n h = pullʳ ⟨⟩∘

private
  tr-cong : ∀ {z z′ : Δ ⇒ C} {n n′ i i′ : Δ ⇒ N} → z ≈ z′ → n ≈ n′ → i ≈ i′ → tr z n i ≈ tr z′ n′ i′
  tr-cong {Δ} p q s = H.*-cong Δ (refl⟩∘⟨ ℕ.∸-cong s q) (tm-cong p (ℕ.∸-cong q s))

  tr∘ : ∀ (z : Δ ⇒ C) (n i : Δ ⇒ N) (h : E ⇒ Δ) → tr z n i ∘ h ≈ tr (z ∘ h) (n ∘ h) (i ∘ h)
  tr∘ {E = E} z n i h = ∘-· _ _ _
    ○ H.*-cong E (assoc ○ (refl⟩∘⟨ ℕ.∘-∸ _ _ _)) (tm∘ z _ h ○ tm-cong refl (ℕ.∘-∸ _ _ _))

  suc-cong : ∀ {x y : Δ ⇒ N} → x ≈ y → ℕ.suc x ≈ ℕ.suc y
  suc-cong p = refl⟩∘⟨ p

  ι-zero : ι ∘ ℕ.zero {Δ} ≈ 0#
  ι-zero = fromℕᴿ-zero {commutativeRing}

  -- the generic elements of C × (N × N), for Order.by-diag
  n₁ : ∀ {a : E ⇒ C} {x y : E ⇒ N} → (π₁ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ x
  n₁ = pullʳ project₂ ○ project₁

  n₂ : ∀ {a : E ⇒ C} {x y : E ⇒ N} → (π₂ ∘ π₂) ∘ ⟨ a , ⟨ x , y ⟩ ⟩ ≈ y
  n₂ = pullʳ project₂ ○ project₂

  tr-nat : ∀ (z : E ⇒ C) (x y : E ⇒ N) → tr π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ∘ ⟨ z , ⟨ x , y ⟩ ⟩ ≈ tr z x y
  tr-nat z x y = tr∘ _ _ _ _ ○ tr-cong project₁ n₁ n₂

------------------------------------------------------------------------
-- Facts about truncated terms

private
  -- (d + 1) t (z, d + 1) = z t (z, d)
  tm-step : ∀ (z : Δ ⇒ C) (d : Δ ⇒ N) → (ι ∘ ℕ.suc d) · tm z (ℕ.suc d) ≈ z · tm z d
  tm-step {Δ} z d = H.*-congˡ Δ (term-suc z d)
    ○ solve 4 (λ I T Z R → I :* ((T :* Z) :* R) := (I :* R) :* (Z :* T)) refl _ _ _ _
    ○ H.*-congʳ Δ (inv-at d) ○ H.*-identityˡ Δ _
    where open RS Δ

  -- on the diagonal and below it
  tr-on : ∀ (z : Δ ⇒ C) (d n : Δ ⇒ N) → tr z (d ℕ.+ n) n ≈ tm z d
  tr-on {Δ} z d n = H.*-cong Δ ((refl⟩∘⟨ ℕ.∸-+ˡ-zero n d) ○ isz-zero) (tm-cong refl (ℕ.+-∸ d n))
    ○ H.*-identityˡ Δ _

  tr-diag : ∀ (z : Δ ⇒ C) (n : Δ ⇒ N) → tr z n n ≈ 1#
  tr-diag {Δ} z n = H.*-cong Δ ((refl⟩∘⟨ ℕ.∸-self n) ○ isz-zero) (tm-cong refl (ℕ.∸-self n) ○ term-zero z)
    ○ H.*-identityˡ Δ _

  -- above the diagonal
  tr-above : ∀ (z : Δ ⇒ C) (n d : Δ ⇒ N) → tr z n (ℕ.suc d ℕ.+ n) ≈ 0#
  tr-above {Δ} z n d = H.*-congʳ Δ ((refl⟩∘⟨ ℕ.+-∸ (ℕ.suc d) n) ○ isz-suc d) ○ H.zeroˡ Δ _

  tr-next : ∀ (z : Δ ⇒ C) (n : Δ ⇒ N) → tr z n (ℕ.suc n) ≈ 0#
  tr-next z n = tr-cong refl refl (⟺ (ℕ.+-sucˡ ℕ.zero n ○ suc-cong (ℕ.+-identityˡ n))) ○ tr-above z n ℕ.zero

  tr-suc : ∀ (z : Δ ⇒ C) (n i : Δ ⇒ N) → tr z (ℕ.suc n) (ℕ.suc i) ≈ tr z n i
  tr-suc {Δ} z n i = H.*-cong Δ (refl⟩∘⟨ ℕ.suc-∸ i n) (tm-cong refl (ℕ.suc-∸ n i))

  -- n = i + (n − i) under tr
  tr-split : ∀ (z : Δ ⇒ C) (n i : Δ ⇒ N) → (ι ∘ n) · tr z n i ≈ (ι ∘ i + ι ∘ (n ℕ.∸ i)) · tr z n i
  tr-split = λ z n i → ℕ.by-diag {A = C}
    (λ z n i → (ι ∘ n) · tr z n i) (λ z n i → (ι ∘ i + ι ∘ (n ℕ.∸ i)) · tr z n i)
    (λ {E} z x y → ∘-· _ _ _ ○ H.*-cong E (assoc ○ (refl⟩∘⟨ n₁)) (tr-nat z x y))
    (λ {E} z x y → ∘-· _ _ _ ○ H.*-cong E
       (∘-+ _ _ _ ○ H.+-cong E (assoc ○ (refl⟩∘⟨ n₂)) (assoc ○ (refl⟩∘⟨ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong n₁ n₂))))
       (tr-nat z x y))
    (λ {E} z n d → H.*-congʳ E (ι-+ d n ○ H.+-comm E _ _ ○ H.+-congˡ E (⟺ (refl⟩∘⟨ ℕ.+-∸ d n))))
    (λ {E} z n d → H.*-congˡ E (tr-above z n d) ○ H.zeroʳ E _ ○ ⟺ (H.*-congˡ E (tr-above z n d) ○ H.zeroʳ E _))
    z n i

  -- (n + 1 − i) tr (z, n + 1, i) = z tr (z, n, i)
  tr-lower : ∀ (z : Δ ⇒ C) (n i : Δ ⇒ N) → (ι ∘ (ℕ.suc n ℕ.∸ i)) · tr z (ℕ.suc n) i ≈ z · tr z n i
  tr-lower = λ z n i → ℕ.by-diag {A = C}
    (λ z n i → (ι ∘ (ℕ.suc n ℕ.∸ i)) · tr z (ℕ.suc n) i) (λ z n i → z · tr z n i)
    (λ {E} z x y → ∘-· _ _ _ ○ H.*-cong E
       (assoc ○ (refl⟩∘⟨ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (ℕ.∘-suc _ _ ○ suc-cong n₁) n₂)))
       (tr∘ _ _ _ _ ○ tr-cong project₁ (ℕ.∘-suc _ _ ○ suc-cong n₁) n₂))
    (λ {E} z x y → ∘-· _ _ _ ○ H.*-cong E project₁ (tr-nat z x y))
    (λ {E} z n d → H.*-cong E (refl⟩∘⟨ sdn∸n d n) (tr-cong refl (⟺ (ℕ.+-sucˡ d n)) refl ○ tr-on z (ℕ.suc d) n)
       ○ tm-step z d ○ ⟺ (H.*-congˡ E (tr-on z d n)))
    (λ {E} z n d → H.*-congʳ E ((refl⟩∘⟨ sn∸sdn d n) ○ ι-zero) ○ H.zeroˡ E _
       ○ ⟺ (H.*-congˡ E (tr-above z n d) ○ H.zeroʳ E _))
    z n i
    where
    sdn∸n : ∀ (d n : E ⇒ N) → ℕ.suc (d ℕ.+ n) ℕ.∸ n ≈ ℕ.suc d
    sdn∸n d n = ℕ.∸-cong (⟺ (ℕ.+-sucˡ d n)) refl ○ ℕ.+-∸ (ℕ.suc d) n
    sn∸sdn : ∀ (d n : E ⇒ N) → ℕ.suc n ℕ.∸ (ℕ.suc d ℕ.+ n) ≈ ℕ.zero
    sn∸sdn d n = ℕ.∸-cong refl (ℕ.+-sucˡ d n) ○ ℕ.suc-∸ n (d ℕ.+ n) ○ ℕ.∸-+ˡ-zero n d

  -- E (z, n + 1 ∸ i) = E (z, n ∸ i) + tr (z, n, i)
  es-step : ∀ (z : Δ ⇒ C) (n i : Δ ⇒ N) → es z (ℕ.suc n ℕ.∸ i) ≈ es z (n ℕ.∸ i) + tr z n i
  es-step = λ z n i → ℕ.by-diag {A = C}
    (λ z n i → es z (ℕ.suc n ℕ.∸ i)) (λ z n i → es z (n ℕ.∸ i) + tr z n i)
    (λ z x y → es∘ _ _ _ ○ es-cong project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (ℕ.∘-suc _ _ ○ suc-cong n₁) n₂))
    (λ {E} z x y → ∘-+ _ _ _ ○ H.+-cong E (es∘ _ _ _ ○ es-cong project₁ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong n₁ n₂))
                                          (tr-nat z x y))
    (λ {E} z n d → es-cong refl (ℕ.∸-cong (⟺ (ℕ.+-sucˡ d n)) refl ○ ℕ.+-∸ (ℕ.suc d) n) ○ psum-suc term z d
       ○ ⟺ (H.+-cong E (es-cong refl (ℕ.+-∸ d n)) (tr-on z d n)))
    (λ {E} z n d → es-cong refl (ℕ.∸-cong refl (ℕ.+-sucˡ d n) ○ ℕ.suc-∸ n (d ℕ.+ n) ○ ℕ.∸-+ˡ-zero n d)
       ○ ⟺ (H.+-cong E (es-cong refl (ℕ.∸-+ˡ-zero n (ℕ.suc d))) (tr-above z n d) ○ H.+-identityʳ E _))
    z n i

------------------------------------------------------------------------
-- The binomial theorem, the triangle sum and the gap

-- generic elements, shared with ExpAdd
module Gen {Γ : Obj} where
  -- generic elements of (Γ × N) × N: the point a, the bound n, the index i
  𝑎 : (Γ ×ᶜ N) ×ᶜ N ⇒ Γ
  𝑎 = π₁ ∘ π₁
  𝑛 𝑖 : (Γ ×ᶜ N) ×ᶜ N ⇒ N
  𝑛 = π₂ ∘ π₁
  𝑖 = π₂

  module _ {E} {b : E ⇒ Γ ×ᶜ N} {i : E ⇒ N} where
    𝑎-pt : ∀ (f : Γ ⇒ C) → (f ∘ 𝑎) ∘ ⟨ b , i ⟩ ≈ f ∘ π₁ ∘ b
    𝑎-pt f = pullʳ (pullʳ project₁)
    𝑛-pt : 𝑛 ∘ ⟨ b , i ⟩ ≈ π₂ ∘ b
    𝑛-pt = pullʳ project₁

  -- parameters ⟨ a , n ⟩ ∘ h
  π₁-at : ∀ {E D} (a : E ⇒ Γ) (n n′ : E ⇒ N) (h : D ⇒ E) → π₁ ∘ ⟨ a , n ⟩ ∘ h ≈ π₁ ∘ ⟨ a , n′ ⟩ ∘ h
  π₁-at a n n′ h = pullˡ project₁ ○ ⟺ (pullˡ project₁)

  π₂-at : ∀ {E D} (a : E ⇒ Γ) (n : E ⇒ N) (h : D ⇒ E) → π₂ ∘ ⟨ a , n ⟩ ∘ h ≈ n ∘ h
  π₂-at a n h = pullˡ project₂

open Gen

module Conv {Γ} (x y : Γ ⇒ C) where

  -- the convolution c (n) = Σ_{i<n+1} t (x, i) tr (y, n, i)
  cs : (Γ ×ᶜ N) ×ᶜ N ⇒ C
  cs = tm (x ∘ 𝑎) 𝑖 · tr (y ∘ 𝑎) 𝑛 𝑖

  cs-pt : ∀ (b : E ⇒ Γ ×ᶜ N) (i : E ⇒ N) → cs ∘ ⟨ b , i ⟩ ≈ tm (x ∘ π₁ ∘ b) i · tr (y ∘ π₁ ∘ b) (π₂ ∘ b) i
  cs-pt {E} b i = ∘-· _ _ _ ○ H.*-cong E (tm∘ _ _ _ ○ tm-cong (𝑎-pt x) project₂)
                                         (tr∘ _ _ _ _ ○ tr-cong (𝑎-pt y) 𝑛-pt project₂)

  c : Δ ⇒ Γ → Δ ⇒ N → Δ ⇒ C
  c a n = psum cs ∘ ⟨ ⟨ a , n ⟩ , ℕ.suc n ⟩

  private
    s₁ s₂ : (Γ ×ᶜ N) ×ᶜ N ⇒ C
    s₁ = (ι ∘ 𝑖) · cs
    s₂ = tm (x ∘ 𝑎) 𝑖 · ((ι ∘ (𝑛 ℕ.∸ 𝑖)) · tr (y ∘ 𝑎) 𝑛 𝑖)

    key : ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) → (ι ∘ ℕ.suc n) · c a (ℕ.suc n) ≈ (x ∘ a + y ∘ a) · c a n
    key {Δ} a n =
      H.*-congʳ Δ (⟺ (pullʳ project₂))
      ○ ⟺ (psum-scale (ι ∘ π₂) cs P (ℕ.suc m))
      ○ psum-cong _ (s₁ + s₂) P P split (ℕ.suc m)
      ○ psum-+ s₁ s₂ P (ℕ.suc m)
      ○ H.+-cong Δ part₁ part₂
      ○ ⟺ (H.distribʳ Δ _ _ _)
      where
      m : Δ ⇒ N
      m = ℕ.suc n
      P Q : Δ ⇒ Γ ×ᶜ N
      P = ⟨ a , m ⟩
      Q = ⟨ a , n ⟩

      split : ∀ {E} (h : E ⇒ Δ) (i : E ⇒ N) →
              ((ι ∘ π₂) ∘ π₁ · cs) ∘ ⟨ P ∘ h , i ⟩ ≈ (s₁ + s₂) ∘ ⟨ P ∘ h , i ⟩
      split {E} h i = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ assoc) (cs-pt _ i)
        ○ H.*-congˡ E (H.*-comm E _ _) ○ ⟺ (H.*-assoc E _ _ _)
        ○ H.*-congʳ E (tr-split _ _ i)
        ○ solve 4 (λ I J R T → ((I :+ J) :* R) :* T := I :* (T :* R) :+ T :* (J :* R)) refl _ _ _ _
        ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (cs-pt _ i))
               (∘-· _ _ _ ○ H.*-cong E (tm∘ _ _ _ ○ tm-cong (𝑎-pt x) project₂)
                 (∘-· _ _ _ ○ H.*-cong E (pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong 𝑛-pt project₂))
                                         (tr∘ _ _ _ _ ○ tr-cong (𝑎-pt y) 𝑛-pt project₂))))
        where open RS E

      part₁ : psum s₁ ∘ ⟨ P , ℕ.suc m ⟩ ≈ x ∘ a · c a n
      part₁ = psum-shift s₁ P m
        ○ H.+-cong Δ (∘-· _ _ _ ○ H.*-congʳ Δ (pullʳ project₂ ○ ι-zero) ○ H.zeroˡ Δ _)
                     (psum-cong _ ((x ∘ π₁) ∘ π₁ · cs) P Q eq₁ m ○ psum-scale (x ∘ π₁) cs Q m)
        ○ H.+-identityˡ Δ _ ○ H.*-congʳ Δ (pullʳ project₁)
        where
        eq₁ : ∀ {E} (h : E ⇒ Δ) (i : E ⇒ N) →
              (s₁ ∘ ⟨ π₁ , ℕ.suc π₂ ⟩) ∘ ⟨ P ∘ h , i ⟩ ≈ ((x ∘ π₁) ∘ π₁ · cs) ∘ ⟨ Q ∘ h , i ⟩
        eq₁ {E} h i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂))
          ○ ∘-· _ _ _ ○ H.*-cong E (pullʳ project₂) (cs-pt _ _)
          ○ ⟺ (H.*-assoc E _ _ _)
          ○ H.*-cong E (tm-step _ i ○ H.*-cong E (refl⟩∘⟨ π₁-at a m n h) (tm-cong (refl⟩∘⟨ π₁-at a m n h) refl))
                       (tr-cong (refl⟩∘⟨ π₁-at a m n h) (π₂-at a m h ○ ℕ.∘-suc n h) refl
                        ○ tr-suc _ _ i ○ tr-cong refl (⟺ (π₂-at a n h)) refl)
          ○ H.*-assoc E _ _ _
          ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ assoc) (cs-pt _ i))

      part₂ : psum s₂ ∘ ⟨ P , ℕ.suc m ⟩ ≈ y ∘ a · c a n
      part₂ = psum-cong s₂ ((y ∘ π₁) ∘ π₁ · cs) P Q eq₂ (ℕ.suc m) ○ psum-scale (y ∘ π₁) cs Q (ℕ.suc m)
        ○ H.*-cong Δ (pullʳ project₁) (psum-suc cs Q m ○ H.+-congˡ Δ last ○ H.+-identityʳ Δ _)
        where
        last : cs ∘ ⟨ Q , m ⟩ ≈ 0#
        last = cs-pt Q m ○ H.*-congˡ Δ (tr-cong refl project₂ refl ○ tr-next _ n) ○ H.zeroʳ Δ _
        eq₂ : ∀ {E} (h : E ⇒ Δ) (i : E ⇒ N) → s₂ ∘ ⟨ P ∘ h , i ⟩ ≈ ((y ∘ π₁) ∘ π₁ · cs) ∘ ⟨ Q ∘ h , i ⟩
        eq₂ {E} h i = ∘-· _ _ _
          ○ H.*-cong E (tm∘ _ _ _ ○ tm-cong (𝑎-pt x ○ (refl⟩∘⟨ π₁-at a m n h)) project₂)
              (∘-· _ _ _
               ○ H.*-cong E (pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (𝑛-pt ○ π₂-at a m h ○ ℕ.∘-suc n h) project₂))
                            (tr∘ _ _ _ _ ○ tr-cong (𝑎-pt y ○ (refl⟩∘⟨ π₁-at a m n h)) (𝑛-pt ○ π₂-at a m h ○ ℕ.∘-suc n h) project₂)
               ○ tr-lower _ _ i)
          ○ H.*-congˡ E (H.*-congˡ E (tr-cong refl (⟺ (π₂-at a n h)) refl))
          ○ solve 3 (λ T Y R → T :* (Y :* R) := Y :* (T :* R)) refl _ _ _
          ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ assoc) (cs-pt _ i))
          where open RS E

  binomial : ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) → c a n ≈ tm (x ∘ a + y ∘ a) n
  binomial a n = ⟺ (u-pt a n) ○ ≈-ind u v base step a n ○ v-pt a n
    where
    u v : Γ ×ᶜ N ⇒ C
    u = psum cs ∘ ⟨ id , ℕ.suc π₂ ⟩
    v = tm (x ∘ π₁ + y ∘ π₁) π₂
    u-pt : ∀ {E} (a : E ⇒ Γ) (n : E ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ c a n
    u-pt a n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (pullʳ project₂))
    v-pt : ∀ {E} (a : E ⇒ Γ) (n : E ⇒ N) → v ∘ ⟨ a , n ⟩ ≈ tm (x ∘ a + y ∘ a) n
    v-pt {E} a n = tm∘ _ _ _ ○ tm-cong (∘-+ _ _ _ ○ H.+-cong E (pullʳ project₁) (pullʳ project₁)) project₂
    base : ∀ {E} (a : E ⇒ Γ) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩
    base {E} a = u-pt a _ ○ psum-suc cs _ _
      ○ H.+-cong E (psum-zero cs _)
          (cs-pt _ _ ○ H.*-cong E (term-zero _) (tr-cong refl project₂ refl ○ tr-diag _ _))
      ○ H.+-identityˡ E _ ○ H.*-identityˡ E _ ○ ⟺ (term-zero _) ○ ⟺ (v-pt a _)
    step : ∀ {E} (a : E ⇒ Γ) (n : E ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩ →
           u ∘ ⟨ a , ℕ.suc n ⟩ ≈ v ∘ ⟨ a , ℕ.suc n ⟩
    step {E} a n ih = u-pt a _
      ○ ⟺ (H.*-identityˡ E _) ○ H.*-congʳ E (⟺ (inv-at n))
      ○ solve 3 (λ I R X → (I :* R) :* X := R :* (I :* X)) refl _ _ _
      ○ H.*-congˡ E (key a n ○ H.*-congˡ E (⟺ (u-pt a n) ○ ih ○ v-pt a n))
      ○ solve 3 (λ R S T → R :* (S :* T) := (T :* S) :* R) refl _ _ _
      ○ ⟺ (term-suc _ n) ○ ⟺ (v-pt a _)
      where open RS E

  -- the triangle: Σ_{i<n} t (x, i) E (y, n ∸ i) = E (x + y, n)
  Rf : (Γ ×ᶜ N) ×ᶜ N ⇒ C
  Rf = tm (x ∘ 𝑎) 𝑖 · es (y ∘ 𝑎) (𝑛 ℕ.∸ 𝑖)

  Rf-pt : ∀ (b : E ⇒ Γ ×ᶜ N) (i : E ⇒ N) → Rf ∘ ⟨ b , i ⟩ ≈ tm (x ∘ π₁ ∘ b) i · es (y ∘ π₁ ∘ b) (π₂ ∘ b ℕ.∸ i)
  Rf-pt {E} b i = ∘-· _ _ _ ○ H.*-cong E (tm∘ _ _ _ ○ tm-cong (𝑎-pt x) project₂)
                                         (es∘ _ _ _ ○ es-cong (𝑎-pt y) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong 𝑛-pt project₂))

  triangle : ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) → psum Rf ∘ ⟨ ⟨ a , n ⟩ , n ⟩ ≈ es (x ∘ a + y ∘ a) n
  triangle a n = ⟺ (u-pt a n) ○ ≈-ind u v base step a n ○ v-pt a n
    where
    u v : Γ ×ᶜ N ⇒ C
    u = psum Rf ∘ ⟨ id , π₂ ⟩
    v = es (x ∘ π₁ + y ∘ π₁) π₂
    u-pt : ∀ {E} (a : E ⇒ Γ) (n : E ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ psum Rf ∘ ⟨ ⟨ a , n ⟩ , n ⟩
    u-pt a n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ project₂)
    v-pt : ∀ {E} (a : E ⇒ Γ) (n : E ⇒ N) → v ∘ ⟨ a , n ⟩ ≈ es (x ∘ a + y ∘ a) n
    v-pt {E} a n = es∘ _ _ _ ○ es-cong (∘-+ _ _ _ ○ H.+-cong E (pullʳ project₁) (pullʳ project₁)) project₂
    base : ∀ {E} (a : E ⇒ Γ) → u ∘ ⟨ a , ℕ.zero ⟩ ≈ v ∘ ⟨ a , ℕ.zero ⟩
    base a = u-pt a _ ○ psum-zero Rf _ ○ ⟺ (v-pt a _ ○ psum-zero term _)
    step : ∀ {E} (a : E ⇒ Γ) (n : E ⇒ N) → u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩ →
           u ∘ ⟨ a , ℕ.suc n ⟩ ≈ v ∘ ⟨ a , ℕ.suc n ⟩
    step {E} a n ih = u-pt a _
      ○ psum-cong Rf (Rf + cs) P Q eq (ℕ.suc n)
      ○ psum-+ Rf cs Q (ℕ.suc n)
      ○ H.+-congʳ E (psum-suc Rf Q n ○ H.+-congˡ E last ○ H.+-identityʳ E _)
      ○ H.+-cong E (⟺ (u-pt a n) ○ ih ○ v-pt a n) (binomial a n)
      ○ ⟺ (psum-suc term _ n) ○ ⟺ (v-pt a _)
      where
      P Q : E ⇒ Γ ×ᶜ N
      P = ⟨ a , ℕ.suc n ⟩
      Q = ⟨ a , n ⟩
      last : Rf ∘ ⟨ Q , n ⟩ ≈ 0#
      last = Rf-pt Q n ○ H.*-congˡ E (es-cong refl (ℕ.∸-cong project₂ refl ○ ℕ.∸-self n) ○ psum-zero term _)
        ○ H.zeroʳ E _
      eq : ∀ {D} (h : D ⇒ E) (i : D ⇒ N) → Rf ∘ ⟨ P ∘ h , i ⟩ ≈ (Rf + cs) ∘ ⟨ Q ∘ h , i ⟩
      eq {D} h i = Rf-pt _ i
        ○ H.*-cong D (tm-cong (refl⟩∘⟨ π₁-at a _ n h) refl)
            (es-cong (refl⟩∘⟨ π₁-at a _ n h) (ℕ.∸-cong (π₂-at a _ h ○ ℕ.∘-suc n h ○ suc-cong (⟺ (π₂-at a n h))) refl)
             ○ es-step _ _ i)
        ○ H.distribˡ D _ _ _
        ○ ⟺ (∘-+ _ _ _ ○ H.+-cong D (Rf-pt _ i) (cs-pt _ i))

  -- the gap: E (x, n) E (y, n) − E (x + y, n) = Σ_{i<n} t (x, i) (E (y, n) − E (y, n ∸ i))
  Df : (Γ ×ᶜ N) ×ᶜ N ⇒ C
  Df = tm (x ∘ 𝑎) 𝑖 · (es (y ∘ 𝑎) 𝑛 - es (y ∘ 𝑎) (𝑛 ℕ.∸ 𝑖))

  Df-pt : ∀ (b : E ⇒ Γ ×ᶜ N) (i : E ⇒ N) →
          Df ∘ ⟨ b , i ⟩ ≈ tm (x ∘ π₁ ∘ b) i · (es (y ∘ π₁ ∘ b) (π₂ ∘ b) - es (y ∘ π₁ ∘ b) (π₂ ∘ b ℕ.∸ i))
  Df-pt {E} b i = ∘-· _ _ _ ○ H.*-cong E (tm∘ _ _ _ ○ tm-cong (𝑎-pt x) project₂)
    (∘-− _ _ _ ○ H.+-cong E (es∘ _ _ _ ○ es-cong (𝑎-pt y) 𝑛-pt)
       (H.-‿cong E (es∘ _ _ _ ○ es-cong (𝑎-pt y) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong 𝑛-pt project₂))))

  -- the product: E (x, n) E (y, n) = Σ_{i<n} E (y, n) t (x, i)
  Pf : (Γ ×ᶜ N) ×ᶜ N ⇒ C
  Pf = (es (y ∘ π₁) π₂ ∘ π₁) · tm (x ∘ 𝑎) 𝑖

  Pf-pt : ∀ (b : E ⇒ Γ ×ᶜ N) (i : E ⇒ N) → Pf ∘ ⟨ b , i ⟩ ≈ es (y ∘ π₁ ∘ b) (π₂ ∘ b) · tm (x ∘ π₁ ∘ b) i
  Pf-pt {E} b i = ∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ es∘ _ _ _ ○ es-cong assoc refl)
                                         (tm∘ _ _ _ ○ tm-cong (𝑎-pt x) project₂)

  product : ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) → psum Pf ∘ ⟨ ⟨ a , n ⟩ , n ⟩ ≈ es (x ∘ a) n · es (y ∘ a) n
  product {Δ} a n = psum-scale (es (y ∘ π₁) π₂) (tm (x ∘ 𝑎) 𝑖) ⟨ a , n ⟩ n
    ○ H.*-cong Δ (es∘ _ _ _ ○ es-cong (pullʳ project₁) project₂)
                 (psum-cong (tm (x ∘ 𝑎) 𝑖) term ⟨ a , n ⟩ (x ∘ a)
                   (λ h i → tm∘ _ _ _ ○ tm-cong (𝑎-pt x ○ (refl⟩∘⟨ pullˡ project₁) ○ sym-assoc) project₂) n)
    ○ H.*-comm Δ _ _

  gap : ∀ (a : Δ ⇒ Γ) (n : Δ ⇒ N) →
        psum Df ∘ ⟨ ⟨ a , n ⟩ , n ⟩ ≈ es (x ∘ a) n · es (y ∘ a) n - es (x ∘ a + y ∘ a) n
  gap {Δ} a n = cancel (⟺ (psum-+ Df Rf Q n) ○ psum-cong (Df + Rf) Pf Q Q eq n ○ product a n)
    ○ H.+-congˡ Δ (H.-‿cong Δ (triangle a n))
    where
    Q : Δ ⇒ Γ ×ᶜ N
    Q = ⟨ a , n ⟩
    cancel : ∀ {p q s : Δ ⇒ C} → p + q ≈ s → p ≈ s - q
    cancel {p} {q} {s} e = solve 2 (λ p q → p := (p :+ q) :- q) refl p q ○ H.+-congʳ Δ e
      where open RS Δ
    eq : ∀ {D} (h : D ⇒ Δ) (i : D ⇒ N) → (Df + Rf) ∘ ⟨ Q ∘ h , i ⟩ ≈ Pf ∘ ⟨ Q ∘ h , i ⟩
    eq {D} h i = ∘-+ _ _ _ ○ H.+-cong D (Df-pt _ i) (Rf-pt _ i)
      ○ solve 3 (λ T A B → T :* (A :- B) :+ T :* B := A :* T) refl _ _ _
      ○ ⟺ (Pf-pt _ i)
      where open RS D
