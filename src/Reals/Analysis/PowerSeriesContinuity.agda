{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The sum of a power series is bounded and Lipschitz on |x| ≤ s < r,
-- hence continuous (M10).
--
-- With q r = s and (1 − q) ρ = 1:
--
--   |Σ cₙ xⁿ| ≤ K ρ                                    (sumOn-bound)
--
-- and, from xⁿ − yⁿ = (x − y) Σ_{i<n} xⁱ yⁿ⁻¹⁻ⁱ, |xⁿ − yⁿ| ≤ n sⁿ⁻¹ |x − y|
-- (pow-diff), so
--
--   |Σ cₙ xⁿ − Σ cₙ yⁿ| ≤ (K/r) (Σ n qⁿ⁻¹) |x − y| = (K/r) ρ² |x − y|
--
-- (sumOn-lipschitz), with (1 − q)² Σ_{i<n} i qⁱ⁻¹ ≤ 1 (dgeo-bound). The
-- clamp is 1-Lipschitz, so sumOn s is bounded and Lipschitz everywhere,
-- and continuous by Continuity.lipschitz-cont (sumOn-continuous). The
-- sum of an entire series is continuous (entireSum-continuous).
--
-- pow-diff and dgeo-bound are proved in PowerBounds and re-exported here.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerSeriesContinuity
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; 0≤-⇒≤; 0<1′; +-mono-≤; +-mono-≤-<; +-monoˡ-<; inv-pos; <⇒0<-; ·-monoʳ-<; neg-≤)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F
  using (ι; within-resp; within-mono; within-0; within-stable; within-refl; ≤-stable; max-within; min-within)
open import Reals.Analysis.Estimates regular extensive F
  using (bound-·; 0≤-·; within-nonneg; ·-monoˡ-≤; sq-bound; 0≤-1+sq)
open import Reals.Analysis.Limits regular extensive pnno F
  using (Converges; limit-resp; limit-const; limit-stable; limit-shift; limit-within)
open import Reals.Analysis.Series regular extensive pnno F M
  using (psum; psum-zero; psum-suc; pow; dominate; geo-closed; pow-nonneg)
open import Reals.Analysis.Sums regular extensive pnno F M using (psum-dominate; psum-scale; psum-shift)
open import Reals.Analysis.Continuity regular extensive pnno F M
  using (Continuous; lipschitz-cont; clamp; clamp-pt; clamp-lo; clamp-hi)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
open import Reals.Analysis.PowerBounds regular extensive pnno F M public using (pow-diff; dgeo-bound)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂)
  renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

------------------------------------------------------------------------
-- Small facts

private
  minus0 : ∀ (u : Γ ⇒ C) → u - 0# ≈ u
  minus0 {Γ} u = solve 1 (λ u → u :- con (+ 0) := u) refl u
    where open RS Γ

  zero-minus : ∀ (u : Γ ⇒ C) → 0# - u ≈ - u
  zero-minus {Γ} u = solve 1 (λ u → con (+ 0) :- u := :- u) refl u
    where open RS Γ

  sub-≤ : ∀ {x y : Γ ⇒ C} → 0# ≤ y → x - y ≤ x
  sub-≤ {Γ} {x} {y} p = 0≤-⇒≤ F (≤-resp-≈ F refl (solve 2 (λ x y → y := x :- (x :- y)) refl x y) p)
    where open RS Γ

  nonneg∘ : ∀ {K : Γ ⇒ C} → 0# ≤ K → (a : Δ ⇒ Γ) → 0# ≤ K ∘ a
  nonneg∘ p a = ≤-resp-≈ F (∘-0 a) refl (≤-stable a p)

  -- |y| ≤ y for 0 ≤ y
  within-self : ∀ {y : Γ ⇒ C} → 0# ≤ y → W y y 0#
  within-self {Γ} {y} p = mkWithin (≤-resp-≈ F (⟺ (minus0 y)) refl (≤-refl {x = y}))
    (0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Γ 0#) y+y (+-mono-≤ F p p)))
    where
    open RS Γ
    y+y : y + y ≈ y - (0# - y)
    y+y = solve 1 (λ y → y :+ y := y :- (con (+ 0) :- y)) refl y

  -- −K ≤ z ≤ K gives |z| ≤ K
  within-bounds : ∀ {K z : Γ ⇒ C} → - K ≤ z → z ≤ K → W K z 0#
  within-bounds {Γ} {K} {z} lo hi = mkWithin (≤-resp-≈ F (⟺ (minus0 z)) refl hi)
    (≤-resp-≈ F (⟺ (zero-minus z)) (solve 1 (λ k → :- (:- k) := k) refl K) (neg-≤ F lo))
    where open RS Γ

  W∘ : ∀ {K x : Γ ⇒ C} (g : Δ ⇒ Γ) → W K x 0# → W (K ∘ g) (x ∘ g) 0#
  W∘ g w = within-resp refl refl (∘-0 g) (within-stable g w)

------------------------------------------------------------------------
-- The estimates at a stage, for coefficients c bounded by K at a radius
-- r (|cₙ| rⁿ ≤ K), with r ri = 1, q = s ri < 1 and (1 − q) ρ = 1.
-- Consts c π holds these at the stage π : Γ₀ ⇒ Γ.

private
  record Consts {Γ} (c : Γ ×ᶜ N ⇒ C) {Γ₀ : Obj} (π : Γ₀ ⇒ Γ) : Set (o ⊔ ℓ ⊔ e) where
    field
      K r ri s q ρ : Γ₀ ⇒ C
      hyp  : ∀ {E} (k : E ⇒ Γ₀) (n : E ⇒ N) → W (K ∘ k) (c ∘ ⟨ π ∘ k , n ⟩ · (r ∘ k) ^ n) 0#
      rri  : r · ri ≈ 1#
      0≤ri : 0# ≤ ri
      qsr  : q ≈ s · ri
      0≤q  : 0# ≤ q
      q<1  : q < 1#
      tρ   : (1# - q) · ρ ≈ 1#

    L : Γ₀ ⇒ C
    L = K · ri · (ρ · ρ)

    0≤ρ : 0# ≤ ρ
    0≤ρ = <⇒≤ (inv-pos F (<⇒0<- F q<1) tρ)

  restrict : ∀ {c : Γ ×ᶜ N ⇒ C} {Γ₀} {π : Γ₀ ⇒ Γ} → Consts c π →
             (k : Δ ⇒ Γ₀) (g : Δ ⇒ Γ) → π ∘ k ≈ g → Consts c g
  restrict {Δ = Δ} {Γ₀ = Γ₀} G k g eq = record
    { K = K ∘ k ; r = r ∘ k ; ri = ri ∘ k ; s = s ∘ k ; q = q ∘ k ; ρ = ρ ∘ k
    ; hyp  = λ h n → within-resp sym-assoc
               (H.*-cong _ (refl⟩∘⟨ ⟨⟩-cong₂ (sym-assoc ○ (eq ⟩∘⟨refl)) refl) (^-cong n sym-assoc)) refl
               (hyp (k ∘ h) n)
    ; rri  = ∘eq rri
    ; 0≤ri = nonneg∘ 0≤ri k
    ; qsr  = (qsr ⟩∘⟨refl) ○ ∘-· s ri k
    ; 0≤q  = nonneg∘ 0≤q k
    ; q<1  = <-resp-≈ refl (∘-1 k) (<-stable k q<1)
    ; tρ   = H.*-congʳ Δ (⟺ (∘-− 1# q k ○ H.+-congʳ Δ (∘-1 k))) ○ ∘eq tρ
    }
    where
    open Consts G
    ∘eq : ∀ {a b : Γ₀ ⇒ C} → a · b ≈ 1# → (a ∘ k) · (b ∘ k) ≈ 1#
    ∘eq p = ⟺ (∘-· _ _ k) ○ (p ⟩∘⟨refl) ○ ∘-1 k

  -- from a radius of a reindexing c′ of c
  fromRadius : ∀ {c : Γ ×ᶜ N ⇒ C} {Γ₀} {c′ : Γ₀ ×ᶜ N ⇒ C} {r : Γ₀ ⇒ C} (π : Γ₀ ⇒ Γ) →
               (∀ {E} (k : E ⇒ Γ₀) (n : E ⇒ N) → c′ ∘ ⟨ k , n ⟩ ≈ c ∘ ⟨ π ∘ k , n ⟩) →
               IsRadius c′ r → (s : Γ₀ ⇒ C) → 0# ≤ s → s < r → Consts c π
  fromRadius {Γ₀ = Γ₀} {r = r} π ceq R s 0≤s s<r = record
    { K = bound R ; r = r ; ri = ri ; s = s ; q = s · ri ; ρ = ρ
    ; hyp  = λ k n → within-resp refl (H.*-congʳ _ (ceq k n)) refl (bounded R k n)
    ; rri  = rri
    ; 0≤ri = <⇒≤ 0<ri
    ; qsr  = refl
    ; 0≤q  = 0≤-· 0≤s (<⇒≤ 0<ri)
    ; q<1  = q<1
    ; tρ   = proj₂ ρ-inv
    }
    where
    r-inv : Σ[ y ∈ Γ₀ ⇒ C ] r · y ≈ 1#
    r-inv = inverse (#-inr (radius-pos R))
    ri : Γ₀ ⇒ C
    ri = proj₁ r-inv
    rri : r · ri ≈ 1#
    rri = proj₂ r-inv
    0<ri : 0# < ri
    0<ri = inv-pos F (radius-pos R) rri
    q<1 : s · ri < 1#
    q<1 = <-resp-≈ refl rri (·-monoʳ-< F 0<ri s<r)
    ρ-inv : Σ[ y ∈ Γ₀ ⇒ C ] (1# - s · ri) · y ≈ 1#
    ρ-inv = inverse (#-inr (<⇒0<- F q<1))
    ρ : Γ₀ ⇒ C
    ρ = proj₁ ρ-inv

  module Core {c : Γ ×ᶜ N ⇒ C} {g : Δ ⇒ Γ} (D : Consts c g) where
    open Consts D

    private
      0≤K : 0# ≤ K
      0≤K = ≤-resp-≈ F refl identityʳ (within-nonneg (hyp id ℕ.zero))

      -- the point scaled into the disc of radius q
      scale : ∀ {x : Δ ⇒ C} → W s x 0# → W q (x · ri) 0#
      scale hx = within-resp (H.*-comm _ _ _ ○ ⟺ qsr) (H.*-comm _ _ _) refl (bound-· hx (within-self 0≤ri))

      unscale : ∀ (x : Δ ⇒ C) → r · (x · ri) ≈ x
      unscale x = solve 3 (λ r x i → r :* (x :* i) := x :* (r :* i)) refl r x ri
                ○ H.*-congˡ Δ rri ○ H.*-identityʳ Δ x
        where open RS Δ

      -- rⁱ (x ri)ⁱ = xⁱ at a stage
      rescale : ∀ {E} (x : Δ ⇒ C) (h : E ⇒ Δ) (i : E ⇒ N) → (r ∘ h) ^ i · ((x · ri) ∘ h) ^ i ≈ (x ∘ h) ^ i
      rescale x h i = ⟺ (^-· (r ∘ h) ((x · ri) ∘ h) i) ○ ^-cong i (⟺ (∘-· _ _ h) ○ (unscale x ⟩∘⟨refl))

      -- Σ_{i<n} qⁱ ≤ ρ
      geo-le : ∀ (n : Δ ⇒ N) → psum (pow q) ∘ ⟨ id , n ⟩ ≤ ρ
      geo-le n = ≤-resp-≈ F (⟺ eqS) refl (sub-≤ (0≤-· 0≤ρ (pow-nonneg q 0≤q q<1 id n)))
        where
        open RS Δ
        S P : Δ ⇒ C
        S = psum (pow q) ∘ ⟨ id , n ⟩
        P = pow q ∘ ⟨ id , n ⟩
        eqS : S ≈ ρ - ρ · P
        eqS = ⟺ (H.*-congʳ Δ tρ ○ H.*-identityˡ Δ S)
            ○ solve 3 (λ Q R S → ((con (+ 1) :- Q) :* R) :* S := R :* ((con (+ 1) :- Q) :* S)) refl q ρ S
            ○ H.*-congˡ Δ (H.*-congʳ Δ (H.+-congˡ Δ (H.-‿cong Δ (⟺ identityʳ))) ○ geo-closed q id n)
            ○ solve 2 (λ R P → R :* (con (+ 1) :- P) := R :- R :* P) refl ρ P

      -- Σ_{i<n} (i + 1) qⁱ ≤ ρ²
      dgeo-le : ∀ (n : Δ ⇒ N) → psum (ι ∘ ℕ.suc π₂ · pow q) ∘ ⟨ id , n ⟩ ≤ ρ · ρ
      dgeo-le n = ≤-resp-≈ F (⟺ eq) (H.*-identityʳ Δ _) (·-monoˡ-≤ (0≤-· 0≤ρ 0≤ρ) (dgeo-bound 0≤q q<1 n))
        where
        open RS Δ
        S : Δ ⇒ C
        S = psum (ι ∘ ℕ.suc π₂ · pow q) ∘ ⟨ id , n ⟩
        eq : S ≈ (ρ · ρ) · ((1# - q) · (1# - q) · S)
        eq = ⟺ (solve 3 (λ T R S → (R :* R) :* ((T :* T) :* S) := ((T :* R) :* (T :* R)) :* S) refl (1# - q) ρ S
               ○ H.*-congʳ Δ (H.*-cong Δ tρ tρ ○ H.*-identityʳ Δ 1#) ○ H.*-identityˡ Δ S)

    -- |Σ_{i<n} cᵢ xⁱ| ≤ K ρ for |x| ≤ s
    psum-bnd : ∀ {x : Δ ⇒ C} → W s x 0# → (n : Δ ⇒ N) → W (K · ρ) (psumP c ∘ ⟨ ⟨ g , x ⟩ , n ⟩) 0#
    psum-bnd {x} hx n =
      within-mono (≤-resp-≈ F (H.*-congʳ Δ (⟺ identityʳ)) refl (·-monoˡ-≤ 0≤K (geo-le n)))
        (within-resp (psum-scale K (pow q) id n) refl refl (psum-dominate (pterm c) v ⟨ g , x ⟩ id dom n))
      where
      v : Δ ×ᶜ N ⇒ C
      v = (K ∘ π₁) · pow q
      dom : ∀ {E} (h : E ⇒ Δ) (i : E ⇒ N) → W (v ∘ ⟨ id ∘ h , i ⟩) (pterm c ∘ ⟨ ⟨ g , x ⟩ ∘ h , i ⟩) 0#
      dom {E} h i = within-resp
        (⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ (refl⟩∘⟨ identityˡ))
                                   ((refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl) ○ pow-at q h i)))
        (H.*-assoc E _ _ _ ○ H.*-congˡ E (rescale x h i)
          ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ pterm-at c (g ∘ h) (x ∘ h) i))
        refl
        (bound-· (pow-within (W∘ h (scale hx)) i) (hyp h i))

    -- |Σ_{i≤n} cᵢ xⁱ − Σ_{i≤n} cᵢ yⁱ| ≤ δ K ri ρ² for |x|, |y| ≤ s, |x − y| ≤ δ
    psum-lip : ∀ {δ x y : Δ ⇒ C} → W s x 0# → W s y 0# → W δ x y → (n : Δ ⇒ N) →
               W (δ · L) (psumP c ∘ ⟨ ⟨ g , x ⟩ , ℕ.suc n ⟩) (psumP c ∘ ⟨ ⟨ g , y ⟩ , ℕ.suc n ⟩)
    psum-lip {δ} {x} {y} hx hy hxy n =
      from within-0 (within-mono le (within-resp (psum-scale (δ · (K · ri)) t id n) eqxs refl
        (dominate xs (psum v) cs v x0 (psum-zero v) xS (psum-suc v) cd id n)))
      where
      p′ : (Γ ×ᶜ C) ×ᶜ N ⇒ C
      p′ = pterm c ∘ ⟨ π₁ , ℕ.suc π₂ ⟩
      t v : Δ ×ᶜ N ⇒ C
      t = ι ∘ ℕ.suc π₂ · pow q
      v = ((δ · (K · ri)) ∘ π₁) · t
      dif : (Γ ×ᶜ C) ×ᶜ N ⇒ C → Δ ×ᶜ N ⇒ C
      dif f = f ∘ (⟨ g , x ⟩ ⁂ id) - f ∘ (⟨ g , y ⟩ ⁂ id)
      xs cs : Δ ×ᶜ N ⇒ C
      xs = dif (psum p′)
      cs = dif p′
      ⁂-pt : ∀ {E} (f : (Γ ×ᶜ C) ×ᶜ N ⇒ C) (p : Δ ⇒ Γ ×ᶜ C) (a : E ⇒ Δ) (m : E ⇒ N) →
             (f ∘ (p ⁂ id)) ∘ ⟨ a , m ⟩ ≈ f ∘ ⟨ p ∘ a , m ⟩
      ⁂-pt f p a m = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)
      d-pt : ∀ {E} (f : (Γ ×ᶜ C) ×ᶜ N ⇒ C) (a : E ⇒ Δ) (m : E ⇒ N) →
             dif f ∘ ⟨ a , m ⟩ ≈ f ∘ ⟨ ⟨ g , x ⟩ ∘ a , m ⟩ - f ∘ ⟨ ⟨ g , y ⟩ ∘ a , m ⟩
      d-pt {E} f a m = ∘-− _ _ _ ○ H.+-cong E (⁂-pt f _ a m) (H.-‿cong E (⁂-pt f _ a m))
      x0 : ∀ {E} (a : E ⇒ Δ) → xs ∘ ⟨ a , ℕ.zero ⟩ ≈ 0#
      x0 {E} a = d-pt (psum p′) a ℕ.zero ○ H.+-cong E (psum-zero p′ _) (H.-‿cong E (psum-zero p′ _))
               ○ H.-‿inverseʳ E 0#
      xS : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → xs ∘ ⟨ a , ℕ.suc m ⟩ ≈ xs ∘ ⟨ a , m ⟩ + cs ∘ ⟨ a , m ⟩
      xS {E} a m = d-pt (psum p′) a (ℕ.suc m) ○ H.+-cong E (psum-suc p′ _ m) (H.-‿cong E (psum-suc p′ _ m))
        ○ solve 4 (λ Sx tx Sy ty → (Sx :+ tx) :- (Sy :+ ty) := (Sx :- Sy) :+ (tx :- ty)) refl
            (psum p′ ∘ ⟨ ⟨ g , x ⟩ ∘ a , m ⟩) (p′ ∘ ⟨ ⟨ g , x ⟩ ∘ a , m ⟩)
            (psum p′ ∘ ⟨ ⟨ g , y ⟩ ∘ a , m ⟩) (p′ ∘ ⟨ ⟨ g , y ⟩ ∘ a , m ⟩)
        ○ ⟺ (H.+-cong E (d-pt (psum p′) a m) (d-pt p′ a m))
        where open RS E
      p′-pt : ∀ {E} (z : Δ ⇒ C) (a : E ⇒ Δ) (m : E ⇒ N) →
              p′ ∘ ⟨ ⟨ g , z ⟩ ∘ a , m ⟩ ≈ c ∘ ⟨ g ∘ a , ℕ.suc m ⟩ · (z ∘ a) ^ ℕ.suc m
      p′-pt z a m = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (project₁ ○ ⟨⟩∘) (pullʳ project₂)) ○ pterm-at c (g ∘ a) (z ∘ a) (ℕ.suc m)
      t-pt : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → t ∘ ⟨ a , m ⟩ ≈ ι ∘ ℕ.suc m · pow q ∘ ⟨ a , m ⟩
      t-pt {E} a m = ∘-· _ _ _ ○ H.*-congʳ E (pullʳ (pullʳ project₂))
      -- |x ri − y ri| ≤ δ ri
      hw : W (δ · ri) (x · ri) (y · ri)
      hw = from within-0 (within-resp (H.*-comm Δ _ _)
             (solve 3 (λ i x y → i :* (x :- y) := x :* i :- y :* i) refl ri x y) refl
             (bound-· (to within-0 hxy) (within-self 0≤ri)))
        where open RS Δ
      cd : ∀ {E} (a : E ⇒ Δ) (m : E ⇒ N) → W (v ∘ ⟨ a , m ⟩) (cs ∘ ⟨ a , m ⟩) 0#
      cd {E} a m = within-resp eε eu refl
        (bound-· (to within-0 (pow-diff (W∘ a (scale hx)) (W∘ a (scale hy)) (within-stable a hw) m))
                 (hyp a (ℕ.suc m)))
        where
        open RS E
        c′ R Wx Wy I P : E ⇒ C
        c′ = c ∘ ⟨ g ∘ a , ℕ.suc m ⟩
        R  = (r ∘ a) ^ ℕ.suc m
        Wx = ((x · ri) ∘ a) ^ ℕ.suc m
        Wy = ((y · ri) ∘ a) ^ ℕ.suc m
        I  = ι ∘ ℕ.suc m
        P  = pow q ∘ ⟨ a , m ⟩
        eu : (c′ · R) · (Wx - Wy) ≈ cs ∘ ⟨ a , m ⟩
        eu = solve 4 (λ c R x y → (c :* R) :* (x :- y) := c :* (R :* x) :- c :* (R :* y)) refl c′ R Wx Wy
           ○ H.+-cong E (H.*-congˡ E (rescale x a (ℕ.suc m))) (H.-‿cong E (H.*-congˡ E (rescale y a (ℕ.suc m))))
           ○ ⟺ (d-pt p′ a m ○ H.+-cong E (p′-pt x a m) (H.-‿cong E (p′-pt y a m)))
        eε : K ∘ a · (I · (q ∘ a) ^ m · (δ · ri) ∘ a) ≈ v ∘ ⟨ a , m ⟩
        eε = H.*-congˡ E (H.*-cong E (H.*-congˡ E (⟺ (pow-at q a m))) (∘-· δ ri a))
           ○ solve 5 (λ k I P d i → k :* ((I :* P) :* (d :* i)) := (d :* (k :* i)) :* (I :* P)) refl
               (K ∘ a) I P (δ ∘ a) (ri ∘ a)
           ○ H.*-congʳ E (⟺ (∘-· δ (K · ri) a ○ H.*-congˡ E (∘-· K ri a)))
           ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁) (t-pt a m))
      first : ∀ (z : Δ ⇒ C) → pterm c ∘ ⟨ ⟨ g , z ⟩ , ℕ.zero ⟩ ≈ c ∘ ⟨ g , ℕ.zero ⟩
      first z = pterm-at c g z ℕ.zero ○ H.*-congˡ Δ (^-zero z) ○ H.*-identityʳ Δ _
      eqxs : xs ∘ ⟨ id , n ⟩ ≈ psumP c ∘ ⟨ ⟨ g , x ⟩ , ℕ.suc n ⟩ - psumP c ∘ ⟨ ⟨ g , y ⟩ , ℕ.suc n ⟩
      eqxs = d-pt (psum p′) id n
        ○ H.+-cong Δ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl) (H.-‿cong Δ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl))
        ○ solve 3 (λ a X Y → X :- Y := (a :+ X) :- (a :+ Y)) refl (c ∘ ⟨ g , ℕ.zero ⟩)
            (psum p′ ∘ ⟨ ⟨ g , x ⟩ , n ⟩) (psum p′ ∘ ⟨ ⟨ g , y ⟩ , n ⟩)
        ○ ⟺ (H.+-cong Δ (psum-shift (pterm c) ⟨ g , x ⟩ n ○ H.+-congʳ Δ (first x))
                        (H.-‿cong Δ (psum-shift (pterm c) ⟨ g , y ⟩ n ○ H.+-congʳ Δ (first y))))
        where open RS Δ
      le : (δ · (K · ri)) ∘ id · psum t ∘ ⟨ id , n ⟩ ≤ δ · L
      le = ≤-resp-≈ F (H.*-congʳ Δ (⟺ identityʳ)) (H.*-assoc Δ _ _ _)
             (·-monoˡ-≤ (0≤-· (within-nonneg hxy) (0≤-· 0≤K 0≤ri)) (dgeo-le n))

  -- The estimates pass to the limits of the partial sums.
  module Limit {c : Γ ×ᶜ N ⇒ C} {Γ₀} {π : Γ₀ ⇒ Γ} (G : Consts c π)
               {Δ} (k : Δ ⇒ Γ₀) (g : Δ ⇒ Γ) (eq : π ∘ k ≈ g) where
    open Consts G

    private
      At-pt : ∀ {E} (z : Δ ⇒ C) (h : E ⇒ Δ) (n : E ⇒ N) →
              At c g z ∘ ⟨ h , n ⟩ ≈ psumP c ∘ ⟨ ⟨ g ∘ h , z ∘ h ⟩ , n ⟩
      At-pt z h n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ⟨⟩∘ identityˡ)

      at : ∀ {E} (h : E ⇒ Δ) → Consts c (g ∘ h)
      at h = restrict G (k ∘ h) (g ∘ h) (sym-assoc ○ (eq ⟩∘⟨refl))

      in∘ : ∀ {E} {z : Δ ⇒ C} (h : E ⇒ Δ) → W (s ∘ k) z 0# → W (s ∘ (k ∘ h)) (z ∘ h) 0#
      in∘ h w = within-resp assoc refl refl (W∘ h w)

    lim-bnd : ∀ {x l : Δ ⇒ C} → W (s ∘ k) x 0# → Converges (At c g x) l → W ((K · ρ) ∘ k) l 0#
    lim-bnd {x} hx cx = limit-within cx (limit-const 0#) λ {E} h n →
      within-resp (⟺ (assoc ○ ∘-· K ρ (k ∘ h))) (⟺ (At-pt x h n)) (⟺ (pullʳ project₁ ○ ∘-0 h))
        (Core.psum-bnd (at h) (in∘ h hx) n)

    lim-lip : ∀ {δ x y l m : Δ ⇒ C} → W (s ∘ k) x 0# → W (s ∘ k) y 0# → W δ x y →
              Converges (At c g x) l → Converges (At c g y) m → W (δ · L ∘ k) l m
    lim-lip {δ} {x} {y} hx hy hxy cx cy = limit-within (limit-shift one′ cx) (limit-shift one′ cy) λ {E} h n →
      within-resp (eε h) (⟺ (sh-pt x h n)) (⟺ (sh-pt y h n))
        (Core.psum-lip (at h) (in∘ h hx) (in∘ h hy) (within-stable h hxy) n)
      where
      one′ : Δ ⇒ N
      one′ = ℕ.suc ℕ.zero
      one+ : ∀ {E} (h : E ⇒ Δ) (n : E ⇒ N) → one′ ∘ h ℕ.+ n ≈ ℕ.suc n
      one+ h n = ℕ.+-cong (ℕ.∘-suc ℕ.zero h ○ (refl⟩∘⟨ ℕ.∘-zero h)) refl ○ ℕ.+-comm _ _
               ○ ℕ.+-sucʳ n ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ n)
      sh-pt : ∀ {E} (z : Δ ⇒ C) (h : E ⇒ Δ) (n : E ⇒ N) →
              (At c g z ∘ ⟨ π₁ , (one′ ∘ π₁) ℕ.+ π₂ ⟩) ∘ ⟨ h , n ⟩ ≈ psumP c ∘ ⟨ ⟨ g ∘ h , z ∘ h ⟩ , ℕ.suc n ⟩
      sh-pt z h n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (pullʳ project₁) project₂))
                  ○ At-pt z h _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (one+ h n))
      eε : ∀ {E} (h : E ⇒ Δ) →
           δ ∘ h · (K ∘ (k ∘ h) · ri ∘ (k ∘ h) · (ρ ∘ (k ∘ h) · ρ ∘ (k ∘ h))) ≈ (δ · L ∘ k) ∘ h
      eε {E} h = ⟺ (∘-· δ (L ∘ k) h ○ H.*-congˡ E
                   (assoc ○ ∘-· _ _ _ ○ H.*-cong E (∘-· K ri _) (∘-· ρ ρ _)))

------------------------------------------------------------------------
-- Bounds and Lipschitz constants of the sum on |x| ≤ s

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F)
         {c : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} (R : IsRadius c r)
         (s : Γ ⇒ C) (0≤s : 0# ≤ s) (s<r : s < r) where

  private
    f : Γ ×ᶜ C ⇒ C
    f = sumOn R cc arch s 0≤s s<r

    G : Consts c id
    G = fromRadius id (λ k n → refl⟩∘⟨ ⟨⟩-cong₂ (⟺ identityˡ) refl) R s 0≤s s<r

    cl : Γ ×ᶜ C ⇒ C
    cl = clamp (- s) s

    -- the partial sums at the clamped point converge to f
    conv : ∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → Converges (At c g (cl ∘ ⟨ g , x ⟩)) (f ∘ ⟨ g , x ⟩)
    conv g x = limit-resp (pullʳ (⁂∘⁂ ○ ⁂-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ refl) identity²)) refl
                 (limit-stable ⟨ g , x ⟩ (sumOn-converges R cc arch s 0≤s s<r))

    -s≤s : - s ≤ s
    -s≤s = ≤-trans (≤-resp-≈ F refl (solve 1 (λ s → :- con (+ 0) := con (+ 0)) refl s) (neg-≤ F 0≤s)) 0≤s
      where open RS Γ

    -- the clamp lands in |x| ≤ s and is 1-Lipschitz
    clamp-in : ∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → W (s ∘ g) (cl ∘ ⟨ g , x ⟩) 0#
    clamp-in {Δ} g x = within-bounds
      (≤-resp-≈ F (∘-- s g) refl (clamp-lo {a = - s} {b = s} {g = g} {x = x}))
      (clamp-hi {a = - s} {b = s} {g = g} {x = x} -s≤s)

    clamp-lip : ∀ {Δ} (g : Δ ⇒ Γ) {δ x y : Δ ⇒ C} → W δ x y → W δ (cl ∘ ⟨ g , x ⟩) (cl ∘ ⟨ g , y ⟩)
    clamp-lip g {δ} {x} {y} hxy =
      within-resp refl (⟺ (clamp-pt {a = - s} {b = s} {g = g} {x = x}))
                       (⟺ (clamp-pt {a = - s} {b = s} {g = g} {x = y}))
        (max-within M (within-refl (within-nonneg hxy)) (min-within M (within-nonneg hxy) hxy))

  sumOn-bound : Σ[ B ∈ Γ ⇒ C ] ∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → W (B ∘ g) (f ∘ ⟨ g , x ⟩) 0#
  sumOn-bound = Consts.K G · Consts.ρ G , λ g x → Limit.lim-bnd G g g identityˡ (clamp-in g x) (conv g x)

  sumOn-lipschitz : Σ[ L ∈ Γ ⇒ C ] ∀ {Δ} (g : Δ ⇒ Γ) {δ x y : Δ ⇒ C} → W δ x y →
                    W (δ · L ∘ g) (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩)
  sumOn-lipschitz = Consts.L G , λ g {δ} {x} {y} hxy →
    Limit.lim-lip G g g identityˡ (clamp-in g x) (clamp-in g y) (clamp-lip g hxy) (conv g x) (conv g y)

  sumOn-continuous : Continuous f
  sumOn-continuous = lipschitz-cont {f = f} (proj₁ sumOn-bound ∘ π₁) (proj₁ sumOn-lipschitz ∘ π₁)
    (λ g {K} {x} _ → within-resp (⟺ (pullʳ project₁)) refl refl (proj₂ sumOn-bound g x))
    (λ {Δ} g _ _ hxy → within-resp (H.*-congˡ Δ (⟺ (pullʳ project₁))) refl refl (proj₂ sumOn-lipschitz g hxy))

------------------------------------------------------------------------
-- Entire series: on |x| ≤ K take s = 1 + K² and the radius s + 1, so the
-- bound and Lipschitz constant are morphisms of (γ, K).

module _ (cc : IsCauchyComplete F) (arch : IsArchimedean F)
         {c : Γ ×ᶜ N ⇒ C} (E : IsEntire c) where

  private
    s′ r′ : Γ ×ᶜ C ⇒ C
    s′ = 1# + π₂ · π₂
    r′ = s′ + 1#

    0≤s′ : 0# ≤ s′
    0≤s′ = 0≤-1+sq π₂

    s′<r′ : s′ < r′
    s′<r′ = <-resp-≈ (H.+-identityʳ _ s′) refl (+-monoˡ-< F s′ (0<1′ F))

    0<r′ : 0# < r′
    0<r′ = <-resp-≈ (H.+-identityʳ _ 0#) refl (+-mono-≤-< F 0≤s′ (0<1′ F))

    G : Consts c π₁
    G = fromRadius π₁ (λ k n → pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)) (E π₁ r′ 0<r′) s′ 0≤s′ s′<r′

    s′-in : ∀ {Δ} (g : Δ ⇒ Γ) {K x : Δ ⇒ C} → W K x 0# → W (s′ ∘ ⟨ g , K ⟩) x 0#
    s′-in {Δ} g {K} hx = within-mono (≤-resp-≈ F refl (⟺ s′-pt) K≤) hx
      where
      s′-pt : s′ ∘ ⟨ g , K ⟩ ≈ 1# + K · K
      s′-pt = ∘-+ _ _ _ ○ H.+-cong Δ (∘-1 _) (∘-· _ _ _ ○ H.*-cong Δ project₂ project₂)
      K≤ : K ≤ 1# + K · K
      K≤ = ≤-resp-≈ F (minus0 K) refl (Within.upper (sq-bound K))

  entireSum-continuous : Continuous (entireSum cc arch E)
  entireSum-continuous = lipschitz-cont (Consts.K G · Consts.ρ G) (Consts.L G)
    (λ g {K} {x} hx → Limit.lim-bnd G ⟨ g , K ⟩ g project₁ (s′-in g hx) (entireSum-at cc arch E g x))
    (λ g {K} {δ} {x} {y} hx hy hxy →
      Limit.lim-lip G ⟨ g , K ⟩ g project₁ (s′-in g hx) (s′-in g hy) hxy
        (entireSum-at cc arch E g x) (entireSum-at cc arch E g y))
