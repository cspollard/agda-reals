{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bounds in an ordered field object without min or max (M7).
--
--   squares are not negative;
--   any two elements have a common lower (upper) bound,
--     p − 1 − (p − q)² (resp. p + 1 + (p − q)²);
--   two positive elements g, h have a positive common lower bound,
--     g h / (g + h);
--   bilinear interpolation: if a < s < b and c < t < d, then s t lies
--     above every common lower bound of ac, ad, bc, bd (and below
--     every common upper bound). The weights (b − s)(d − t), … are
--     positive and sum to (b − a)(d − c).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module Categories.Object.OrderedField.Bounds
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (F : OF.OrderedField regular extensive) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField.Properties regular extensive
  using (<⇒0<-; 0<-⇒<; neg-pos; ·-#0ˡ; pos-cancel; inv-pos; +-monoˡ-<; 0<1′; dense; ·-monoʳ-<)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to)
open OF.OrderedField F
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  -- x < y from a positive element equal to y − x
  by : ∀ {x y d : Γ ⇒ Carrier} → 0# < d → d ≈ y - x → x < y
  by p eq = 0<-⇒< F (<-resp-≈ refl eq p)

  pos-+ : ∀ {a b : Γ ⇒ Carrier} → 0# < a → 0# < b → 0# < a + b
  pos-+ {Γ} {a} {b} p q = <-trans p (<-resp-≈ (H.+-identityʳ Γ a) refl (+-monoˡ-< F a q))

  -- 0 < a, 0 ≤ b ⇒ 0 < a + b
  pos-+-nonneg : ∀ {a b : Γ ⇒ Carrier} → 0# < a → 0# ≤ b → 0# < a + b
  pos-+-nonneg {Γ} {a} {b} p (mk≤ f) = <-≤-trans p (mk≤ λ {Δ} g r → f g (lt g r))
    where
    lt : ∀ {Δ} (g : Δ ⇒ Γ) → (a + b) ∘ g < a ∘ g → b ∘ g < 0# ∘ g
    lt {Δ} g r = <-resp-≈ eq (H.-‿inverseʳ Δ (a ∘ g) ○ ⟺ (∘-0 g))
                   (+-mono-< (- (a ∘ g)) (<-resp-≈ (∘-+ a b g) refl r))
      where
      open RS Δ
      eq : (a ∘ g + b ∘ g) - a ∘ g ≈ b ∘ g
      eq = solve 2 (λ x y → (x :+ y) :- x := y) refl (a ∘ g) (b ∘ g)

  0<2 : 0# {Γ} < 1# + 1#
  0<2 = pos-+ (0<1′ F) (0<1′ F)

  0<3 : 0# {Γ} < (1# + 1#) + 1#
  0<3 = pos-+ 0<2 (0<1′ F)

------------------------------------------------------------------------
-- Squares

private
  neg-sq : ∀ {y : Γ ⇒ Carrier} → y < 0# → 0# < y · y
  neg-sq {Γ} {y} l = <-resp-≈ refl (solve 1 (λ z → (:- z) :* (:- z) := z :* z) refl y)
                       (·-pos (neg-pos F l) (neg-pos F l))
    where open RS Γ

  sq-neg : ∀ {y : Γ ⇒ Carrier} → y · y < 0# → IsInitial Γ
  sq-neg {Γ} {y} p = go (to #⇔ (·-#0ˡ F (#-inl p)))
    where
    p′ : ∀ {E} (h : E ⇒ Γ) → (y ∘ h) · (y ∘ h) < 0#
    p′ h = <-resp-≈ (∘-· y y h) (∘-0 h) (<-stable h p)
    go : Σ[ c ∈ BinaryCover Γ ] (y ∘ e₁ c < 0# ∘ e₁ c × 0# ∘ e₂ c < y ∘ e₂ c) → IsInitial Γ
    go (c , l , r) = initial-glue c
      (<-asym (p′ (e₁ c)) (neg-sq (<-resp-≈ refl (∘-0 (e₁ c)) l)))
      (<-asym (p′ (e₂ c)) (·-pos r′ r′))
      where
      r′ = <-resp-≈ (∘-0 (e₂ c)) refl r

sq-nonneg : ∀ (x : Γ ⇒ Carrier) → 0# ≤ x · x
sq-nonneg x = mk≤ λ g p → sq-neg (<-resp-≈ (∘-· x x g) (∘-0 g) p)

-- 0 < 1 − d + d²: four times it is (2d − 1)² + 3.
quad-pos : ∀ (d : Γ ⇒ Carrier) → 0# < (1# - d) + d · d
quad-pos {Γ} d = pos-cancel F (·-pos 0<2 0<2) (<-resp-≈ refl eq (pos-+-nonneg 0<3 (sq-nonneg (two · d - 1#))))
  where
  open RS Γ
  two = 1# + 1#
  eq : ((1# + 1#) + 1#) + (two · d - 1#) · (two · d - 1#) ≈ ((1# - d) + d · d) · (two · two)
  eq = solve 1 (λ x → con (+ 3) :+ (con (+ 2) :* x :- con (+ 1)) :* (con (+ 2) :* x :- con (+ 1))
                 := ((con (+ 1) :- x) :+ x :* x) :* (con (+ 2) :* con (+ 2))) refl d

------------------------------------------------------------------------
-- Common bounds

lb₂ : ∀ (p q : Γ ⇒ Carrier) → Σ[ m ∈ Γ ⇒ Carrier ] (m < p × m < q)
lb₂ {Γ} p q = (p - 1#) - (p - q) · (p - q)
            , by (pos-+-nonneg (0<1′ F) (sq-nonneg (p - q)))
                 (solve 2 (λ x y → con (+ 1) :+ (x :- y) :* (x :- y)
                                 := x :- ((x :- con (+ 1)) :- (x :- y) :* (x :- y))) refl p q)
            , by (quad-pos (p - q))
                 (solve 2 (λ x y → (con (+ 1) :- (x :- y)) :+ (x :- y) :* (x :- y)
                                 := y :- ((x :- con (+ 1)) :- (x :- y) :* (x :- y))) refl p q)
  where open RS Γ

ub₂ : ∀ (p q : Γ ⇒ Carrier) → Σ[ m ∈ Γ ⇒ Carrier ] (p < m × q < m)
ub₂ {Γ} p q = (p + 1#) + (p - q) · (p - q)
            , by (pos-+-nonneg (0<1′ F) (sq-nonneg (p - q)))
                 (solve 2 (λ x y → con (+ 1) :+ (x :- y) :* (x :- y)
                                 := ((x :+ con (+ 1)) :+ (x :- y) :* (x :- y)) :- x) refl p q)
            , by (quad-pos (q - p))
                 (solve 2 (λ x y → (con (+ 1) :- (y :- x)) :+ (y :- x) :* (y :- x)
                                 := ((x :+ con (+ 1)) :+ (x :- y) :* (x :- y)) :- y) refl p q)
  where open RS Γ

-- A positive lower bound of two positives: g h / (g + h).
pos-meet : ∀ {g h : Γ ⇒ Carrier} → 0# < g → 0# < h →
           Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < g × ε < h)
pos-meet {Γ} {g} {h} 0<g 0<h = go (inverse (#-inr 0<s))
  where
  open RS Γ
  0<s = pos-+ 0<g 0<h
  go : Σ[ w ∈ Γ ⇒ Carrier ] (g + h) · w ≈ 1# →
       Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < g × ε < h)
  go (w , eq) = (g · h) · w
              , ·-pos (·-pos 0<g 0<h) 0<w
              , by (·-pos (·-pos 0<g 0<g) 0<w) (⟺ (H.+-congʳ Γ (unit g) ○ solve 3
                     (λ x y z → x :* ((x :+ y) :* z) :- (x :* y) :* z := (x :* x) :* z) refl g h w))
              , by (·-pos (·-pos 0<h 0<h) 0<w) (⟺ (H.+-congʳ Γ (unit h) ○ solve 3
                     (λ x y z → y :* ((x :+ y) :* z) :- (x :* y) :* z := (y :* y) :* z) refl g h w))
    where
    0<w = inv-pos F 0<s eq
    unit : ∀ u → u ≈ u · ((g + h) · w)
    unit u = ⟺ (H.*-congˡ Γ eq ○ H.*-identityʳ Γ u)

-- Between q and two upper bounds of it.
below₂ : ∀ {q p₁ p₂ : Γ ⇒ Carrier} → q < p₁ → q < p₂ →
         Σ[ r ∈ Γ ⇒ Carrier ] (q < r × r < p₁ × r < p₂)
below₂ {Γ} {q} {p₁} {p₂} a b = go (pos-meet (<⇒0<- F a) (<⇒0<- F b))
  where
  open RS Γ
  go : Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < p₁ - q × ε < p₂ - q) →
       Σ[ r ∈ Γ ⇒ Carrier ] (q < r × r < p₁ × r < p₂)
  go (ε , 0<ε , ε<₁ , ε<₂) =
    q + ε
    , by 0<ε (solve 2 (λ x y → y := (x :+ y) :- x) refl q ε)
    , by (<⇒0<- F ε<₁) (solve 3 (λ x y z → (z :- x) :- y := z :- (x :+ y)) refl q ε p₁)
    , by (<⇒0<- F ε<₂) (solve 3 (λ x y z → (z :- x) :- y := z :- (x :+ y)) refl q ε p₂)

-- Between two lower bounds of q and q.
above₂ : ∀ {q p₁ p₂ : Γ ⇒ Carrier} → p₁ < q → p₂ < q →
         Σ[ r ∈ Γ ⇒ Carrier ] (p₁ < r × p₂ < r × r < q)
above₂ {Γ} {q} {p₁} {p₂} a b = go (pos-meet (<⇒0<- F a) (<⇒0<- F b))
  where
  open RS Γ
  go : Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < q - p₁ × ε < q - p₂) →
       Σ[ r ∈ Γ ⇒ Carrier ] (p₁ < r × p₂ < r × r < q)
  go (ε , 0<ε , ε<₁ , ε<₂) =
    q - ε
    , by (<⇒0<- F ε<₁) (solve 3 (λ x y z → (x :- z) :- y := (x :- y) :- z) refl q ε p₁)
    , by (<⇒0<- F ε<₂) (solve 3 (λ x y z → (x :- z) :- y := (x :- y) :- z) refl q ε p₂)
    , by 0<ε (solve 2 (λ x y → y := x :- (x :- y)) refl q ε)

------------------------------------------------------------------------
-- Bilinear interpolation

module _ {a b c d s t : Γ ⇒ Carrier}
  (a<s : a < s) (s<b : s < b) (c<t : c < t) (t<d : t < d) where

  private
    0<W : 0# < (b - a) · (d - c)
    0<W = ·-pos (<⇒0<- F (<-trans a<s s<b)) (<⇒0<- F (<-trans c<t t<d))

    w₁ w₂ w₃ w₄ : Γ ⇒ Carrier
    w₁ = (b - s) · (d - t)
    w₂ = (b - s) · (t - c)
    w₃ = (s - a) · (d - t)
    w₄ = (s - a) · (t - c)

    0<w₁ : 0# < w₁
    0<w₁ = ·-pos (<⇒0<- F s<b) (<⇒0<- F t<d)
    0<w₂ : 0# < w₂
    0<w₂ = ·-pos (<⇒0<- F s<b) (<⇒0<- F c<t)
    0<w₃ : 0# < w₃
    0<w₃ = ·-pos (<⇒0<- F a<s) (<⇒0<- F t<d)
    0<w₄ : 0# < w₄
    0<w₄ = ·-pos (<⇒0<- F a<s) (<⇒0<- F c<t)

  interior-lo : ∀ {q : Γ ⇒ Carrier} →
                q < a · c → q < a · d → q < b · c → q < b · d → q < s · t
  interior-lo {q} p₁ p₂ p₃ p₄ = 0<-⇒< F (pos-cancel F 0<W (<-resp-≈ refl eq
    (pos-+ (pos-+ (·-pos 0<w₁ (<⇒0<- F p₁)) (·-pos 0<w₂ (<⇒0<- F p₂)))
           (pos-+ (·-pos 0<w₃ (<⇒0<- F p₃)) (·-pos 0<w₄ (<⇒0<- F p₄))))))
    where
    open RS Γ
    eq : (w₁ · (a · c - q) + w₂ · (a · d - q)) + (w₃ · (b · c - q) + w₄ · (b · d - q))
         ≈ (s · t - q) · ((b - a) · (d - c))
    eq = solve 7 (λ A B C D S T Q →
           (((B :- S) :* (D :- T)) :* (A :* C :- Q) :+ ((B :- S) :* (T :- C)) :* (A :* D :- Q))
           :+ (((S :- A) :* (D :- T)) :* (B :* C :- Q) :+ ((S :- A) :* (T :- C)) :* (B :* D :- Q))
           := (S :* T :- Q) :* ((B :- A) :* (D :- C))) refl a b c d s t q

  interior-hi : ∀ {q : Γ ⇒ Carrier} →
                a · c < q → a · d < q → b · c < q → b · d < q → s · t < q
  interior-hi {q} p₁ p₂ p₃ p₄ = 0<-⇒< F (pos-cancel F 0<W (<-resp-≈ refl eq
    (pos-+ (pos-+ (·-pos 0<w₁ (<⇒0<- F p₁)) (·-pos 0<w₂ (<⇒0<- F p₂)))
           (pos-+ (·-pos 0<w₃ (<⇒0<- F p₃)) (·-pos 0<w₄ (<⇒0<- F p₄))))))
    where
    open RS Γ
    eq : (w₁ · (q - a · c) + w₂ · (q - a · d)) + (w₃ · (q - b · c) + w₄ · (q - b · d))
         ≈ (q - s · t) · ((b - a) · (d - c))
    eq = solve 7 (λ A B C D S T Q →
           (((B :- S) :* (D :- T)) :* (Q :- A :* C) :+ ((B :- S) :* (T :- C)) :* (Q :- A :* D))
           :+ (((S :- A) :* (D :- T)) :* (Q :- B :* C) :+ ((S :- A) :* (T :- C)) :* (Q :- B :* D))
           := (Q :- S :* T) :* ((B :- A) :* (D :- C))) refl a b c d s t q

------------------------------------------------------------------------
-- Four bounds at once

-- Between q and four upper bounds of it.
below₄ : ∀ {q p₁ p₂ p₃ p₄ : Γ ⇒ Carrier} → q < p₁ → q < p₂ → q < p₃ → q < p₄ →
         Σ[ r ∈ Γ ⇒ Carrier ] (q < r × (r < p₁ × r < p₂) × (r < p₃ × r < p₄))
below₄ {Γ} {q} {p₁} {p₂} {p₃} {p₄} h₁ h₂ h₃ h₄ = go (below₂ h₁ h₂) (below₂ h₃ h₄)
  where
  go : Σ[ r ∈ Γ ⇒ Carrier ] (q < r × r < p₁ × r < p₂) →
       Σ[ r ∈ Γ ⇒ Carrier ] (q < r × r < p₃ × r < p₄) →
       Σ[ r ∈ Γ ⇒ Carrier ] (q < r × (r < p₁ × r < p₂) × (r < p₃ × r < p₄))
  go (r₁ , q<r₁ , r₁<p₁ , r₁<p₂) (r₂ , q<r₂ , r₂<p₃ , r₂<p₄) = go′ (below₂ q<r₁ q<r₂)
    where
    go′ : Σ[ r ∈ Γ ⇒ Carrier ] (q < r × r < r₁ × r < r₂) →
          Σ[ r ∈ Γ ⇒ Carrier ] (q < r × (r < p₁ × r < p₂) × (r < p₃ × r < p₄))
    go′ (r , q<r , r<r₁ , r<r₂) =
      r , q<r , (<-trans r<r₁ r₁<p₁ , <-trans r<r₁ r₁<p₂) , (<-trans r<r₂ r₂<p₃ , <-trans r<r₂ r₂<p₄)

-- Between four lower bounds of q and q.
above₄ : ∀ {q p₁ p₂ p₃ p₄ : Γ ⇒ Carrier} → p₁ < q → p₂ < q → p₃ < q → p₄ < q →
         Σ[ r ∈ Γ ⇒ Carrier ] (((p₁ < r × p₂ < r) × (p₃ < r × p₄ < r)) × r < q)
above₄ {Γ} {q} {p₁} {p₂} {p₃} {p₄} h₁ h₂ h₃ h₄ = go (above₂ h₁ h₂) (above₂ h₃ h₄)
  where
  go : Σ[ r ∈ Γ ⇒ Carrier ] (p₁ < r × p₂ < r × r < q) →
       Σ[ r ∈ Γ ⇒ Carrier ] (p₃ < r × p₄ < r × r < q) →
       Σ[ r ∈ Γ ⇒ Carrier ] (((p₁ < r × p₂ < r) × (p₃ < r × p₄ < r)) × r < q)
  go (r₁ , p₁<r₁ , p₂<r₁ , r₁<q) (r₂ , p₃<r₂ , p₄<r₂ , r₂<q) = go′ (above₂ r₁<q r₂<q)
    where
    go′ : Σ[ r ∈ Γ ⇒ Carrier ] (r₁ < r × r₂ < r × r < q) →
          Σ[ r ∈ Γ ⇒ Carrier ] (((p₁ < r × p₂ < r) × (p₃ < r × p₄ < r)) × r < q)
    go′ (r , r₁<r , r₂<r , r<q) =
      r , ((<-trans p₁<r₁ r₁<r , <-trans p₂<r₁ r₁<r) , (<-trans p₃<r₂ r₂<r , <-trans p₄<r₂ r₂<r)) , r<q

------------------------------------------------------------------------
-- Small steps

-- A margin δ on both sides of an interval.
margin : ∀ {q r : Γ ⇒ Carrier} → q < r → Σ[ δ ∈ Γ ⇒ Carrier ] (0# < δ × q + δ < r - δ)
margin {Γ} {q} {r} q<r = go (dense F q<r)
  where
  open RS Γ
  go : Σ[ m ∈ Γ ⇒ Carrier ] (q < m × m < r) → Σ[ δ ∈ Γ ⇒ Carrier ] (0# < δ × q + δ < r - δ)
  go (m , q<m , m<r) = go′ (pos-meet (<⇒0<- F q<m) (<⇒0<- F m<r))
    where
    go′ : Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < m - q × ε < r - m) →
          Σ[ δ ∈ Γ ⇒ Carrier ] (0# < δ × q + δ < r - δ)
    go′ (ε , 0<ε , ε<₁ , ε<₂) = ε , 0<ε , <-trans
      (by (<⇒0<- F ε<₁) (solve 3 (λ Q M E → (M :- Q) :- E := M :- (Q :+ E)) refl q m ε))
      (by (<⇒0<- F ε<₂) (solve 3 (λ R M E → (R :- M) :- E := (R :- E) :- M) refl r m ε))

-- 0 < ε < 1 with ε · M < δ.
small-step : ∀ {M δ : Γ ⇒ Carrier} → 0# < M → 0# < δ →
             Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < 1# × ε · M < δ)
small-step {Γ} {M} {δ} 0<M 0<δ = go (inverse (#-inr 0<M))
  where
  go : Σ[ w ∈ Γ ⇒ Carrier ] M · w ≈ 1# → Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < 1# × ε · M < δ)
  go (w , Mw) = go′ (pos-meet (·-pos 0<δ (inv-pos F 0<M Mw)) (0<1′ F))
    where
    cancel : (δ · w) · M ≈ δ
    cancel = H.*-assoc Γ δ w M ○ H.*-congˡ Γ (H.*-comm Γ w M ○ Mw) ○ H.*-identityʳ Γ δ
    go′ : Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < δ · w × ε < 1#) →
          Σ[ ε ∈ Γ ⇒ Carrier ] (0# < ε × ε < 1# × ε · M < δ)
    go′ (ε , 0<ε , ε<δw , ε<1) = ε , 0<ε , ε<1 , <-resp-≈ refl cancel (·-monoʳ-< F 0<M ε<δw)

-- An element squeezed between hi and lo − ε lies strictly inside (−K, K).
squeeze : ∀ {a hi lo ε K : Γ ⇒ Carrier} → a < hi → lo < a + ε → ε < 1# → hi < K → 1# - lo < K →
          0# < K - a × 0# < a + K
squeeze {Γ} {a} {hi} {lo} {ε} {K} a<hi lo<aε ε<1 hi<K 1lo<K =
    <-resp-≈ refl (solve 3 (λ A H K → (K :- H) :+ (H :- A) := K :- A) refl a hi K)
      (pos-+ (<⇒0<- F hi<K) (<⇒0<- F a<hi))
  , <-resp-≈ refl (solve 4 (λ A L E K → ((K :- (con (+ 1) :- L)) :+ ((A :+ E) :- L)) :+ (con (+ 1) :- E) := A :+ K) refl a lo ε K)
      (pos-+ (pos-+ (<⇒0<- F 1lo<K) (<⇒0<- F lo<aε)) (<⇒0<- F ε<1))
  where open RS Γ

------------------------------------------------------------------------
-- Shifting a strict bound by a small deviation

private
  lo-shift : ∀ {q p p′ e δ : Γ ⇒ Carrier} → 0# < δ + e → q + δ < p → p′ ≈ p + e → q < p′
  lo-shift {Γ} {q} {p} {p′} {e} {δ} l h eq = by (pos-+ (<⇒0<- F h) l)
    (solve 4 (λ Q P D E → (P :- (Q :+ D)) :+ (D :+ E) := (P :+ E) :- Q) refl q p δ e ○ H.+-congʳ Γ (H.sym Γ eq))
    where open RS Γ

  hi-shift : ∀ {r p p′ e δ : Γ ⇒ Carrier} → 0# < δ - e → p < r - δ → p′ ≈ p + e → p′ < r
  hi-shift {Γ} {r} {p} {p′} {e} {δ} u h eq = by (pos-+ (<⇒0<- F h) u)
    (solve 4 (λ R P D E → ((R :- D) :- P) :+ (D :- E) := R :- (P :+ E)) refl r p δ e ○ H.+-congˡ Γ (H.-‿cong Γ (H.sym Γ eq)))
    where open RS Γ

------------------------------------------------------------------------
-- The corners of a small box near a · c

module _ {Ka Kc a c ε δ : Γ ⇒ Carrier}
  (0<Ka : 0# < Ka) (0<Kc : 0# < Kc)
  (a⁺ : 0# < Ka - a) (a⁻ : 0# < a + Ka) (c⁺ : 0# < Kc - c) (c⁻ : 0# < c + Kc)
  (0<ε : 0# < ε) (ε<1 : ε < 1#) (gap : ε · ((Ka + Kc) + 1#) < δ) where

  private
    M : Γ ⇒ Carrier
    M = (Ka + Kc) + 1#
    0<g : 0# < δ - ε · M
    0<g = <⇒0<- F gap
    0<1-ε : 0# < 1# - ε
    0<1-ε = <⇒0<- F ε<1
    pε : ∀ {x} → 0# < x → 0# < x · ε
    pε p = ·-pos p 0<ε

    -- the corners as a · c plus a deviation
    dv₁ dv₂ dv₃ : Γ ⇒ Carrier
    dv₁ = a · ε
    dv₂ = ε · c
    dv₃ = (a · ε + ε · c) + ε · ε

    -- −δ < eᵢ < δ
    l₀ : 0# < δ + 0#
    l₀ = <-resp-≈ refl (solve 4 (λ A C E D → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ ((A :* E :+ C :* E) :+ E) := D :+ con (+ 0)) refl Ka Kc ε δ)
           (pos-+ 0<g (pos-+ (pos-+ (pε 0<Ka) (pε 0<Kc)) 0<ε))
      where open RS Γ
    l₁ : 0# < δ + dv₁
    l₁ = <-resp-≈ refl (solve 5 (λ A C E D X → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ (((X :+ A) :* E :+ C :* E) :+ E) := D :+ X :* E) refl Ka Kc ε δ a)
           (pos-+ 0<g (pos-+ (pos-+ (pε a⁻) (pε 0<Kc)) 0<ε))
      where open RS Γ
    l₂ : 0# < δ + dv₂
    l₂ = <-resp-≈ refl (solve 5 (λ A C E D Y → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ ((A :* E :+ (Y :+ C) :* E) :+ E) := D :+ E :* Y) refl Ka Kc ε δ c)
           (pos-+ 0<g (pos-+ (pos-+ (pε 0<Ka) (pε c⁻)) 0<ε))
      where open RS Γ
    l₃ : 0# < δ + dv₃
    l₃ = <-resp-≈ refl (solve 6 (λ A C E D X Y → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ (((X :+ A) :* E :+ (Y :+ C) :* E) :+ (E :* E :+ E))
                                      := D :+ ((X :* E :+ E :* Y) :+ E :* E)) refl Ka Kc ε δ a c)
           (pos-+ 0<g (pos-+ (pos-+ (pε a⁻) (pε c⁻)) (pos-+ (·-pos 0<ε 0<ε) 0<ε)))
      where open RS Γ
    u₀ : 0# < δ - 0#
    u₀ = <-resp-≈ refl (solve 4 (λ A C E D → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ ((A :* E :+ C :* E) :+ E) := D :- con (+ 0)) refl Ka Kc ε δ)
           (pos-+ 0<g (pos-+ (pos-+ (pε 0<Ka) (pε 0<Kc)) 0<ε))
      where open RS Γ
    u₁ : 0# < δ - dv₁
    u₁ = <-resp-≈ refl (solve 5 (λ A C E D X → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ (((A :- X) :* E :+ C :* E) :+ E) := D :- X :* E) refl Ka Kc ε δ a)
           (pos-+ 0<g (pos-+ (pos-+ (pε a⁺) (pε 0<Kc)) 0<ε))
      where open RS Γ
    u₂ : 0# < δ - dv₂
    u₂ = <-resp-≈ refl (solve 5 (λ A C E D Y → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ ((A :* E :+ (C :- Y) :* E) :+ E) := D :- E :* Y) refl Ka Kc ε δ c)
           (pos-+ 0<g (pos-+ (pos-+ (pε 0<Ka) (pε c⁺)) 0<ε))
      where open RS Γ
    u₃ : 0# < δ - dv₃
    u₃ = <-resp-≈ refl (solve 6 (λ A C E D X Y → (D :- E :* ((A :+ C) :+ con (+ 1))) :+ (((A :- X) :* E :+ (C :- Y) :* E) :+ (con (+ 1) :- E) :* E)
                                      := D :- ((X :* E :+ E :* Y) :+ E :* E)) refl Ka Kc ε δ a c)
           (pos-+ 0<g (pos-+ (pos-+ (pε a⁺) (pε c⁺)) (·-pos 0<1-ε 0<ε)))
      where open RS Γ

  -- The same at any later stage: δ, a, c, ε are moved along k.
  module _ {E} (k : E ⇒ Γ) where
    private
      open RS E
      a′ c′ ε′ δ′ : E ⇒ Carrier
      a′ = a ∘ k
      c′ = c ∘ k
      ε′ = ε ∘ k
      δ′ = δ ∘ k

      pos∘ : ∀ {x : Γ ⇒ Carrier} → 0# < x → 0# < x ∘ k
      pos∘ p = <-resp-≈ (∘-0 k) refl (<-stable k p)

      L : ∀ {x : Γ ⇒ Carrier} {x′ : E ⇒ Carrier} → 0# < δ + x → x ∘ k ≈ x′ → 0# < δ′ + x′
      L {x} p eq = <-resp-≈ refl (∘-+ δ x k ○ H.+-congˡ E eq) (pos∘ p)

      U : ∀ {x : Γ ⇒ Carrier} {x′ : E ⇒ Carrier} → 0# < δ - x → x ∘ k ≈ x′ → 0# < δ′ - x′
      U {x} p eq = <-resp-≈ refl (∘-+ δ (- x) k ○ H.+-congˡ E (∘-- x k ○ H.-‿cong E eq)) (pos∘ p)

      m₀ : 0# ∘ k ≈ 0#
      m₀ = ∘-0 k
      m₁ : dv₁ ∘ k ≈ a′ · ε′
      m₁ = ∘-· a ε k
      m₂ : dv₂ ∘ k ≈ ε′ · c′
      m₂ = ∘-· ε c k
      m₃ : dv₃ ∘ k ≈ (a′ · ε′ + ε′ · c′) + ε′ · ε′
      m₃ = ∘-+ _ _ k ○ H.+-cong E (∘-+ _ _ k ○ H.+-cong E (∘-· a ε k) (∘-· ε c k)) (∘-· ε ε k)

      j₀ : a′ · c′ ≈ a′ · c′ + 0#
      j₀ = solve 2 (λ A C → A :* C := A :* C :+ con (+ 0)) refl a′ c′
      j₁ : a′ · (c′ + ε′) ≈ a′ · c′ + a′ · ε′
      j₁ = solve 3 (λ A C X → A :* (C :+ X) := A :* C :+ A :* X) refl a′ c′ ε′
      j₂ : (a′ + ε′) · c′ ≈ a′ · c′ + ε′ · c′
      j₂ = solve 3 (λ A C X → (A :+ X) :* C := A :* C :+ X :* C) refl a′ c′ ε′
      j₃ : (a′ + ε′) · (c′ + ε′) ≈ a′ · c′ + ((a′ · ε′ + ε′ · c′) + ε′ · ε′)
      j₃ = solve 3 (λ A C X → (A :+ X) :* (C :+ X) := A :* C :+ ((A :* X :+ X :* C) :+ X :* X)) refl a′ c′ ε′

    near-lo : ∀ {q : E ⇒ Carrier} → q + δ′ < a′ · c′ →
              (q < a′ · c′ × q < a′ · (c′ + ε′)) × (q < (a′ + ε′) · c′ × q < (a′ + ε′) · (c′ + ε′))
    near-lo h = (lo-shift (L l₀ m₀) h j₀ , lo-shift (L l₁ m₁) h j₁)
              , (lo-shift (L l₂ m₂) h j₂ , lo-shift (L l₃ m₃) h j₃)

    near-hi : ∀ {r : E ⇒ Carrier} → a′ · c′ < r - δ′ →
              (a′ · c′ < r × a′ · (c′ + ε′) < r) × ((a′ + ε′) · c′ < r × (a′ + ε′) · (c′ + ε′) < r)
    near-hi h = (hi-shift (U u₀ m₀) h j₀ , hi-shift (U u₁ m₁) h j₁)
              , (hi-shift (U u₂ m₂) h j₂ , hi-shift (U u₃ m₃) h j₃)

-- A sum of positives is positive.
pos-sum : ∀ {a b : Γ ⇒ Carrier} → 0# < a → 0# < b → 0# < a + b
pos-sum = pos-+

------------------------------------------------------------------------
-- Convexity in one variable: if a < s < b then s c lies above every
-- common lower bound of a c and b c (and below every common upper
-- bound). The weights b − s and s − a are positive and sum to b − a.

module _ {a b s : Γ ⇒ Carrier} (a<s : a < s) (s<b : s < b) where

  private
    0<ba : 0# < b - a
    0<ba = <⇒0<- F (<-trans a<s s<b)

  convex-lo : ∀ {c q : Γ ⇒ Carrier} → q < a · c → q < b · c → q < s · c
  convex-lo {c} {q} p₁ p₂ = 0<-⇒< F (pos-cancel F 0<ba (<-resp-≈ refl eq
    (pos-+ (·-pos (<⇒0<- F s<b) (<⇒0<- F p₁)) (·-pos (<⇒0<- F a<s) (<⇒0<- F p₂)))))
    where
    open RS Γ
    eq : (b - s) · (a · c - q) + (s - a) · (b · c - q) ≈ (s · c - q) · (b - a)
    eq = solve 5 (λ A B S C Q →
           (B :- S) :* (A :* C :- Q) :+ (S :- A) :* (B :* C :- Q) := (S :* C :- Q) :* (B :- A))
           refl a b s c q

  convex-hi : ∀ {c q : Γ ⇒ Carrier} → a · c < q → b · c < q → s · c < q
  convex-hi {c} {q} p₁ p₂ = 0<-⇒< F (pos-cancel F 0<ba (<-resp-≈ refl eq
    (pos-+ (·-pos (<⇒0<- F s<b) (<⇒0<- F p₁)) (·-pos (<⇒0<- F a<s) (<⇒0<- F p₂)))))
    where
    open RS Γ
    eq : (b - s) · (q - a · c) + (s - a) · (q - b · c) ≈ (q - s · c) · (b - a)
    eq = solve 5 (λ A B S C Q →
           (B :- S) :* (Q :- A :* C) :+ (S :- A) :* (Q :- B :* C) := (Q :- S :* C) :* (B :- A))
           refl a b s c q

-- Strict monotonicity of + in both arguments.
add-< : ∀ {x y u v : Γ ⇒ Carrier} → x < y → u < v → x + u < y + v
add-< {Γ} {x} {y} {u} {v} p q =
  <-trans (+-monoˡ-< F x q) (<-resp-≈ (H.+-comm Γ v x) (H.+-comm Γ v y) (+-monoˡ-< F v p))
