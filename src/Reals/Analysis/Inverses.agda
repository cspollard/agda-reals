{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Limits of inverses (Bishop–Bridges, Constructive Analysis 2.2.3).
--
-- The inverse is not a morphism of F, so the statement is extrinsic:
-- if x → l, every xₙ has the inverse yₙ (x · y ≈ 1) and l has the
-- inverse m, then y → m. With |m| ≤ K and |x − l| ≤ η, 2 K η ≤ 1:
--
--   w = x m ≥ 1/2, so 0 ≤ z = y m = m² / w ≤ 2 m² = B,
--   y − m = z (l − x), so |y − m| ≤ B η.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Reals.Analysis.Inverses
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

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-mono-<-≤; +-mono-<-<; ≤⇒0≤-; 0≤-⇒≤; neg-≤; pos-cancel; inv-pos; 0<1′)
open import Reals.Specification regular extensive pnno using (Within; mkWithin)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F
open import Reals.Analysis.Limits regular extensive pnno F
open import Reals.Analysis.Products regular extensive pnno F using (choose)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ Ξ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F

  -- the constant of the estimate
  Dᵢ : (K n η : Γ ⇒ Carrier) → Γ ⇒ Carrier
  Dᵢ K n η = ((K + K) + (n · n + n · n)) · η

  ∘-Dᵢ : ∀ {K n η : Γ ⇒ Carrier} (f : Δ ⇒ Γ) → Dᵢ K n η ∘ f ≈ Dᵢ (K ∘ f) (n ∘ f) (η ∘ f)
  ∘-Dᵢ {Δ = Δ} f = ∘-· _ _ f ○ H.*-congʳ Δ (∘-+ _ _ f ○ H.+-cong Δ (∘-+ _ _ f)
                     (∘-+ _ _ f ○ H.+-cong Δ (∘-· _ _ f) (∘-· _ _ f)))

  Dᵢ-cong : ∀ {K n n′ η : Γ ⇒ Carrier} → n ≈ n′ → Dᵢ K n η ≈ Dᵢ K n′ η
  Dᵢ-cong {Γ} p = H.*-congʳ Γ (H.+-congˡ Γ (H.+-cong Γ (H.*-cong Γ p p) (H.*-cong Γ p p)))

  -- x ≤ x + y for 0 ≤ y
  ≤-+ʳ : ∀ {x y : Γ ⇒ Carrier} → 0# ≤ y → x ≤ x + y
  ≤-+ʳ {Γ} {x} p = ≤-resp-≈ F (H.+-identityʳ Γ x) refl (+-mono-≤ F ≤-refl p)

------------------------------------------------------------------------
-- One stage

inv-step : ∀ {a b l m η ε K : Ξ ⇒ Carrier} →
           W η a l → a · b ≈ 1# → l · m ≈ 1# → W K m 0# →
           Dᵢ K m η ≤ 1# → Dᵢ K m η ≤ ε → W ε b m
inv-step {Ξ} {a} {b} {l} {m} {η} {ε} {K} wa ab lm bm D1 Dε =
  from within-0 (within-mono Bη≤ε (within-resp refl eqbm refl (bound-· wl wz)))
  where
  open RS Ξ
  B = m · m + m · m
  wl : W η (l - a) 0#
  wl = to within-0 (within-sym wa)
  0≤η : 0# ≤ η
  0≤η = within-nonneg wa
  0≤K : 0# ≤ K
  0≤K = within-nonneg bm
  0≤B : 0# ≤ B
  0≤B = ≤-resp-≈ F (H.+-identityʳ Ξ 0#) refl (+-mono-≤ F (0≤-sq m) (0≤-sq m))
  distrib : Dᵢ K m η ≈ (K + K) · η + B · η
  distrib = solve 3 (λ K m η → ((K :+ K) :+ (m :* m :+ m :* m)) :* η := (K :+ K) :* η :+ (m :* m :+ m :* m) :* η)
              refl K m η
  KKη≤1 : (K + K) · η ≤ 1#
  KKη≤1 = ≤-trans (≤-resp-≈ F refl (⟺ distrib) (≤-+ʳ (0≤-· 0≤B 0≤η))) D1
  Bη≤ε : B · η ≤ ε
  Bη≤ε = ≤-trans (≤-resp-≈ F refl (⟺ distrib)
                    (≤-resp-≈ F (H.+-identityˡ Ξ _) refl
                      (+-mono-≤ F (0≤-· (≤-resp-≈ F (H.+-identityʳ Ξ 0#) refl (+-mono-≤ F 0≤K 0≤K)) 0≤η) ≤-refl)))
                 Dε

  -- w = a m ≥ 1/2
  u = m · (l - a)
  t₁ : W (K · η) u 0#
  t₁ = bound-· wl bm
  w = a · m
  two : 1# ≤ w + w
  two = 0≤-⇒≤ F (≤-resp-≈ F (H.+-congˡ Ξ (H.+-identityʳ Ξ 0#) ○ H.+-identityʳ Ξ 0#) eqw
          (+-mono-≤ F (≤⇒0≤- F KKη≤1) (+-mono-≤ F (≤⇒0≤- F (Within.upper t₁)) (≤⇒0≤- F (Within.upper t₁)))))
    where
    eqw : (1# - (K + K) · η) + ((K · η - (u - 0#)) + (K · η - (u - 0#))) ≈ (w + w) - 1#
    eqw = solve 5 (λ K η a l m →
            (con (+ 1) :- (K :+ K) :* η) :+ ((K :* η :- (m :* (l :- a) :- con (+ 0)))
                                          :+ (K :* η :- (m :* (l :- a) :- con (+ 0))))
            := ((a :* m :+ a :* m) :- con (+ 1)) :+ ((con (+ 1) :+ con (+ 1)) :- (l :* m :+ l :* m)))
            refl K η a l m
        ○ H.+-congˡ Ξ (H.+-congˡ Ξ (H.-‿cong Ξ (H.+-cong Ξ lm lm)) ○ H.-‿inverseʳ Ξ _)
        ○ H.+-identityʳ Ξ _
  0<2 : 0# < 1# + 1#
  0<2 = <-resp-≈ (H.+-identityʳ Ξ 0#) refl (+-mono-<-< F (0<1′ F) (0<1′ F))
  0<w : 0# < w
  0<w = pos-cancel F 0<2 (<-resp-≈ refl (solve 1 (λ w → w :+ w := w :* (con (+ 1) :+ con (+ 1))) refl w)
          (<-≤-trans (0<1′ F) two))
  winv = inverse (#-inr 0<w)
  v = proj₁ winv
  wv : w · v ≈ 1#
  wv = proj₂ winv

  -- z = b m, 0 ≤ z ≤ B
  z = b · m
  zw : z · w ≈ m · m
  zw = solve 3 (λ a b m → (b :* m) :* (a :* m) := (a :* b) :* (m :* m)) refl a b m
     ○ H.*-congʳ Ξ ab ○ H.*-identityˡ Ξ _
  0≤z : 0# ≤ z
  0≤z = ≤-resp-≈ F refl eqz (0≤-· (0≤-sq m) (<⇒≤ (inv-pos F 0<w wv)))
    where
    eqz : (m · m) · v ≈ z
    eqz = H.*-congʳ Ξ (⟺ zw) ○ H.*-assoc Ξ z w v ○ H.*-congˡ Ξ wv ○ H.*-identityʳ Ξ z
  z≤B : z ≤ B
  z≤B = 0≤-⇒≤ F (≤-resp-≈ F refl eqB (0≤-· 0≤z (≤⇒0≤- F two)))
    where
    eqB : z · ((w + w) - 1#) ≈ B - z
    eqB = solve 2 (λ z w → z :* ((w :+ w) :- con (+ 1)) := (z :* w :+ z :* w) :- z) refl z w
        ○ H.+-congʳ Ξ (H.+-cong Ξ zw zw)
  wz : W B z 0#
  wz = mkWithin (≤-resp-≈ F (solve 1 (λ z → z := z :- con (+ 0)) refl z) refl z≤B)
                (≤-trans (≤-resp-≈ F (solve 1 (λ z → :- z := con (+ 0) :- z) refl z) (solve 0 (:- con (+ 0) := con (+ 0)) refl)
                           (neg-≤ F 0≤z)) 0≤B)

  -- b − m = z (l − a)
  eqbm : z · (l - a) ≈ b - m
  eqbm = solve 4 (λ a b l m → (b :* m) :* (l :- a) := b :* (l :* m) :- m :* (a :* b)) refl a b l m
       ○ H.+-cong Ξ (H.*-congˡ Ξ lm ○ H.*-identityʳ Ξ b) (H.-‿cong Ξ (H.*-congˡ Ξ ab ○ H.*-identityʳ Ξ m))

------------------------------------------------------------------------
-- Inverses

limit-⁻¹ : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} {l m : Γ ⇒ Carrier} →
           Converges x l → x · y ≈ 1# → l · m ≈ 1# → Converges y m
limit-⁻¹ {Γ} {x} {y} {l} {m} cx xy lm {Δ} g ε p =
  mapᴸ (λ k (M , t) → M , mkTail λ h j →
         inv-step (tail t h j) (inv-at x y xy _) (inv-at l m lm _) (bnd k h)
           (≤-resp-≈ F (D-at k h) ((∘-1 k ⟩∘⟨refl) ○ ∘-1 h) (≤-stable h (≤-stable k Dη≤1)))
           (≤-resp-≈ F (D-at k h) refl (≤-stable h (≤-stable k Dη≤ε))))
       (cx g η 0<η)
  where
  m′ = m ∘ g
  K B D : Δ ⇒ Carrier
  K = 1# + m′ · m′
  B = m′ · m′ + m′ · m′
  D = (K + K) + B
  0<K : 0# < K
  0<K = <-resp-≈ (H.+-identityʳ Δ 0#) refl (+-mono-<-≤ F (0<1′ F) (0≤-sq m′))
  0<D : 0# < D
  0<D = <-resp-≈ (H.+-identityʳ Δ _ ○ H.+-identityʳ Δ 0#) refl
          (+-mono-<-≤ F (+-mono-<-< F 0<K 0<K) (≤-resp-≈ F (H.+-identityʳ Δ 0#) refl (+-mono-≤ F (0≤-sq m′) (0≤-sq m′))))
  ch = choose 0<D p
  η = proj₁ ch
  0<η : 0# < η
  0<η = proj₁ (proj₂ ch)
  Dη≤ε : D · η ≤ ε
  Dη≤ε = proj₁ (proj₂ (proj₂ (proj₂ ch)))
  Dη≤1 : D · η ≤ 1#
  Dη≤1 = proj₂ (proj₂ (proj₂ (proj₂ ch)))

  inv-at : ∀ {A} (a b : A ⇒ Carrier) → a · b ≈ 1# → ∀ {E} (f : E ⇒ A) → (a ∘ f) · (b ∘ f) ≈ 1#
  inv-at a b ab f = ⟺ (∘-· a b f) ○ (ab ⟩∘⟨refl) ○ ∘-1 f

  mQ : ∀ {P E} (k : P ⇒ Δ) (h : E ⇒ P) → (m′ ∘ k) ∘ h ≈ m ∘ (g ∘ k) ∘ h
  mQ k h = assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)

  bnd : ∀ {P E} (k : P ⇒ Δ) (h : E ⇒ P) → W ((K ∘ k) ∘ h) (m ∘ (g ∘ k) ∘ h) 0#
  bnd k h = within-resp refl (mQ k h) ((∘-0 k ⟩∘⟨refl) ○ ∘-0 h) (within-stable h (within-stable k (sq-bound m′)))

  D-at : ∀ {P E} (k : P ⇒ Δ) (h : E ⇒ P) → ((D · η) ∘ k) ∘ h ≈ Dᵢ ((K ∘ k) ∘ h) (m ∘ (g ∘ k) ∘ h) ((η ∘ k) ∘ h)
  D-at k h = (∘-Dᵢ k ⟩∘⟨refl) ○ ∘-Dᵢ h ○ Dᵢ-cong (mQ k h)
