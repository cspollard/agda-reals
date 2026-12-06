{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Limits of products (Bishop–Bridges, Constructive Analysis 2.2.3).
--
--   x y − l m = (x − l)(y − m) + l (y − m) + m (x − l)
--
-- With |l| ≤ K₁ = 1 + l², |m| ≤ K₂ = 1 + m² (no maxima needed) and
-- |x − l|, |y − m| ≤ η ≤ 1 this is at most (1 + K₁ + K₂) η, and η is
-- chosen as ε / (D + ε + D ε), D = 1 + K₁ + K₂, by the inverse of a
-- positive.
------------------------------------------------------------------------

open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Analysis.Products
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
  using (≤-resp-≈; +-mono-<-≤; 0≤-⇒≤; 0<-⇒<; pos-cancel; inv-pos; 0<1′)
open import Categories.Object.Reals.Specification regular extensive pnno using (Within; mkWithin)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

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

------------------------------------------------------------------------
-- Choosing a small η

-- For D, ε > 0 a step η ∈ (0, 1] with D η ≤ ε and D η ≤ 1.
record Small {Δ} (D ε : Δ ⇒ Carrier) : Set (o ⊔ˡ ℓ ⊔ˡ e) where
  constructor mkSmall
  field
    η    : Δ ⇒ Carrier
    0<η  : 0# < η
    η≤1  : η ≤ 1#
    Dη≤ε : D · η ≤ ε
    Dη≤1 : D · η ≤ 1#

choose : ∀ {D ε : Δ ⇒ Carrier} → 0# < D → 0# < ε → Small D ε
choose {Δ} {D} {ε} 0<D 0<ε = mkSmall η 0<η η≤1 Dη≤ε Dη≤1
  where
  open RS Δ
  -- η = ε / S
  S = (D + ε) + D · ε
  0<S : 0# < S
  0<S = <-resp-≈ (H.+-identityʳ Δ _ ○ H.+-identityʳ Δ 0#) refl
          (+-mono-<-≤ F (+-mono-<-≤ F 0<D (<⇒≤ 0<ε)) (<⇒≤ (·-pos 0<D 0<ε)))
  inv = inverse (#-inr 0<S)
  r = proj₁ inv
  Sr : S · r ≈ 1#
  Sr = proj₂ inv
  η = ε · r
  0<η : 0# < η
  0<η = ·-pos 0<ε (inv-pos F 0<S Sr)
  ηS : η · S ≈ ε
  ηS = H.*-assoc Δ ε r S ○ H.*-congˡ Δ (H.*-comm Δ r S ○ Sr) ○ H.*-identityʳ Δ ε
  -- (1 − η) S = D + D ε
  η≤1 : η ≤ 1#
  η≤1 = <⇒≤ (0<-⇒< F (pos-cancel F 0<S (<-resp-≈ refl (⟺ eq)
          (<-resp-≈ (H.+-identityʳ Δ 0#) refl (+-mono-<-≤ F 0<D (<⇒≤ (·-pos 0<D 0<ε)))))))
    where
    eq : (1# - η) · S ≈ D + D · ε
    eq = solve 4 (λ η D ε S → (con (+ 1) :- η) :* S := S :- η :* S) refl η D ε S
       ○ H.+-congˡ Δ (H.-‿cong Δ ηS)
       ○ solve 2 (λ D ε → ((D :+ ε) :+ D :* ε) :- ε := D :+ D :* ε) refl D ε
  -- (1 − D η) S = D + ε
  Dη≤1 : D · η ≤ 1#
  Dη≤1 = <⇒≤ (0<-⇒< F (pos-cancel F 0<S (<-resp-≈ refl (⟺ eq)
           (<-resp-≈ (H.+-identityʳ Δ 0#) refl (+-mono-<-≤ F 0<D (<⇒≤ 0<ε))))))
    where
    eq : (1# - D · η) · S ≈ D + ε
    eq = solve 3 (λ η D S → (con (+ 1) :- D :* η) :* S := S :- D :* (η :* S)) refl η D S
       ○ H.+-congˡ Δ (H.-‿cong Δ (H.*-congˡ Δ ηS))
       ○ solve 2 (λ D ε → ((D :+ ε) :+ D :* ε) :- D :* ε := D :+ ε) refl D ε
  -- ε − D η = η (ε + D ε)
  Dη≤ε : D · η ≤ ε
  Dη≤ε = 0≤-⇒≤ F (≤-resp-≈ F refl (⟺ eq) (<⇒≤ (·-pos 0<η
           (<-resp-≈ (H.+-identityʳ Δ 0#) refl (+-mono-<-≤ F 0<ε (<⇒≤ (·-pos 0<D 0<ε)))))))
    where
    eq : ε - D · η ≈ η · (ε + D · ε)
    eq = H.+-congʳ Δ (⟺ ηS) ○ solve 3 (λ η D ε → η :* ((D :+ ε) :+ D :* ε) :- D :* η := η :* (ε :+ D :* ε))
                                 refl η D ε

------------------------------------------------------------------------
-- One stage

prod-step : ∀ {a b l m η ε K₁ K₂ : Ξ ⇒ Carrier} →
            W η a l → W η b m → W K₁ l 0# → W K₂ m 0# → η ≤ 1# → ((1# + K₁) + K₂) · η ≤ ε →
            W ε (a · b) (l · m)
prod-step {Ξ} {a} {b} {l} {m} {η} {ε} {K₁} {K₂} wa wb bl bm η≤1 small =
  from within-0 (within-mono small (within-resp eqε eqv eq0
    (within-+ (within-+ (bound-· wb0 (within-mono η≤1 wa0)) (bound-· wb0 bl)) (bound-· wa0 bm))))
  where
  open RS Ξ
  wa0 : W η (a - l) 0#
  wa0 = to within-0 wa
  wb0 : W η (b - m) 0#
  wb0 = to within-0 wb
  eqε : (1# · η + K₁ · η) + K₂ · η ≈ ((1# + K₁) + K₂) · η
  eqε = solve 3 (λ η K₁ K₂ → (con (+ 1) :* η :+ K₁ :* η) :+ K₂ :* η := ((con (+ 1) :+ K₁) :+ K₂) :* η)
          refl η K₁ K₂
  eqv : ((a - l) · (b - m) + l · (b - m)) + m · (a - l) ≈ a · b - l · m
  eqv = solve 4 (λ a b l m → ((a :- l) :* (b :- m) :+ l :* (b :- m)) :+ m :* (a :- l) := a :* b :- l :* m)
          refl a b l m
  eq0 : (0# + 0#) + 0# ≈ 0#
  eq0 = H.+-identityʳ Ξ _ ○ H.+-identityʳ Ξ 0#

------------------------------------------------------------------------
-- Products

private
  ∘-D : ∀ {K₁ K₂ η : Γ ⇒ Carrier} (f : Δ ⇒ Γ) →
        (((1# + K₁) + K₂) · η) ∘ f ≈ ((1# + K₁ ∘ f) + K₂ ∘ f) · (η ∘ f)
  ∘-D {Δ = Δ} f = ∘-· _ _ f ○ H.*-congʳ Δ (∘-+ _ _ f ○ H.+-congʳ Δ (∘-+ _ _ f ○ H.+-congʳ Δ (∘-1 f)))

limit-· : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} {l m : Γ ⇒ Carrier} → Converges x l → Converges y m →
          Converges (x · y) (l · m)
limit-· {Γ} {x} {y} {l} {m} cx cy {Δ} g ε p =
  mapᴸ (λ k (M , t , u) → M , mkTail λ h j →
         within-resp refl (⟺ (∘-· x y _)) (⟺ (∘-· l m _))
           (prod-step (tail t h j) (tail u h j) (bnd K₁ l (sq-bound (l ∘ g)) k h)
                      (bnd K₂ m (sq-bound (m ∘ g)) k h)
                      (≤-resp-≈ F refl ((∘-1 k ⟩∘⟨refl) ○ ∘-1 h) (≤-stable h (≤-stable k η≤1)))
                      (≤-resp-≈ F ((∘-D k ⟩∘⟨refl) ○ ∘-D h) refl (≤-stable h (≤-stable k Dη≤ε)))))
       (converges-pair cx cy g η η 0<η 0<η)
  where
  K₁ K₂ D : Δ ⇒ Carrier
  K₁ = 1# + (l ∘ g) · (l ∘ g)
  K₂ = 1# + (m ∘ g) · (m ∘ g)
  D = (1# + K₁) + K₂
  0<D : 0# < D
  0<D = <-resp-≈ (H.+-identityʳ Δ _ ○ H.+-identityʳ Δ 0#) refl
          (+-mono-<-≤ F (+-mono-<-≤ F (0<1′ F) (0≤-1+sq (l ∘ g))) (0≤-1+sq (m ∘ g)))
  open Small (choose 0<D p) using (η; 0<η; η≤1; Dη≤ε)

  -- the bound on l (or m), moved to the stage of the tail
  bnd : ∀ (K : Δ ⇒ Carrier) (a : Γ ⇒ Carrier) → W K (a ∘ g) 0# → ∀ {D E} (k : D ⇒ Δ) (h : E ⇒ D) →
        W ((K ∘ k) ∘ h) (a ∘ (g ∘ k) ∘ h) 0#
  bnd K a w k h = within-resp refl (assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)) ((∘-0 k ⟩∘⟨refl) ○ ∘-0 h)
                    (within-stable h (within-stable k w))
