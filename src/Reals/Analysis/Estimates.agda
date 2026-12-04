{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Estimates for products in an ordered field object, without maxima:
-- the sign rule for ≤, squares are non-negative, 1 + a² bounds |a|,
-- and |a| ≤ η, |b| ≤ K give |b a| ≤ K η. Bounds are stated with
-- Within · · 0# (that is, |a| ≤ η).
--
-- The non-strict sign rule needs a case split: if a b < 0 then a b is
-- invertible, so a and b are apart from 0, and each sign case refutes
-- a hypothesis (Bishop–Bridges, Constructive Analysis 2.2).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Reals.Analysis.Estimates
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-mono-<-<; ≤⇒0≤-; 0≤-⇒≤; neg-pos; ·-#0ˡ; 0<1′; inv-pos)
open import Reals.Specification regular extensive pnno using (Within; mkWithin)
open import Reals.Analysis.Within regular extensive pnno F using (≤-stable)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open OF.OrderedField F
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F

  -- 0 ≤ a, moved along g
  nn∘ : ∀ {a : Γ ⇒ Carrier} (g : Δ ⇒ Γ) → 0# ≤ a → 0# ≤ a ∘ g
  nn∘ g p = ≤-resp-≈ F (∘-0 g) refl (≤-stable g p)

  refute : ∀ {a b : Γ ⇒ Carrier} → a ≤ b → b < a → IsInitial Γ
  refute {a = a} {b} (mk≤ f) p = f id (<-resp-≈ (⟺ identityʳ) (⟺ identityʳ) p)

------------------------------------------------------------------------
-- Signs

-- A product of non-negatives is not negative.
private
  neg-prod : ∀ {a b : Γ ⇒ Carrier} → 0# ≤ a → 0# ≤ b → a · b < 0# → IsInitial Γ
  neg-prod {Γ} {a} {b} pa pb p =
    let (c , l , r) = to #⇔ (·-#0ˡ F (#-inl p))
    in initial-glue c (refute (nn∘ (e₁ c) pa) (<-resp-≈ refl (∘-0 _) l)) (pos (e₂ c) (<-resp-≈ (∘-0 _) refl r))
    where
    pos : ∀ {Δ} (g : Δ ⇒ Γ) → 0# < a ∘ g → IsInitial Δ
    pos {Δ} g 0<a = go (to #⇔ (·-#0ˡ F (#-inl p′)))
      where
      p′ : (b ∘ g) · (a ∘ g) < 0#
      p′ = <-resp-≈ (∘-· a b g ○ H.*-comm Δ _ _) (∘-0 g) (<-stable g p)
      go : Σ[ c ∈ BinaryCover Δ ] ((b ∘ g) ∘ e₁ c < 0# ∘ e₁ c × 0# ∘ e₂ c < (b ∘ g) ∘ e₂ c) → IsInitial Δ
      go (c , l , r) = initial-glue c
        (refute (nn∘ (e₁ c) (nn∘ g pb)) (<-resp-≈ refl (∘-0 _) l))
        (<-asym (·-pos (<-resp-≈ (∘-0 _) refl r) (<-resp-≈ (∘-0 _) refl (<-stable (e₂ c) 0<a)))
                (<-resp-≈ (∘-· _ _ _) (∘-0 _) (<-stable (e₂ c) p′)))

0≤-· : ∀ {a b : Γ ⇒ Carrier} → 0# ≤ a → 0# ≤ b → 0# ≤ a · b
0≤-· {a = a} {b} pa pb = mk≤ λ g p →
  neg-prod (nn∘ g pa) (nn∘ g pb) (<-resp-≈ (∘-· a b g) (∘-0 g) p)

-- Multiplying by a non-negative factor preserves ≤.
·-monoʳ-≤ : ∀ {x y c : Γ ⇒ Carrier} → 0# ≤ c → x ≤ y → x · c ≤ y · c
·-monoʳ-≤ {Γ} {x} {y} {c} q p = 0≤-⇒≤ F (≤-resp-≈ F refl
  (solve 3 (λ x y c → (y :- x) :* c := y :* c :- x :* c) refl x y c) (0≤-· (≤⇒0≤- F p) q))
  where open RS Γ

·-monoˡ-≤ : ∀ {x y c : Γ ⇒ Carrier} → 0# ≤ c → x ≤ y → c · x ≤ c · y
·-monoˡ-≤ {Γ} {x} {y} {c} q p = 0≤-⇒≤ F (≤-resp-≈ F refl
  (solve 3 (λ x y c → c :* (y :- x) := c :* y :- c :* x) refl x y c) (0≤-· q (≤⇒0≤- F p)))
  where open RS Γ

-- Squares are not negative.
0≤-sq : ∀ (a : Γ ⇒ Carrier) → 0# ≤ a · a
0≤-sq {Γ} a = mk≤ λ {Δ} g p → go g (<-resp-≈ (∘-· a a g) (∘-0 g) p)
  where
  sq-neg : ∀ {Δ} (u : Δ ⇒ Carrier) → (- u) · (- u) ≈ u · u
  sq-neg {Δ} u = solve 1 (λ u → (:- u) :* (:- u) := u :* u) refl u
    where open RS Δ
  go : ∀ {Δ} (g : Δ ⇒ Γ) → (a ∘ g) · (a ∘ g) < 0# → IsInitial Δ
  go {Δ} g p′ =
    let (c , l , r) = to #⇔ (·-#0ˡ F (#-inl p′))
        n = neg-pos F (<-resp-≈ refl (∘-0 _) l)
        q = <-resp-≈ (∘-0 _) refl r
    in initial-glue c
         (<-asym (<-resp-≈ refl (sq-neg _) (·-pos n n)) (<-resp-≈ (∘-· _ _ (e₁ c)) (∘-0 _) (<-stable (e₁ c) p′)))
         (<-asym (·-pos q q) (<-resp-≈ (∘-· _ _ (e₂ c)) (∘-0 _) (<-stable (e₂ c) p′)))

-- Halving: 0 ≤ z + z gives 0 ≤ z.
0≤-half : ∀ {z : Γ ⇒ Carrier} → 0# ≤ z + z → 0# ≤ z
0≤-half {Γ} {z} (mk≤ f) = mk≤ λ {Δ} g p →
  f g (<-resp-≈ (⟺ (∘-+ z z g)) (H.+-cong Δ (∘-0 g) (∘-0 g) ○ H.+-identityʳ Δ 0# ○ ⟺ (∘-0 g))
         (+-mono-<-< F p p))

------------------------------------------------------------------------
-- Bounds

-- 0 ≤ 1 + a²
0≤-1+sq : ∀ (a : Γ ⇒ Carrier) → 0# ≤ 1# + a · a
0≤-1+sq {Γ} a = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F (<⇒≤ (0<1′ F)) (0≤-sq a))

-- |a| ≤ 1 + a²
sq-bound : ∀ (a : Γ ⇒ Carrier) → W (1# + a · a) a 0#
sq-bound {Γ} a = mkWithin
  (0≤-⇒≤ F (0≤-half (≤-resp-≈ F refl q₁ s₁)))
  (0≤-⇒≤ F (0≤-half (≤-resp-≈ F refl q₂ s₂)))
  where
  open RS Γ
  K = 1# + a · a
  pos1 : 0# ≤ K
  pos1 = 0≤-1+sq a
  s₁ : 0# ≤ (1# - a) · (1# - a) + K
  s₁ = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F (0≤-sq (1# - a)) pos1)
  q₁ : (1# - a) · (1# - a) + K ≈ (K - (a - 0#)) + (K - (a - 0#))
  q₁ = solve 1 (λ a → (con (+ 1) :- a) :* (con (+ 1) :- a) :+ (con (+ 1) :+ a :* a)
                    := ((con (+ 1) :+ a :* a) :- (a :- con (+ 0))) :+ ((con (+ 1) :+ a :* a) :- (a :- con (+ 0)))) refl a
  s₂ : 0# ≤ (1# + a) · (1# + a) + K
  s₂ = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F (0≤-sq (1# + a)) pos1)
  q₂ : (1# + a) · (1# + a) + K ≈ (K - (0# - a)) + (K - (0# - a))
  q₂ = solve 1 (λ a → (con (+ 1) :+ a) :* (con (+ 1) :+ a) :+ (con (+ 1) :+ a :* a)
                    := ((con (+ 1) :+ a :* a) :- (con (+ 0) :- a)) :+ ((con (+ 1) :+ a :* a) :- (con (+ 0) :- a))) refl a

-- |a| ≤ η and |b| ≤ K give |b a| ≤ K η:
--   2 (K η ∓ b a) = (K ∓ b)(η + a) + (K ± b)(η − a) ≥ 0.
bound-· : ∀ {η K a b : Γ ⇒ Carrier} → W η a 0# → W K b 0# → W (K · η) (b · a) 0#
bound-· {Γ} {η} {K} {a} {b} (mkWithin au al) (mkWithin bu bl) = mkWithin
  (0≤-⇒≤ F (0≤-half (≤-resp-≈ F (H.+-identityʳ Γ 0#) q₁ (+-mono-≤ F (0≤-· Kb ηa) (0≤-· K+b η-a)))))
  (0≤-⇒≤ F (0≤-half (≤-resp-≈ F (H.+-identityʳ Γ 0#) q₂ (+-mono-≤ F (0≤-· K+b ηa) (0≤-· Kb η-a)))))
  where
  open RS Γ
  -- 0 ≤ K − (b − 0), 0 ≤ K − (0 − b), and likewise for a and η
  Kb : 0# ≤ K - (b - 0#)
  Kb = ≤⇒0≤- F bu
  K+b : 0# ≤ K - (0# - b)
  K+b = ≤⇒0≤- F bl
  ηa : 0# ≤ η - (0# - a)
  ηa = ≤⇒0≤- F al
  η-a : 0# ≤ η - (a - 0#)
  η-a = ≤⇒0≤- F au
  q₁ : (K - (b - 0#)) · (η - (0# - a)) + (K - (0# - b)) · (η - (a - 0#))
       ≈ (K · η - (b · a - 0#)) + (K · η - (b · a - 0#))
  q₁ = solve 4 (λ K η a b →
         (K :- (b :- con (+ 0))) :* (η :- (con (+ 0) :- a)) :+ (K :- (con (+ 0) :- b)) :* (η :- (a :- con (+ 0)))
         := (K :* η :- (b :* a :- con (+ 0))) :+ (K :* η :- (b :* a :- con (+ 0)))) refl K η a b
  q₂ : (K - (0# - b)) · (η - (0# - a)) + (K - (b - 0#)) · (η - (a - 0#))
       ≈ (K · η - (0# - b · a)) + (K · η - (0# - b · a))
  q₂ = solve 4 (λ K η a b →
         (K :- (con (+ 0) :- b)) :* (η :- (con (+ 0) :- a)) :+ (K :- (b :- con (+ 0))) :* (η :- (a :- con (+ 0)))
         := (K :* η :- (con (+ 0) :- b :* a)) :+ (K :* η :- (con (+ 0) :- b :* a))) refl K η a b

-- A bound is not negative.
within-nonneg : ∀ {ε a b : Γ ⇒ Carrier} → W ε a b → 0# ≤ ε
within-nonneg {Γ} {ε} {a} {b} (mkWithin u l) =
  0≤-half (≤-resp-≈ F (solve 2 (λ a b → (a :- b) :+ (b :- a) := con (+ 0)) refl a b) refl (+-mono-≤ F u l))
  where open RS Γ

------------------------------------------------------------------------
-- One half

0<2 : ∀ {X} → 0# {X} < 1# + 1#
0<2 {X} = <-resp-≈ (H.+-identityʳ X 0#) refl (+-mono-<-< F (0<1′ F) (0<1′ F))

half : ∀ {X} → X ⇒ Carrier
half = proj₁ (inverse (#-inr 0<2))

two-half : ∀ {X} → (1# + 1#) · half {X} ≈ 1#
two-half = proj₂ (inverse (#-inr 0<2))

half-pos : ∀ {X} → 0# {X} < half
half-pos = inv-pos F 0<2 two-half

0≤half : ∀ {X} → 0# {X} ≤ half
0≤half = <⇒≤ half-pos

halves : ∀ {X} (ε : X ⇒ Carrier) → ε · half + ε · half ≈ ε
halves {X} ε = solve 2 (λ ε h → ε :* h :+ ε :* h := ε :* ((con (+ 1) :+ con (+ 1)) :* h)) refl ε half
             ○ H.*-congˡ X two-half ○ H.*-identityʳ X ε
  where open RS X

half-∘ : ∀ {X Y} (g : Y ⇒ X) → half ∘ g ≈ half
half-∘ {X} {Y} g =
  ⟺ (H.*-congˡ Y two-half ○ H.*-identityʳ Y (half ∘ g))
  ○ solve 2 (λ u h → u :* ((con (+ 1) :+ con (+ 1)) :* h) := ((con (+ 1) :+ con (+ 1)) :* u) :* h) refl (half ∘ g) half
  ○ H.*-congʳ Y two-u ○ H.*-identityˡ Y half
  where
  open RS Y
  two-u : (1# + 1#) · (half ∘ g) ≈ 1#
  two-u = H.*-congʳ Y (⟺ (∘-+ 1# 1# g ○ H.+-cong Y (∘-1 g) (∘-1 g))) ○ ⟺ (∘-· _ _ g)
        ○ (two-half ⟩∘⟨refl) ○ ∘-1 g

half<1 : ∀ {X} → half {X} < 1#
half<1 {X} = <-resp-≈ (H.+-identityˡ X half) (H.+-cong X (⟺ (H.*-identityˡ X half)) (⟺ (H.*-identityˡ X half)) ○ halves 1#)
               (+-mono-< half half-pos)
