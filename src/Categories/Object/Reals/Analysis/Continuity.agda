{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Continuous functions (Bishop–Bridges, Constructive Analysis 2.4):
-- uniformly continuous on bounded sets, with a modulus, and bounded on
-- bounded sets.
--
-- A function with parameters Γ is f : Γ × F ⇒ F (Γ = ⊤ for F ⇒ F). It
-- comes with two morphisms, so neither is chosen (no countable choice):
--
--   bound   β : Γ × F ⇒ F          |x| ≤ K  ⇒  |f x| ≤ β(K)
--   modulus ω : Γ × (F × F) ⇒ F    0 < ε, |x|, |y| ≤ K, |x − y| ≤ ω(K, ε)
--                                    ⇒  |f x − f y| ≤ ε,   and 0 < ω(K, ε)
--
-- (Bishop's continuous functions are bounded on compact intervals; we
-- carry the bound rather than prove it, which needs suprema.)
--
-- Here: constants, the identity, composition, sums, negation, maxima
-- (F needs maxima for the minimum of two moduli), products, and
-- inverses of functions bounded below by a positive c. Polynomials are
-- built from these (const-cont, id-cont, sum-cont, neg-cont, prod-cont).
-- Also minima, absolute values, quotients and powers (min-cont,
-- abs-cont, div-cont, pow-cont), reindexing (cont-stable), continuity
-- on [a, b] through clamping (ContinuousOn, recip-on for 1/x), and the
-- sequential characterisation one way: a continuous f carries a
-- bounded convergent sequence to a convergent one (cont-converges).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.Continuity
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
  using (≤-resp-≈; +-mono-≤; +-mono-<-<; +-mono-<-≤; inv-pos; 0<1′; ≤⇒0≤-; 0≤-⇒≤; neg-≤)
open import Categories.Object.Reals.Specification regular extensive pnno using (Within; mkWithin)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (sq-bound; bound-·; 0≤-·; 0≤-sq; half; half-∘; half-pos; halves)
open import Categories.Internal.Local regular extensive using (mapᴸ)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F using (Converges; mkTail; tail)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open import Data.Nat.Base using () renaming (ℕ to Nat; zero to nzero; suc to nsuc)
open OF.OrderedField F
open Lattice.Lattice regular extensive F M using (maxᶜ; max; minᶜ; min; min-def; ∘-min; ∘-max; min-cong; min-≤ˡ; min-≤ʳ; isMin; max-≤; ≤-maxˡ; ≤-maxʳ; max-+; max-idem; ∣_∣; max-cong; max-right; min-right)
open Lattice.IsMin isMin using (<-min)

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

------------------------------------------------------------------------
-- Points of the parameter objects

-- (g, K, ε) : Δ ⇒ Γ × (F × F)
pt : (g : Δ ⇒ Γ) (K ε : Δ ⇒ C) → Δ ⇒ Γ ×ᶜ (C ×ᶜ C)
pt g K ε = ⟨ g , ⟨ K , ε ⟩ ⟩

-- the generic K and ε
K̂ ε̂ : Γ ×ᶜ (C ×ᶜ C) ⇒ C
K̂ = π₁ ∘ π₂
ε̂ = π₂ ∘ π₂

module _ {g : Δ ⇒ Γ} {K ε : Δ ⇒ C} where
  K̂-pt : K̂ ∘ pt g K ε ≈ K
  K̂-pt = pullʳ project₂ ○ project₁

  ε̂-pt : ε̂ ∘ pt g K ε ≈ ε
  ε̂-pt = pullʳ project₂ ○ project₂

-- a modulus (or bound) moved to new arguments
rep-pt : ∀ {A X} (ω : Γ ×ᶜ (C ×ᶜ C) ⇒ C) {k ê : A ⇒ C} {q : X ⇒ A} {π : A ⇒ Γ} {g K′ ε′} →
         π ∘ q ≈ g → k ∘ q ≈ K′ → ê ∘ q ≈ ε′ → (ω ∘ ⟨ π , ⟨ k , ê ⟩ ⟩) ∘ q ≈ ω ∘ pt g K′ ε′
rep-pt ω p₀ p₁ p₂ = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ p₀ (⟨⟩∘ ○ ⟨⟩-cong₂ p₁ p₂))

rep₁-pt : ∀ {A X} (β : Γ ×ᶜ C ⇒ C) {k : A ⇒ C} {q : X ⇒ A} {π : A ⇒ Γ} {g K′} →
          π ∘ q ≈ g → k ∘ q ≈ K′ → (β ∘ ⟨ π , k ⟩) ∘ q ≈ β ∘ ⟨ g , K′ ⟩
rep₁-pt β p₀ p₁ = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ p₀ p₁)

------------------------------------------------------------------------
-- Continuity

record Continuous {Γ} (f : Γ ×ᶜ C ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
  field
    bound       : Γ ×ᶜ C ⇒ C
    modulus     : Γ ×ᶜ (C ×ᶜ C) ⇒ C
    bounded     : ∀ {Δ} (g : Δ ⇒ Γ) {K x : Δ ⇒ C} → W K x 0# → W (bound ∘ ⟨ g , K ⟩) (f ∘ ⟨ g , x ⟩) 0#
    modulus-pos : ∀ {Δ} (g : Δ ⇒ Γ) (K : Δ ⇒ C) {ε : Δ ⇒ C} → 0# < ε → 0# < modulus ∘ pt g K ε
    continuous  : ∀ {Δ} (g : Δ ⇒ Γ) {K ε x y : Δ ⇒ C} → 0# < ε → W K x 0# → W K y 0# →
                  W (modulus ∘ pt g K ε) x y → W ε (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩)

open Continuous public

------------------------------------------------------------------------
-- Constants and the identity

const-cont : ∀ (c : Γ ⇒ C) → Continuous (c ∘ π₁)
const-cont c = record
  { bound       = (1# + c · c) ∘ π₁
  ; modulus     = ε̂
  ; bounded     = λ g _ → within-resp (⟺ (pullʳ project₁)) (⟺ (pullʳ project₁)) (∘-0 g)
                            (within-stable g (sq-bound c))
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ ε̂-pt) p
  ; continuous  = λ g p _ _ _ → within-resp refl (⟺ (pullʳ project₁)) (⟺ (pullʳ project₁))
                                  (within-refl (<⇒≤ p))
  }

id-cont : Continuous {Γ} π₂
id-cont = record
  { bound       = π₂
  ; modulus     = ε̂
  ; bounded     = λ g w → within-resp (⟺ project₂) (⟺ project₂) refl w
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ ε̂-pt) p
  ; continuous  = λ g p _ _ w → within-resp ε̂-pt (⟺ project₂) (⟺ project₂) w
  }

------------------------------------------------------------------------
-- Composition: x ↦ f (h x)

comp-cont : ∀ {f h : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous h → Continuous (f ∘ ⟨ π₁ , h ⟩)
comp-cont {Γ} {f} {h} cf ch = record
  { bound       = bound cf ∘ ⟨ π₁ , bound ch ⟩
  ; modulus     = modulus ch ∘ ⟨ π₁ , ⟨ K̂ , inner ⟩ ⟩
  ; bounded     = λ g w → within-resp (⟺ (rep₁-pt (bound cf) project₁ refl)) (⟺ (ev g)) refl
                            (bounded cf g (bounded ch g w))
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ (outer g)) (modulus-pos ch g K (pos-inner g K p))
  ; continuous  = λ g p wx wy w → within-resp refl (⟺ (ev g)) (⟺ (ev g))
                    (continuous cf g p (bounded ch g wx) (bounded ch g wy)
                      (continuous ch g (pos-inner g _ p) wx wy (within-resp (outer g) refl refl w)))
  }
  where
  inner : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  inner = modulus cf ∘ ⟨ π₁ , ⟨ bound ch ∘ ⟨ π₁ , K̂ ⟩ , ε̂ ⟩ ⟩
  ω′ : ∀ {Δ} (g : Δ ⇒ Γ) (K ε : Δ ⇒ C) → Δ ⇒ C
  ω′ g K ε = modulus cf ∘ pt g (bound ch ∘ ⟨ g , K ⟩) ε
  inner-pt : ∀ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} → inner ∘ pt g K ε ≈ ω′ g K ε
  inner-pt g = rep-pt (modulus cf) project₁ (rep₁-pt (bound ch) project₁ K̂-pt) ε̂-pt
  outer : ∀ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} →
          (modulus ch ∘ ⟨ π₁ , ⟨ K̂ , inner ⟩ ⟩) ∘ pt g K ε ≈ modulus ch ∘ pt g K (ω′ g K ε)
  outer g = rep-pt (modulus ch) project₁ K̂-pt (inner-pt g)
  pos-inner : ∀ {Δ} (g : Δ ⇒ Γ) (K : Δ ⇒ C) {ε : Δ ⇒ C} → 0# < ε → 0# < ω′ g K ε
  pos-inner g K p = modulus-pos cf g _ p
  ev : ∀ {Δ} (g : Δ ⇒ Γ) {x : Δ ⇒ C} → (f ∘ ⟨ π₁ , h ⟩) ∘ ⟨ g , x ⟩ ≈ f ∘ ⟨ g , h ∘ ⟨ g , x ⟩ ⟩
  ev g = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ refl)

------------------------------------------------------------------------
-- Negation

neg-cont : ∀ {f : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous (- f)
neg-cont {Γ} {f} cf = record
  { bound       = bound cf
  ; modulus     = modulus cf
  ; bounded     = λ g w → within-resp refl (⟺ (∘-- f _)) neg0 (within-neg (bounded cf g w))
  ; modulus-pos = modulus-pos cf
  ; continuous  = λ g p wx wy w → within-resp refl (⟺ (∘-- f _)) (⟺ (∘-- f _))
                                    (within-neg (continuous cf g p wx wy w))
  }
  where
  neg0 : ∀ {Δ} → - 0# ≈ 0# {Δ}
  neg0 {Δ} = solve 0 (:- con (+ 0) := con (+ 0)) refl where open RS Δ

------------------------------------------------------------------------
-- Sums

private

  min-pos : ∀ {a b : Δ ⇒ C} → 0# < a → 0# < b → 0# < minᶜ ∘ ⟨ a , b ⟩
  min-pos p q = from <-min (p , q)


sum-cont : ∀ {f h : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous h → Continuous (f + h)
sum-cont {Γ} {f} {h} cf ch = record
  { bound       = bound cf + bound ch
  ; modulus     = minᶜ ∘ ⟨ ωf , ωh ⟩
  ; bounded     = λ g w → within-resp (⟺ (∘-+ _ _ _)) (⟺ (∘-+ f h _)) (H.+-identityʳ _ 0#)
                            (within-+ (bounded cf g w) (bounded ch g w))
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ (∘-min _ _ _ ○ min-cong (ωf-pt g) (ωh-pt g)))
                              (min-pos (modulus-pos cf g K (ε½-pos g {K} p)) (modulus-pos ch g K (ε½-pos g {K} p)))
  ; continuous  = λ g {K} {ε} p wx wy w →
      let w′ = within-resp (∘-min _ _ _ ○ min-cong (ωf-pt g) (ωh-pt g)) refl refl w
      in within-resp (halves ε) (⟺ (∘-+ f h _)) (⟺ (∘-+ f h _))
           (within-+ (continuous cf g (ε½-pos g {K} p) wx wy (within-mono (min-≤ˡ _ _) w′))
                     (continuous ch g (ε½-pos g {K} p) wx wy (within-mono (min-≤ʳ _ _) w′)))
  }
  where
  ε½ : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  ε½ = ε̂ · half
  ωf ωh : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  ωf = modulus cf ∘ ⟨ π₁ , ⟨ K̂ , ε½ ⟩ ⟩
  ωh = modulus ch ∘ ⟨ π₁ , ⟨ K̂ , ε½ ⟩ ⟩
  ε½-pt : ∀ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} → ε½ ∘ pt g K ε ≈ ε · half
  ε½-pt {Δ} g = ∘-· _ _ _ ○ H.*-cong Δ ε̂-pt (half-∘ _)
  ε½-pos : ∀ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} → 0# < ε → 0# < ε · half
  ε½-pos g p = ·-pos p half-pos
  ωf-pt : ∀ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} → ωf ∘ pt g K ε ≈ modulus cf ∘ pt g K (ε · half)
  ωf-pt g = rep-pt (modulus cf) project₁ K̂-pt (ε½-pt g)
  ωh-pt : ∀ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} → ωh ∘ pt g K ε ≈ modulus ch ∘ pt g K (ε · half)
  ωh-pt g = rep-pt (modulus ch) project₁ K̂-pt (ε½-pt g)

max-cont : ∀ {f h : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous h → Continuous (maxᶜ ∘ ⟨ f , h ⟩)
max-cont {Γ} {f} {h} cf ch = record
  { bound       = maxᶜ ∘ ⟨ bound cf , bound ch ⟩
  ; modulus     = minᶜ ∘ ⟨ modulus cf , modulus ch ⟩
  ; bounded     = λ g w → within-resp (⟺ (∘-max _ _ _)) (⟺ (∘-max _ _ _)) (max-idem 0#)
                            (max-within M (within-mono (≤-maxˡ _ _) (bounded cf g w))
                                        (within-mono (≤-maxʳ _ _) (bounded ch g w)))
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ (∘-min _ _ _)) (min-pos (modulus-pos cf g K p) (modulus-pos ch g K p))
  ; continuous  = λ g p wx wy w →
      let w′ = within-resp (∘-min _ _ _) refl refl w
      in within-resp refl (⟺ (∘-max _ _ _)) (⟺ (∘-max _ _ _))
           (max-within M (continuous cf g p wx wy (within-mono (min-≤ˡ _ _) w′))
                       (continuous ch g p wx wy (within-mono (min-≤ʳ _ _) w′)))
  }

------------------------------------------------------------------------
-- Products: f x h x − f y h y = f x (h x − h y) + h y (f x − f y),
-- with |f|, |h| ≤ 1 + β² and |x − y| ≤ ω(K, ε / S), S = 2 + β_f² + β_h².

private
  -- β ≤ 1 + β²
  ≤-1+sq : ∀ (a : Δ ⇒ C) → a ≤ 1# + a · a
  ≤-1+sq {Δ} a = ≤-resp-≈ F (H.+-congˡ Δ (H.-‿cong Δ refl) ○ solve 1 (λ a → a :- con (+ 0) := a) refl a) refl
                   (Within.upper (sq-bound a))
    where open RS Δ

  0<1+sq : ∀ (a : Δ ⇒ C) → 0# < 1# + a · a
  0<1+sq {Δ} a = <-resp-≈ (H.+-identityʳ Δ 0#) refl (+-mono-<-≤ F (0<1′ F) (0≤-sq a))

  sq∘ : ∀ {X} (a : X ⇒ C) (q : Δ ⇒ X) → (1# + a · a) ∘ q ≈ 1# + (a ∘ q) · (a ∘ q)
  sq∘ {Δ} a q = ∘-+ _ _ q ○ H.+-cong Δ (∘-1 q) (∘-· a a q)

prod-cont : ∀ {f h : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous h → Continuous (f · h)
prod-cont {Γ} {f} {h} cf ch = record
  { bound       = bound cf · bound ch
  ; modulus     = minᶜ ∘ ⟨ ωf , ωh ⟩
  ; bounded     = λ g w → within-resp (⟺ (∘-· _ _ _)) (⟺ (∘-· f h _)) refl
                            (bound-· (bounded ch g w) (bounded cf g w))
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ (∘-min _ _ _ ○ min-cong (ωf-pt g) (ωh-pt g)))
                              (min-pos (modulus-pos cf g K (εr-pos g p)) (modulus-pos ch g K (εr-pos g p)))
  ; continuous  = λ g {K} {ε} {x} {y} p wx wy w →
      let w′ = within-resp (∘-min _ _ _ ○ min-cong (ωf-pt g) (ωh-pt g)) refl refl w
          df = continuous cf g (εr-pos g p) wx wy (within-mono (min-≤ˡ _ _) w′)
          dh = continuous ch g (εr-pos g p) wx wy (within-mono (min-≤ʳ _ _) w′)
      in step g p (bnd g {K} {ε} cf wx) (bnd g {K} {ε} ch wy) df dh
  }
  where
  b̂f b̂h : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  b̂f = bound cf ∘ ⟨ π₁ , K̂ ⟩
  b̂h = bound ch ∘ ⟨ π₁ , K̂ ⟩
  S : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  S = (1# + b̂f · b̂f) + (1# + b̂h · b̂h)
  0<S : 0# < S
  0<S = <-resp-≈ (H.+-identityʳ _ 0#) refl (+-mono-<-< F (0<1+sq b̂f) (0<1+sq b̂h))
  r : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  r = proj₁ (inverse (#-inr 0<S))
  εr : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  εr = ε̂ · r
  ωf ωh : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  ωf = modulus cf ∘ ⟨ π₁ , ⟨ K̂ , εr ⟩ ⟩
  ωh = modulus ch ∘ ⟨ π₁ , ⟨ K̂ , εr ⟩ ⟩

  module _ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} where
    P = pt g K ε
    bf bh Bf Bh : Δ ⇒ C
    bf = bound cf ∘ ⟨ g , K ⟩
    bh = bound ch ∘ ⟨ g , K ⟩
    Bf = 1# + bf · bf
    Bh = 1# + bh · bh
    S-pt : S ∘ P ≈ Bf + Bh
    S-pt = ∘-+ _ _ P ○ H.+-cong Δ (sq∘ b̂f P ○ H.+-congˡ Δ (H.*-cong Δ e₀ e₀)) (sq∘ b̂h P ○ H.+-congˡ Δ (H.*-cong Δ e₁ e₁))
      where
      e₀ : b̂f ∘ P ≈ bf
      e₀ = rep₁-pt (bound cf) project₁ K̂-pt
      e₁ : b̂h ∘ P ≈ bh
      e₁ = rep₁-pt (bound ch) project₁ K̂-pt
    Sr : (Bf + Bh) · (r ∘ P) ≈ 1#
    Sr = H.*-congʳ Δ (⟺ S-pt) ○ ⟺ (∘-· S r P) ○ (proj₂ (inverse (#-inr 0<S)) ⟩∘⟨refl) ○ ∘-1 P
    εr-pt : εr ∘ P ≈ ε · (r ∘ P)
    εr-pt = ∘-· _ _ _ ○ H.*-congʳ Δ ε̂-pt
    εr-pos : 0# < ε → 0# < ε · (r ∘ P)
    εr-pos p = ·-pos p (inv-pos F (<-resp-≈ (∘-0 P) S-pt (<-stable P 0<S)) Sr)
    ωf-pt : ωf ∘ P ≈ modulus cf ∘ pt g K (ε · (r ∘ P))
    ωf-pt = rep-pt (modulus cf) project₁ K̂-pt εr-pt
    ωh-pt : ωh ∘ P ≈ modulus ch ∘ pt g K (ε · (r ∘ P))
    ωh-pt = rep-pt (modulus ch) project₁ K̂-pt εr-pt

    bnd : ∀ {φ : Γ ×ᶜ C ⇒ C} (cφ : Continuous φ) {z : Δ ⇒ C} → W K z 0# →
          W (1# + (bound cφ ∘ ⟨ g , K ⟩) · (bound cφ ∘ ⟨ g , K ⟩)) (φ ∘ ⟨ g , z ⟩) 0#
    bnd cφ w = within-mono (≤-1+sq _) (bounded cφ g w)

    step : ∀ {x y} → 0# < ε → W Bf (f ∘ ⟨ g , x ⟩) 0# → W Bh (h ∘ ⟨ g , y ⟩) 0# →
           W (ε · (r ∘ P)) (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩) → W (ε · (r ∘ P)) (h ∘ ⟨ g , x ⟩) (h ∘ ⟨ g , y ⟩) →
           W ε ((f · h) ∘ ⟨ g , x ⟩) ((f · h) ∘ ⟨ g , y ⟩)
    step {x} {y} _ wf wh df dh =
      within-resp refl (⟺ (∘-· f h _)) (⟺ (∘-· f h _))
        (from within-0 (within-resp eqε eqv (H.+-identityʳ Δ 0#)
          (within-+ (bound-· (to within-0 dh) wf) (bound-· (to within-0 df) wh))))
      where
      open RS Δ
      fx = f ∘ ⟨ g , x ⟩
      fy = f ∘ ⟨ g , y ⟩
      hx = h ∘ ⟨ g , x ⟩
      hy = h ∘ ⟨ g , y ⟩
      eqv : fx · (hx - hy) + hy · (fx - fy) ≈ fx · hx - fy · hy
      eqv = solve 4 (λ fx fy hx hy → fx :* (hx :- hy) :+ hy :* (fx :- fy) := fx :* hx :- fy :* hy) refl fx fy hx hy
      eqε : Bf · (ε · (r ∘ P)) + Bh · (ε · (r ∘ P)) ≈ ε
      eqε = solve 4 (λ Bf Bh ε r → Bf :* (ε :* r) :+ Bh :* (ε :* r) := ε :* ((Bf :+ Bh) :* r)) refl Bf Bh ε (r ∘ P)
          ○ H.*-congˡ Δ Sr ○ H.*-identityʳ Δ ε

------------------------------------------------------------------------
-- Inverses: if c ≤ f with 0 < c and f u ≈ 1, then u is continuous,
-- with |u| ≤ 1/c and |u x − u y| = |u x u y (f y − f x)| ≤ |f x − f y| / c².

private
  within-0≤ : ∀ {a B : Δ ⇒ C} → 0# ≤ a → a ≤ B → W B a 0#
  within-0≤ {Δ} {a} {B} p q = mkWithin
    (≤-resp-≈ F (solve 1 (λ a → a := a :- con (+ 0)) refl a) refl q)
    (≤-trans (≤-resp-≈ F (solve 1 (λ a → :- a := con (+ 0) :- a) refl a) (solve 0 (:- con (+ 0) := con (+ 0)) refl)
               (neg-≤ F p))
             (≤-trans p q))
    where open RS Δ

inv-cont : ∀ {f u : Γ ×ᶜ C ⇒ C} {c : Γ ⇒ C} → 0# < c →
           (∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → c ∘ g ≤ f ∘ ⟨ g , x ⟩) → f · u ≈ 1# →
           Continuous f → Continuous u
inv-cont {Γ} {f} {u} {c} 0<c c≤f fu cf = record
  { bound       = ci ∘ π₁
  ; modulus     = modulus cf ∘ ⟨ π₁ , ⟨ K̂ , ε̂ · ((c · c) ∘ π₁) ⟩ ⟩
  ; bounded     = λ g {K} {x} _ → within-resp (⟺ (pullʳ project₁)) refl refl (ub g x)
  ; modulus-pos = λ g K {ε} p → <-resp-≈ refl (⟺ (ω-pt g {K} {ε})) (modulus-pos cf g K (εc-pos g {K} {ε} p))
  ; continuous  = λ g {K} {ε} {x} {y} p wx wy w →
      step g {K} {ε} (continuous cf g (εc-pos g {K} {ε} p) wx wy (within-resp (ω-pt g {K} {ε}) refl refl w))
  }
  where
  inv = inverse (#-inr 0<c)
  ci : Γ ⇒ C
  ci = proj₁ inv

  module _ {Δ} (g : Δ ⇒ Γ) where
    cg cig : Δ ⇒ C
    cg = c ∘ g
    cig = ci ∘ g
    0<cg : 0# < cg
    0<cg = <-resp-≈ (∘-0 g) refl (<-stable g 0<c)
    cc : cg · cig ≈ 1#
    cc = ⟺ (∘-· c ci g) ○ (proj₂ inv ⟩∘⟨refl) ○ ∘-1 g
    0<cig : 0# < cig
    0<cig = inv-pos F 0<cg cc

    fu-at : ∀ (x : Δ ⇒ C) → (f ∘ ⟨ g , x ⟩) · (u ∘ ⟨ g , x ⟩) ≈ 1#
    fu-at x = ⟺ (∘-· f u _) ○ (fu ⟩∘⟨refl) ○ ∘-1 _

    -- 0 ≤ u x ≤ 1/c
    ub : ∀ (x : Δ ⇒ C) → W cig (u ∘ ⟨ g , x ⟩) 0#
    ub x = within-0≤ (<⇒≤ 0<u) u≤ci
      where
      open RS Δ
      fx = f ∘ ⟨ g , x ⟩
      ux = u ∘ ⟨ g , x ⟩
      0<u : 0# < ux
      0<u = inv-pos F (<-≤-trans 0<cg (c≤f g x)) (fu-at x)
      eq : (ux · cig) · (fx - cg) ≈ cig - ux
      eq = solve 4 (λ u ci f c → (u :* ci) :* (f :- c) := ci :* (f :* u) :- u :* (c :* ci)) refl ux cig fx cg
         ○ H.+-cong Δ (H.*-congˡ Δ (fu-at x) ○ H.*-identityʳ Δ cig) (H.-‿cong Δ (H.*-congˡ Δ cc ○ H.*-identityʳ Δ ux))
      u≤ci : ux ≤ cig
      u≤ci = 0≤-⇒≤ F (≤-resp-≈ F refl eq (0≤-· (0≤-· (<⇒≤ 0<u) (<⇒≤ 0<cig)) (≤⇒0≤- F (c≤f g x))))

    module _ {K ε : Δ ⇒ C} where
      εc : Δ ⇒ C
      εc = ε · (cg · cg)
      εc-pos : 0# < ε → 0# < εc
      εc-pos p = ·-pos p (·-pos 0<cg 0<cg)
      ω-pt : (modulus cf ∘ ⟨ π₁ , ⟨ K̂ , ε̂ · ((c · c) ∘ π₁) ⟩ ⟩) ∘ pt g K ε ≈ modulus cf ∘ pt g K εc
      ω-pt = rep-pt (modulus cf) project₁ K̂-pt
               (∘-· _ _ _ ○ H.*-cong Δ ε̂-pt (pullʳ project₁ ○ ∘-· c c g))

      step : ∀ {x y} → W εc (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩) → W ε (u ∘ ⟨ g , x ⟩) (u ∘ ⟨ g , y ⟩)
      step {x} {y} d = from within-0 (within-resp eqε eqv refl
                         (bound-· (to within-0 (within-sym d)) (bound-· (ub y) (ub x))))
        where
        open RS Δ
        fx = f ∘ ⟨ g , x ⟩
        fy = f ∘ ⟨ g , y ⟩
        ux = u ∘ ⟨ g , x ⟩
        uy = u ∘ ⟨ g , y ⟩
        eqv : (ux · uy) · (fy - fx) ≈ ux - uy
        eqv = solve 4 (λ ux uy fx fy → (ux :* uy) :* (fy :- fx) := ux :* (fy :* uy) :- uy :* (fx :* ux)) refl ux uy fx fy
            ○ H.+-cong Δ (H.*-congˡ Δ (fu-at y) ○ H.*-identityʳ Δ ux) (H.-‿cong Δ (H.*-congˡ Δ (fu-at x) ○ H.*-identityʳ Δ uy))
        eqε : (cig · cig) · εc ≈ ε
        eqε = solve 3 (λ ci c ε → (ci :* ci) :* (ε :* (c :* c)) := ε :* ((c :* ci) :* (c :* ci))) refl cig cg ε
            ○ H.*-congˡ Δ (H.*-cong Δ cc cc ○ H.*-identityʳ Δ 1#) ○ H.*-identityʳ Δ ε

------------------------------------------------------------------------
-- Polynomials, e.g. x ↦ c x² + x

poly-example : ∀ (c : Γ ⇒ C) → Continuous ((c ∘ π₁) · (π₂ · π₂) + π₂)
poly-example c = sum-cont (prod-cont (const-cont c) (prod-cont id-cont id-cont)) id-cont

------------------------------------------------------------------------
-- Lipschitz on bounded sets: if |x|, |y| ≤ K and |x − y| ≤ δ give
-- |f x − f y| ≤ δ L(K), then f is continuous, with modulus
-- ω(K, ε) = ε / (1 + L(K)²).

lipschitz-cont : ∀ {f : Γ ×ᶜ C ⇒ C} (β L : Γ ×ᶜ C ⇒ C) →
  (∀ {Δ} (g : Δ ⇒ Γ) {K x : Δ ⇒ C} → W K x 0# → W (β ∘ ⟨ g , K ⟩) (f ∘ ⟨ g , x ⟩) 0#) →
  (∀ {Δ} (g : Δ ⇒ Γ) {K δ x y : Δ ⇒ C} → W K x 0# → W K y 0# → W δ x y →
     W (δ · (L ∘ ⟨ g , K ⟩)) (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩)) →
  Continuous f
lipschitz-cont {Γ} {f} β L bnd lip = record
  { bound       = β
  ; modulus     = ε̂ · r
  ; bounded     = bnd
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ (ω-pt g)) (ωpos g p)
  ; continuous  = λ g {K} {ε} p wx wy w →
      within-mono (ωL≤ε g (ωpos g p)) (lip g wx wy (within-resp (ω-pt g) refl refl w))
  }
  where
  L̂ : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  L̂ = L ∘ ⟨ π₁ , K̂ ⟩
  S : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  S = 1# + L̂ · L̂
  0<S : 0# < S
  0<S = 0<1+sq L̂
  r : Γ ×ᶜ (C ×ᶜ C) ⇒ C
  r = proj₁ (inverse (#-inr 0<S))

  module _ {Δ} (g : Δ ⇒ Γ) {K ε : Δ ⇒ C} where
    P = pt g K ε
    Lg : Δ ⇒ C
    Lg = L ∘ ⟨ g , K ⟩
    S-pt : S ∘ P ≈ 1# + Lg · Lg
    S-pt = sq∘ L̂ P ○ H.+-congˡ Δ (H.*-cong Δ eL eL)
      where
      eL : L̂ ∘ P ≈ Lg
      eL = rep₁-pt L project₁ K̂-pt
    Sr : (1# + Lg · Lg) · (r ∘ P) ≈ 1#
    Sr = H.*-congʳ Δ (⟺ S-pt) ○ ⟺ (∘-· S r P) ○ (proj₂ (inverse (#-inr 0<S)) ⟩∘⟨refl) ○ ∘-1 P
    ω-pt : (ε̂ · r) ∘ P ≈ ε · (r ∘ P)
    ω-pt = ∘-· _ _ _ ○ H.*-congʳ Δ ε̂-pt
    ωpos : 0# < ε → 0# < ε · (r ∘ P)
    ωpos p = ·-pos p (inv-pos F (<-resp-≈ (∘-0 P) S-pt (<-stable P 0<S)) Sr)
    ωL≤ε : 0# < ε · (r ∘ P) → (ε · (r ∘ P)) · Lg ≤ ε
    ωL≤ε q = ≤-resp-≈ F refl eq
      (0≤-⇒≤ F (≤-resp-≈ F refl (dist′ (ε · (r ∘ P))) (0≤-· (<⇒≤ q) (≤⇒0≤- F (≤-1+sq Lg)))))
      where
      open RS Δ
      dist′ : ∀ ω → ω · ((1# + Lg · Lg) - Lg) ≈ ω · (1# + Lg · Lg) - ω · Lg
      dist′ ω = solve 2 (λ ω l → ω :* ((con (+ 1) :+ l :* l) :- l) := ω :* (con (+ 1) :+ l :* l) :- ω :* l) refl ω Lg
      eq : (ε · (r ∘ P)) · (1# + Lg · Lg) ≈ ε
      eq = H.*-assoc Δ _ _ _ ○ H.*-congˡ Δ (H.*-comm Δ _ _ ○ Sr) ○ H.*-identityʳ Δ ε


------------------------------------------------------------------------
-- Congruence, minima and absolute values

cont-resp : ∀ {f f′ : Γ ×ᶜ C ⇒ C} → f ≈ f′ → Continuous f → Continuous f′
cont-resp p cf = record
  { bound       = bound cf
  ; modulus     = modulus cf
  ; bounded     = λ g w → within-resp refl (p ⟩∘⟨refl) refl (bounded cf g w)
  ; modulus-pos = modulus-pos cf
  ; continuous  = λ g q wx wy w → within-resp refl (p ⟩∘⟨refl) (p ⟩∘⟨refl) (continuous cf g q wx wy w)
  }

min-cont : ∀ {f h : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous h → Continuous (minᶜ ∘ ⟨ f , h ⟩)
min-cont {f = f} {h} cf ch = cont-resp (⟺ (min-def f h)) (neg-cont (max-cont (neg-cont cf) (neg-cont ch)))

abs-cont : ∀ {f : Γ ×ᶜ C ⇒ C} → Continuous f → Continuous ∣ f ∣
abs-cont cf = max-cont cf (neg-cont cf)

------------------------------------------------------------------------
-- Reindexing, quotients and powers

-- along a change of parameters σ : Δ ⇒ Γ
cont-stable : ∀ {Δ} {f : Γ ×ᶜ C ⇒ C} (σ : Δ ⇒ Γ) → Continuous f → Continuous (f ∘ (σ ⁂ id))
cont-stable {Γ = Γ} {f = f} σ cf = record
  { bound       = bound cf ∘ (σ ⁂ id)
  ; modulus     = modulus cf ∘ (σ ⁂ id)
  ; bounded     = λ g w → within-resp (⟺ (re _)) (⟺ (re _)) refl (bounded cf (σ ∘ g) w)
  ; modulus-pos = λ g K p → <-resp-≈ refl (⟺ (re _)) (modulus-pos cf (σ ∘ g) K p)
  ; continuous  = λ g p wx wy w →
      within-resp refl (⟺ (re _)) (⟺ (re _)) (continuous cf (σ ∘ g) p wx wy (within-resp (re _) refl refl w))
  }
  where
  re : ∀ {X D} (h : Γ ×ᶜ X ⇒ C) {g : D ⇒ _} {y : D ⇒ X} → (h ∘ (σ ⁂ id)) ∘ ⟨ g , y ⟩ ≈ h ∘ ⟨ σ ∘ g , y ⟩
  re h = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

-- f / h for h bounded below by a positive c, with h · u ≈ 1
div-cont : ∀ {f h u : Γ ×ᶜ C ⇒ C} {c : Γ ⇒ C} → 0# < c →
           (∀ {Δ} (g : Δ ⇒ Γ) (x : Δ ⇒ C) → c ∘ g ≤ h ∘ ⟨ g , x ⟩) → h · u ≈ 1# →
           Continuous f → Continuous h → Continuous (f · u)
div-cont {c} 0<c c≤h hu cf ch = prod-cont cf (inv-cont 0<c c≤h hu ch)

-- f ⁿ, for a fixed (external) n
pow : Γ ×ᶜ C ⇒ C → Nat → Γ ×ᶜ C ⇒ C
pow f nzero    = 1#
pow f (nsuc n) = f · pow f n

pow-cont : ∀ {f : Γ ×ᶜ C ⇒ C} (n : Nat) → Continuous f → Continuous (pow f n)
pow-cont nzero    cf = cont-resp (∘-1 π₁) (const-cont 1#)
pow-cont (nsuc n) cf = prod-cont cf (pow-cont n cf)

------------------------------------------------------------------------
-- Closed intervals. Clamping to [a, b], x ↦ max a (min b x), is
-- continuous and the identity on [a, b]. A function continuous on
-- [a, b] is represented by its composite with the clamp
-- (ContinuousOn): that is continuous everywhere, so approx-ivt and
-- approx-evt apply to it, and it agrees with f on [a, b] (on-pt). For
-- example 1/x on [a, b] for 0 < a (recip-on).

clamp : (a b : Γ ⇒ C) → Γ ×ᶜ C ⇒ C
clamp a b = max (a ∘ π₁) (min (b ∘ π₁) π₂)

clamp-cont : ∀ (a b : Γ ⇒ C) → Continuous (clamp a b)
clamp-cont a b = max-cont (const-cont a) (min-cont (const-cont b) id-cont)

module _ {a b : Γ ⇒ C} {Δ} {g : Δ ⇒ Γ} {x : Δ ⇒ C} where
  clamp-pt : clamp a b ∘ ⟨ g , x ⟩ ≈ max (a ∘ g) (min (b ∘ g) x)
  clamp-pt = ∘-max _ _ _ ○ max-cong (pullʳ project₁) (∘-min _ _ _ ○ min-cong (pullʳ project₁) project₂)

  clamp-id : a ∘ g ≤ x → x ≤ b ∘ g → clamp a b ∘ ⟨ g , x ⟩ ≈ x
  clamp-id a≤x x≤b = clamp-pt ○ max-cong refl (min-right x≤b) ○ max-right a≤x

  clamp-lo : a ∘ g ≤ clamp a b ∘ ⟨ g , x ⟩
  clamp-lo = ≤-resp-≈ F refl (⟺ clamp-pt) (≤-maxˡ _ _)

  clamp-hi : a ≤ b → clamp a b ∘ ⟨ g , x ⟩ ≤ b ∘ g
  clamp-hi a≤b = ≤-resp-≈ F (⟺ clamp-pt) refl (from max-≤ (≤-stable g a≤b , min-≤ˡ _ _))

ContinuousOn : (a b : Γ ⇒ C) (f : Γ ×ᶜ C ⇒ C) → Set (o ⊔ ℓ ⊔ e)
ContinuousOn a b f = Continuous (f ∘ ⟨ π₁ , clamp a b ⟩)

on-pt : ∀ {a b : Γ ⇒ C} {f : Γ ×ᶜ C ⇒ C} {Δ} {g : Δ ⇒ Γ} {x : Δ ⇒ C} → a ∘ g ≤ x → x ≤ b ∘ g →
        (f ∘ ⟨ π₁ , clamp a b ⟩) ∘ ⟨ g , x ⟩ ≈ f ∘ ⟨ g , x ⟩
on-pt a≤x x≤b = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (clamp-id a≤x x≤b))

cont⇒on : ∀ {f : Γ ×ᶜ C ⇒ C} (a b : Γ ⇒ C) → Continuous f → ContinuousOn a b f
cont⇒on a b cf = comp-cont cf (clamp-cont a b)

-- 1/x on [a, b], 0 < a: an inverse u of the clamp, continuous; on
-- [a, b], x · u x ≈ 1.
recip-on : ∀ {a : Γ ⇒ C} (b : Γ ⇒ C) → 0# < a →
           Σ[ u ∈ Γ ×ᶜ C ⇒ C ] (clamp a b · u ≈ 1# × Continuous u)
recip-on {a = a} b 0<a = proj₁ inv , proj₂ inv , inv-cont 0<a (λ g x → clamp-lo) (proj₂ inv) (clamp-cont a b)
  where
  inv = inverse (#-inr (<-≤-trans (<-resp-≈ (∘-0 π₁) refl (<-stable π₁ 0<a)) (≤-maxˡ (a ∘ π₁) _)))

------------------------------------------------------------------------
-- Continuous functions preserve limits

-- For a sequence and its limit bounded by K.
cont-converges : ∀ {f : Γ ×ᶜ C ⇒ C} {x : Γ ×ᶜ N ⇒ C} {l K : Γ ⇒ C} → Continuous f →
                 (∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (K ∘ g) (x ∘ ⟨ g , n ⟩) 0#) → W K l 0# →
                 Converges x l → Converges (f ∘ ⟨ π₁ , x ⟩) (f ∘ ⟨ id , l ⟩)
cont-converges {Γ} {f} {x} {l} {K} cf bx bl cx {Δ} g ε p =
  mapᴸ (λ k (M , t) → M , mkTail λ h j →
         within-resp refl (⟺ (ev-x _ _)) (⟺ (ev-l _))
           (continuous cf ((g ∘ k) ∘ h) (pos∘ k h)
             (bx ((g ∘ k) ∘ h) (M ∘ h ℕ.+ j))
             (within-resp refl refl (∘-0 _) (within-stable ((g ∘ k) ∘ h) bl))
             (within-resp (ω-at k h) refl refl (tail t h j))))
       (cx g ω (modulus-pos cf g (K ∘ g) p))
  where
  ω : Δ ⇒ C
  ω = modulus cf ∘ pt g (K ∘ g) ε
  pos∘ : ∀ {E D} (k : E ⇒ Δ) (h : D ⇒ E) → 0# < (ε ∘ k) ∘ h
  pos∘ k h = <-resp-≈ (∘-0 h) refl (<-stable h (<-resp-≈ (∘-0 k) refl (<-stable k p)))
  ω-at : ∀ {E D} (k : E ⇒ Δ) (h : D ⇒ E) →
         (ω ∘ k) ∘ h ≈ modulus cf ∘ pt ((g ∘ k) ∘ h) (K ∘ (g ∘ k) ∘ h) ((ε ∘ k) ∘ h)
  ω-at k h = assoc ○ assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ sym-assoc
               (⟨⟩∘ ○ ⟨⟩-cong₂ (assoc ○ (refl⟩∘⟨ sym-assoc)) sym-assoc)))
  ev-x : ∀ {D} (G : D ⇒ Γ) (n : D ⇒ N) → (f ∘ ⟨ π₁ , x ⟩) ∘ ⟨ G , n ⟩ ≈ f ∘ ⟨ G , x ∘ ⟨ G , n ⟩ ⟩
  ev-x G n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ refl)
  ev-l : ∀ {D} (G : D ⇒ Γ) → (f ∘ ⟨ id , l ⟩) ∘ G ≈ f ∘ ⟨ G , l ∘ G ⟩
  ev-l G = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ refl)
