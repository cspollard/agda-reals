{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Closeness in an ordered field object: Within ε a b is |a − b| ≤ ε,
-- stated as the two inequalities a − b ≤ ε and b − a ≤ ε, so that it
-- needs no maxima. When F has maxima it is dist a b ≤ ε (within⇔dist).
--
-- The laws of a metric (Bishop–Bridges, Constructive Analysis ch. 2):
-- symmetry, the triangle inequality, monotonicity in ε, stability
-- along stages and descent along covers, and the separation law: two
-- points within every positive ε of each other are equal (within-all).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Analysis.Within
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; <⇒0<-; dense; neg-≤; inv-pos; ≤-split)
import Categories.Object.OrderedField.Lattice regular extensive F as Lattice
open import Categories.Object.Reals.Specification regular extensive pnno using (Within; mkWithin)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open OF regular extensive using (cartesian)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open OF.OrderedField F
open Cover using (Γ′; cover)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open Cocartesian (Extensive.cocartesian extensive) using (i₁; i₂) renaming (_+_ to _⊕_)

private
  variable
    Γ Δ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module HP (Γ : Obj) = RingProperties (CommutativeRingᴬ.ring (homRing Γ))
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F


------------------------------------------------------------------------
-- The naturals in F and the reciprocals 1/(n+1), as in Specification

ι : N ⇒ Carrier
ι = fromℕᴿ commutativeRing

1/[1+_] 2/[1+_] : Γ ⇒ N → Γ ⇒ Carrier
1/[1+ n ] = Spec.1/[1+_] F n
2/[1+ n ] = 1/[1+ n ] + 1/[1+ n ]

inv-at : ∀ (n : Γ ⇒ N) → (ι ∘ ℕ.suc n) · 1/[1+ n ] ≈ 1#
inv-at {Γ} n = H.*-congʳ Γ sym-assoc ○ ⟺ (∘-· (ι ∘ ℕ.s) (proj₁ (Spec.positivesInvertible F)) n)
             ○ (proj₂ (Spec.positivesInvertible F) ⟩∘⟨refl) ○ ∘-1 n

r-pos : ∀ (n : Γ ⇒ N) → 0# < 1/[1+ n ]
r-pos n = inv-pos F (Spec.fromℕ-suc-pos F n) (inv-at n)

------------------------------------------------------------------------
-- ≤ along stages and covers

≤-stable : ∀ {x y : Γ ⇒ Carrier} (h : Δ ⇒ Γ) → x ≤ y → x ∘ h ≤ y ∘ h
≤-stable h (mk≤ r) = mk≤ λ g p → r (h ∘ g) (<-resp-≈ assoc assoc p)

≤-local : ∀ {x y : Γ ⇒ Carrier} (c : Cover Γ) → x ∘ cover c ≤ y ∘ cover c → x ≤ y
≤-local {Γ} {x} {y} c (mk≤ r) = mk≤ λ {Δ} g p →
  let pulled d k eq = pullback-cover c g
  in initial-local d (r k (<-resp-≈ (pull {d = d} eq y) (pull {d = d} eq x) (<-stable (cover d) p)))
  where
  pull : ∀ {Δ} {g : Δ ⇒ Γ} {d : Cover Δ} {k : Γ′ d ⇒ Γ′ c} →
         g ∘ cover d ≈ cover c ∘ k → ∀ (z : Γ ⇒ Carrier) → (z ∘ g) ∘ cover d ≈ (z ∘ cover c) ∘ k
  pull eq z = assoc ○ (refl⟩∘⟨ eq) ○ sym-assoc

------------------------------------------------------------------------
-- The laws

-- Within glues over a coproduct of stages (≤-split).
within-split : ∀ {A B} {ε a b : A ⊕ B ⇒ Carrier} →
               W (ε ∘ i₁) (a ∘ i₁) (b ∘ i₁) → W (ε ∘ i₂) (a ∘ i₂) (b ∘ i₂) → W ε a b
within-split {ε = ε} {a} {b} (mkWithin u₁ l₁) (mkWithin u₂ l₂) = mkWithin
  (≤-split F (≤-resp-≈ F (⟺ (∘-− a b i₁)) refl u₁) (≤-resp-≈ F (⟺ (∘-− a b i₂)) refl u₂))
  (≤-split F (≤-resp-≈ F (⟺ (∘-− b a i₁)) refl l₁) (≤-resp-≈ F (⟺ (∘-− b a i₂)) refl l₂))

module _ {Γ} {ε a b : Γ ⇒ Carrier} where

  within-sym : W ε a b → W ε b a
  within-sym (mkWithin u l) = mkWithin l u

  within-resp : ∀ {ε′ a′ b′} → ε ≈ ε′ → a ≈ a′ → b ≈ b′ → W ε a b → W ε′ a′ b′
  within-resp p q r (mkWithin u l) = mkWithin
    (≤-resp-≈ F (H.+-cong Γ q (H.-‿cong Γ r)) p u)
    (≤-resp-≈ F (H.+-cong Γ r (H.-‿cong Γ q)) p l)

  within-stable : (h : Δ ⇒ Γ) → W ε a b → W (ε ∘ h) (a ∘ h) (b ∘ h)
  within-stable h (mkWithin u l) = mkWithin
    (≤-resp-≈ F (∘-− a b h) refl (≤-stable h u))
    (≤-resp-≈ F (∘-− b a h) refl (≤-stable h l))

  within-local : {c : Cover Γ} → W (ε ∘ cover c) (a ∘ cover c) (b ∘ cover c) → W ε a b
  within-local {c} (mkWithin u l) = mkWithin
    (≤-local c (≤-resp-≈ F (⟺ (∘-− a b (cover c))) refl u))
    (≤-local c (≤-resp-≈ F (⟺ (∘-− b a (cover c))) refl l))

  within-mono : ∀ {δ} → ε ≤ δ → W ε a b → W δ a b
  within-mono p (mkWithin u l) = mkWithin (≤-trans u p) (≤-trans l p)

  within-neg : W ε a b → W ε (- a) (- b)
  within-neg (mkWithin u l) = mkWithin
    (≤-resp-≈ F (solve 2 (λ a b → b :- a := :- a :- :- b) refl a b) refl l)
    (≤-resp-≈ F (solve 2 (λ a b → a :- b := :- b :- :- a) refl a b) refl u)
    where open RS Γ

within-refl : ∀ {ε a : Γ ⇒ Carrier} → 0# ≤ ε → W ε a a
within-refl {Γ} {a = a} p = mkWithin (≤-resp-≈ F (⟺ (H.-‿inverseʳ Γ a)) refl p)
                                     (≤-resp-≈ F (⟺ (H.-‿inverseʳ Γ a)) refl p)

within-trans : ∀ {ε δ a b c : Γ ⇒ Carrier} → W ε a b → W δ b c → W (ε + δ) a c
within-trans {Γ} {a = a} {b} {c} (mkWithin u₁ l₁) (mkWithin u₂ l₂) = mkWithin
  (≤-resp-≈ F (solve 3 (λ a b c → (a :- b) :+ (b :- c) := a :- c) refl a b c) refl (+-mono-≤ F u₁ u₂))
  (≤-resp-≈ F (solve 3 (λ a b c → (c :- b) :+ (b :- a) := c :- a) refl a b c) (H.+-comm Γ _ _)
    (+-mono-≤ F l₂ l₁))
  where open RS Γ

within-+ : ∀ {ε δ a b c d : Γ ⇒ Carrier} → W ε a b → W δ c d → W (ε + δ) (a + c) (b + d)
within-+ {Γ} {a = a} {b} {c} {d} (mkWithin u₁ l₁) (mkWithin u₂ l₂) = mkWithin
  (≤-resp-≈ F (solve 4 (λ a b c d → (a :- b) :+ (c :- d) := (a :+ c) :- (b :+ d)) refl a b c d) refl
    (+-mono-≤ F u₁ u₂))
  (≤-resp-≈ F (solve 4 (λ a b c d → (b :- a) :+ (d :- c) := (b :+ d) :- (a :+ c)) refl a b c d) refl
    (+-mono-≤ F l₁ l₂))
  where open RS Γ

-- Within ε a b ⇔ Within ε (a − b) 0
within-0 : ∀ {ε a b : Γ ⇒ Carrier} → W ε a b ⇔ W ε (a - b) 0#
within-0 {Γ} {ε} {a} {b} = mk⇔
  (λ (mkWithin u l) → mkWithin (≤-resp-≈ F e₁ refl u) (≤-resp-≈ F e₂ refl l))
  (λ (mkWithin u l) → mkWithin (≤-resp-≈ F (⟺ e₁) refl u) (≤-resp-≈ F (⟺ e₂) refl l))
  where
  open RS Γ
  e₁ : a - b ≈ (a - b) - 0#
  e₁ = solve 2 (λ a b → a :- b := (a :- b) :- con (+ 0)) refl a b
  e₂ : b - a ≈ 0# - (a - b)
  e₂ = solve 2 (λ a b → b :- a := con (+ 0) :- (a :- b)) refl a b

------------------------------------------------------------------------
-- Separation: points within every positive ε, locally, are equal.
-- (Close a b: at every stage and every ε > 0, Within ε locally.)

Close : (a b : Γ ⇒ Carrier) → Set _
Close {Γ} a b = ∀ {Δ} (g : Δ ⇒ Γ) (ε : Δ ⇒ Carrier) → 0# < ε →
                Locally (λ k → W (ε ∘ k) (a ∘ g ∘ k) (b ∘ g ∘ k))

close-sym : ∀ {a b : Γ ⇒ Carrier} → Close a b → Close b a
close-sym h g ε p = mapᴸ (λ _ → within-sym) (h g ε p)

close-≤ : ∀ {a b : Γ ⇒ Carrier} → Close a b → a ≤ b
close-≤ {Γ} {a} {b} h = mk≤ λ {Δ} g p →
  let (m , 0<m , m<t) = dense F (<⇒0<- F p)
  in go g m m<t (h g m 0<m)
  where
  go : ∀ {Δ} (g : Δ ⇒ Γ) (m : Δ ⇒ Carrier) → m < a ∘ g - b ∘ g →
       Locally (λ k → W (m ∘ k) (a ∘ g ∘ k) (b ∘ g ∘ k)) → IsInitial Δ
  go g m m<t (c ▸ w) = initial-local c (<-irrefl (<-≤-trans
    (<-resp-≈ refl (∘-− (a ∘ g) (b ∘ g) (cover c) ○ H.+-cong _ assoc (H.-‿cong _ assoc))
      (<-stable (cover c) m<t))
    (Within.upper w)))

within-all : ∀ {a b : Γ ⇒ Carrier} → Close a b → a ≈ b
within-all h = ≤-antisym (close-≤ h) (close-≤ (close-sym h))

-- u + δ is within δ of u, for δ ≥ 0
within-step : ∀ {δ u : Γ ⇒ Carrier} → 0# ≤ δ → W δ u (u + δ)
within-step {Γ} {δ} {u} p = mkWithin
  (≤-resp-≈ F (solve 2 (λ u δ → :- δ := u :- (u :+ δ)) refl u δ) refl
    (≤-trans (≤-resp-≈ F refl (solve 0 (:- con (+ 0) := con (+ 0)) refl) (neg-≤ F p)) p))
  (≤-resp-≈ F (solve 2 (λ u δ → δ := (u :+ δ) :- u) refl u δ) refl ≤-refl)
  where open RS Γ

------------------------------------------------------------------------
-- With maxima, Within is a bound on the distance.

module _ (M : Lattice.Max) where
  open Lattice.Lattice M using (dist; ∣∣-≤; max; min; min-def; max-≤; ≤-maxˡ; ≤-maxʳ; max-+)

  within⇔dist : ∀ {ε a b : Γ ⇒ Carrier} → W ε a b ⇔ dist a b ≤ ε
  within⇔dist {Γ} {ε} {a} {b} = mk⇔
    (λ (mkWithin u l) → from ∣∣-≤ (u , ≤-resp-≈ F eq refl l))
    (λ p → let (u , l) = to ∣∣-≤ p in mkWithin u (≤-resp-≈ F (⟺ eq) refl l))
    where
    open RS Γ
    eq : b - a ≈ - (a - b)
    eq = solve 2 (λ a b → b :- a := :- (a :- b)) refl a b

  -- |max a b − max c d| ≤ ε when |a − c|, |b − d| ≤ ε
  private
    le-plus : ∀ {a c ε : Δ ⇒ Carrier} → a - c ≤ ε → a ≤ c + ε
    le-plus {Δ} {a} {c} {ε} u = ≤-resp-≈ F (solve 2 (λ a c → (a :- c) :+ c := a) refl a c) (H.+-comm Δ ε c)
                                  (+-mono-≤ F u (≤-refl {x = c}))
      where open RS Δ

    le-minus : ∀ {x y ε : Δ ⇒ Carrier} → x ≤ y + ε → x - y ≤ ε
    le-minus {Δ} {x} {y} {ε} p = ≤-resp-≈ F refl (solve 2 (λ y ε → (y :+ ε) :- y := ε) refl y ε)
                                   (+-mono-≤ F p (≤-refl {x = - y}))
      where open RS Δ

    max-upper : ∀ {a b c d ε : Δ ⇒ Carrier} → a - c ≤ ε → b - d ≤ ε → max a b - max c d ≤ ε
    max-upper {a = a} {b} {c} {d} {ε} u₁ u₂ = le-minus (from max-≤
      ( ≤-trans (le-plus u₁) (≤-resp-≈ F refl (⟺ (max-+ c d ε)) (≤-maxˡ (c + ε) (d + ε)))
      , ≤-trans (le-plus u₂) (≤-resp-≈ F refl (⟺ (max-+ c d ε)) (≤-maxʳ (c + ε) (d + ε)))))

  max-within : ∀ {ε a b c d : Δ ⇒ Carrier} → W ε a c → W ε b d → W ε (max a b) (max c d)
  max-within (mkWithin u₁ l₁) (mkWithin u₂ l₂) = mkWithin (max-upper u₁ u₂) (max-upper l₁ l₂)

  -- min is 1-Lipschitz in its second argument
  min-within : ∀ {δ b u v : Δ ⇒ Carrier} → 0# ≤ δ → W δ u v → W δ (min b u) (min b v)
  min-within {b = b} {u} {v} p w = within-resp refl (⟺ (min-def b u)) (⟺ (min-def b v))
    (within-neg (max-within (within-refl p) (within-neg w)))
