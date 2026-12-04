{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The approximate extreme value theorem (Bishop–Bridges, Constructive
-- Analysis 2.4.4, in its approximate form).
--
-- For f continuous (Continuity), a ≤ b and 0 < ε there is, locally, an
-- x ∈ [a, b] with f y < f x + ε for every y ∈ [a, b], at every later
-- stage (approx-evt). For the minimum apply it to − f.
--
-- The grid is P i = min b (a + i dd), as in the IVT, with 2δ a modulus
-- of continuity for η = ε/4, and M n = max (f (P 0)) … (f (P n)) by
-- primitive recursion. Two inductions on N, neither using choice:
--
--   upper bound (sweep): for y ∈ [a, b] (clamped, so that the induction
--   is over all y), at every n
--     f y < M n + 2η  ∨  P n < y,
--   stepping by cotransitivity at P n + dd < P n + 2δ; at n = m, where
--   the grid has reached b, the right case is empty;
--
--   attained (hit): at every n, locally some i has M n < f (P i) + η,
--   stepping by cotransitivity at M n < M n + η.
--
-- Then f y < M m + 2η < f (P i) + 3η ≤ f (P i) + ε.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Extreme
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)
import Categories.Internal.Formula as Formula
open Formula regular extensive
  using (∙; _▹_; Fm; Var; var; ∃ⁿ; _∈ᶠ_; ⟦_⟧ᶠ; sound)
open import Categories.Internal.Term
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-mono-≤-<; +-mono-<-<; <⇒0<-; 0<-⇒<; ·-monoʳ-<; neg-≤; inv-pos; 0<1′)
open import Categories.Object.NumberObjects cartesian pnno using (fromℕᴿ; fromℕᴿ-zero)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (sq-bound; within-nonneg; 0≤-·)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-nonneg; ι-suc)
open import Reals.Analysis.Continuity regular extensive pnno F M
  using (Continuous; modulus; modulus-pos; continuous; pt; max-within)
open import Reals.Analysis.Series regular extensive pnno F M using (≤-ind)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open BinaryCover using (e₁; e₂)
open OF.OrderedField F
open Lattice.Lattice regular extensive F M
  using (max; max-∘; max-cong; max-<; ≤-maxˡ; ≤-maxʳ; max-≤; max-comm; min; min-def; min-≤ˡ; min-≤ʳ; ≤-min)

private
  variable
    Γ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  ι : N ⇒ C
  ι = fromℕᴿ commutativeRing

  suc∘ : ∀ {Δ E} (m : Δ ⇒ N) (h : E ⇒ Δ) → ℕ.suc m ∘ h ≈ ℕ.suc (m ∘ h)
  suc∘ m h = assoc

  le-plus : ∀ {a c ε : Γ ⇒ C} → a - c ≤ ε → a ≤ c + ε
  le-plus {Γ} {a} {c} {ε} p = ≤-resp-≈ F (solve 2 (λ a c → (a :- c) :+ c := a) refl a c)
                                (solve 2 (λ c ε → ε :+ c := c :+ ε) refl c ε) (+-mono-≤ F p ≤-refl)
    where open RS Γ

  lt-plus : ∀ {x ε : Γ ⇒ C} → 0# < ε → x < x + ε
  lt-plus {Γ} {x} {ε} p = <-resp-≈ (H.+-identityʳ Γ x) refl (+-mono-≤-< F (≤-refl {x = x}) p)

  cancel : ∀ {x y c : Γ ⇒ C} → x + c < y + c → x < y
  cancel {Γ} {x} {y} {c} p =
    0<-⇒< F (<-resp-≈ refl (solve 3 (λ x y c → (y :+ c) :- (x :+ c) := y :- x) refl x y c) (<⇒0<- F p))
    where open RS Γ

  le⇒max : ∀ {x y : Γ ⇒ C} → x ≤ y → max x y ≈ y
  le⇒max {y = y} p = ≤-antisym (from max-≤ (p , ≤-refl)) (≤-maxʳ _ y)

  min-cong : ∀ {x x′ y y′ : Γ ⇒ C} → x ≈ x′ → y ≈ y′ → min x y ≈ min x′ y′
  min-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

  min-left : ∀ {x y : Γ ⇒ C} → x ≤ y → min x y ≈ x
  min-left {x = x} {y} p = ≤-antisym (min-≤ˡ x y) (from ≤-min (≤-refl , p))

  min-right : ∀ {x y : Γ ⇒ C} → y ≤ x → min x y ≈ y
  min-right {x = x} {y} p = ≤-antisym (min-≤ʳ x y) (from ≤-min (p , ≤-refl))

  -- min is 1-Lipschitz in its second argument
  min-within : ∀ {dd b u v : Γ ⇒ C} → 0# ≤ dd → W dd u v → W dd (min b u) (min b v)
  min-within {b = b} {u} {v} p w = within-resp refl (⟺ (min-def b u)) (⟺ (min-def b v))
    (within-neg (max-within (within-refl p) (within-neg w)))

  within-step : ∀ {dd u : Γ ⇒ C} → 0# ≤ dd → W dd u (u + dd)
  within-step {Γ} {dd} {u} p = mkWithin
    (≤-resp-≈ F (solve 2 (λ u dd → :- dd := u :- (u :+ dd)) refl u dd) refl
      (≤-trans (≤-resp-≈ F refl (solve 0 (:- con (+ 0) := con (+ 0)) refl) (neg-≤ F p)) p))
    (≤-resp-≈ F (solve 2 (λ u dd → dd := (u :+ dd) :- u) refl u dd) refl ≤-refl)
    where open RS Γ

  -- a point of [a, b] is bounded by bounds of a and b
  between-bound : ∀ {Ka Kb a b x : Γ ⇒ C} → W Ka a 0# → W Kb b 0# → a ≤ x → x ≤ b → W (Ka + Kb) x 0#
  between-bound {Γ} {Ka} {Kb} {a} {b} {x} wa@(mkWithin ua la) wb@(mkWithin ub lb) a≤x x≤b = mkWithin
    (≤-trans (+-mono-≤ F x≤b ≤-refl) (≤-trans ub (≤-resp-≈ F (H.+-identityˡ Γ Kb) refl
       (+-mono-≤ F (within-nonneg wa) ≤-refl))))
    (≤-trans (+-mono-≤ F ≤-refl (neg-≤ F a≤x)) (≤-trans la (≤-resp-≈ F (H.+-identityʳ Γ Ka) refl
       (+-mono-≤ F ≤-refl (within-nonneg wb)))))

  -- y between u and u + d is within d of u
  close : ∀ {u y d : Γ ⇒ C} → 0# ≤ d → u ≤ y → y < u + d → W d y u
  close {Γ} {u} {y} {d} p l h = mkWithin
    (≤-resp-≈ F refl (solve 2 (λ u d → (u :+ d) :- u := d) refl u d) (+-mono-≤ F (<⇒≤ h) ≤-refl))
    (≤-trans (≤-resp-≈ F refl (solve 1 (λ y → y :- y := con (+ 0)) refl y) (+-mono-≤ F l ≤-refl)) p)
    where open RS Γ

------------------------------------------------------------------------
-- Upper bound: an induction on N over a disjunction of strict
-- inequalities (cf. the walk of the IVT).

module _ {A : Obj} (G V : A ×ᶜ N ⇒ C) (y Y : A ⇒ C) where

  -- the grid is below y here, or Y is below V there
  Sweep : ∀ {Δ} → Δ ⇒ A → Δ ⇒ N → Set (o ⊔ ℓ ⊔ e)
  Sweep {Δ} a n = Σ[ c ∈ BinaryCover Δ ]
    (G ∘ ⟨ a ∘ e₁ c , n ∘ e₁ c ⟩ < y ∘ (a ∘ e₁ c) × Y ∘ (a ∘ e₂ c) < V ∘ ⟨ a ∘ e₂ c , n ∘ e₂ c ⟩)

  private
    Left⁺ Up⁺ Walk : Sub (A ×ᶜ N)
    Left⁺ = ⟨ G , y ∘ π₁ ⟩ ^* <ₛ
    Up⁺   = ⟨ Y ∘ π₁ , V ⟩ ^* <ₛ
    Walk  = Left⁺ ∨ₛ Up⁺

    atom : ∀ {X Δ} (s t : X ⇒ C) (p : Δ ⇒ X) → p ⊩ (⟨ s , t ⟩ ^* <ₛ) ⇔ s ∘ p < t ∘ p
    atom s t p = mk⇔ (λ q → ⊩-resp-≈ {φ = <ₛ} ⟨⟩∘ (to (⊩-^* ⟨ s , t ⟩ {<ₛ}) q))
                     (λ q → from (⊩-^* ⟨ s , t ⟩ {<ₛ}) (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) q))

    π₁-at : ∀ {Δ X} (h : A ⇒ X) (a : Δ ⇒ A) (n : Δ ⇒ N) → (h ∘ π₁) ∘ ⟨ a , n ⟩ ≈ h ∘ a
    π₁-at h a n = pullʳ project₁

    left-in : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → G ∘ ⟨ a , n ⟩ < y ∘ a → ⟨ a , n ⟩ ⊩ Walk
    left-in a n p = ⊩-∨₁ {φ = Left⁺} {Up⁺} (from (atom G (y ∘ π₁) _) (<-resp-≈ refl (⟺ (π₁-at y a n)) p))

    up-in : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Y ∘ a < V ∘ ⟨ a , n ⟩ → ⟨ a , n ⟩ ⊩ Walk
    up-in a n p = ⊩-∨₂ {φ = Left⁺} {Up⁺} (from (atom (Y ∘ π₁) V _) (<-resp-≈ (⟺ (π₁-at Y a n)) refl p))

    pt∘ : ∀ {Δ E} (a : Δ ⇒ A) (n : Δ ⇒ N) (h : E ⇒ Δ) → ⟨ a , n ⟩ ∘ h ≈ ⟨ a ∘ h , n ∘ h ⟩
    pt∘ a n h = ⟨⟩∘

    sweep-in : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Sweep a n → ⟨ a , n ⟩ ⊩ Walk
    sweep-in a n (c , l , u) = ⊩-glue {φ = Walk} c
      (⊩-resp-≈ {φ = Walk} (⟺ (pt∘ a n (e₁ c))) (left-in _ _ l))
      (⊩-resp-≈ {φ = Walk} (⟺ (pt∘ a n (e₂ c))) (up-in _ _ u))

    sweep-out : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → ⟨ a , n ⟩ ⊩ Walk → Sweep a n
    sweep-out a n q =
      let (c , l , u) = to (⊩-∨ {φ = Left⁺} {Up⁺}) q
      in c , <-resp-≈ refl (π₁-at y _ _)
               (to (atom G (y ∘ π₁) ⟨ a ∘ e₁ c , n ∘ e₁ c ⟩) (⊩-resp-≈ {φ = Left⁺} (pt∘ a n (e₁ c)) l))
           , <-resp-≈ (π₁-at Y _ _) refl
               (to (atom (Y ∘ π₁) V ⟨ a ∘ e₂ c , n ∘ e₂ c ⟩) (⊩-resp-≈ {φ = Up⁺} (pt∘ a n (e₂ c)) u))

  sweep : (∀ {Δ} (a : Δ ⇒ A) → Sweep a ℕ.zero) →
          (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Y ∘ a < V ∘ ⟨ a , n ⟩ → Y ∘ a < V ∘ ⟨ a , ℕ.suc n ⟩) →
          (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → G ∘ ⟨ a , n ⟩ < y ∘ a → Sweep a (ℕ.suc n)) →
          ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → y ∘ a ≤ G ∘ ⟨ a , n ⟩ → Y ∘ a < V ∘ ⟨ a , n ⟩
  sweep base stepU stepL a n y≤G = fin (sweep-out a n (N-ind-⊩ Walk (λ b → sweep-in b ℕ.zero (base b)) step′ a n))
    where
    step′ : ∀ {Δ} (b : Δ ⇒ A) (m : Δ ⇒ N) → ⟨ b , m ⟩ ⊩ Walk → ⟨ b , ℕ.suc m ⟩ ⊩ Walk
    step′ b m q =
      let (c , l , u) = sweep-out b m q
      in ⊩-glue {φ = Walk} c
           (⊩-resp-≈ {φ = Walk} (⟺ (pt∘ b (ℕ.suc m) (e₁ c) ○ ⟨⟩-cong₂ refl (suc∘ m (e₁ c))))
             (sweep-in _ _ (stepL (b ∘ e₁ c) (m ∘ e₁ c) l)))
           (⊩-resp-≈ {φ = Walk} (⟺ (pt∘ b (ℕ.suc m) (e₂ c) ○ ⟨⟩-cong₂ refl (suc∘ m (e₂ c))))
             (up-in _ _ (stepU (b ∘ e₂ c) (m ∘ e₂ c) u)))

    fin : Sweep a n → Y ∘ a < V ∘ ⟨ a , n ⟩
    fin (c , l , u) = glue⟨⟩ {φ = <ₛ} c (⊩-initial {φ = <ₛ} init)
                        (<-resp-≈ (⟺ assoc) (⟺ (assoc ○ (refl⟩∘⟨ pt∘ a n (e₂ c)))) u)
      where
      init : IsInitial (BinaryCover.Γ₁ c)
      init = <-irrefl (<-≤-trans l (≤-resp-≈ F assoc (assoc ○ (refl⟩∘⟨ pt∘ a n (e₁ c)))
                        (≤-stable (e₁ c) y≤G)))

------------------------------------------------------------------------
-- Attained: induction on N for "locally some i has S n < T i".

module _ {A : Obj} (S T : A ×ᶜ N ⇒ C) where

  Hit : ∀ {Δ} → Δ ⇒ A → Δ ⇒ N → Set (o ⊔ ℓ ⊔ e)
  Hit {Δ} a n = Locally (λ {E} (k : E ⇒ Δ) → Σ[ i ∈ E ⇒ N ] S ∘ ⟨ a ∘ k , n ∘ k ⟩ < T ∘ ⟨ a ∘ k , i ⟩)

  private
    α : Var 0
    α = var 0
    ν : Var 1
    ν = var 1

    Hitᶠ : Fm (∙ ▹ A ▹ N)
    Hitᶠ = ∃ᶠ[ i ∶ N ] (‵⟨ S ⊚ ‵⟨ α , ν ⟩ , T ⊚ ‵⟨ α , i ⟩ ⟩ ∈ᶠ <ₛ)

  hit : (∀ {Δ} (a : Δ ⇒ A) → Hit a ℕ.zero) →
        (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Hit a n → Hit a (ℕ.suc n)) →
        ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Hit a n
  hit base step a n = to (sound Hitᶠ ((tt , a) , n))
    (N-ind-⊩ ⟦ Hitᶠ ⟧ᶠ (λ b → from (sound Hitᶠ ((tt , b) , ℕ.zero)) (base b))
      (λ b m q → from (sound Hitᶠ ((tt , b) , ℕ.suc m)) (step b m (to (sound Hitᶠ ((tt , b) , m)) q))) a n)

  private
    hit-in : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → Hit a n → ⟨ a , n ⟩ ⊩ ⟦ Hitᶠ ⟧ᶠ
    hit-in a n = from (sound Hitᶠ ((tt , a) , n))

    hit-out : ∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → ⟨ a , n ⟩ ⊩ ⟦ Hitᶠ ⟧ᶠ → Hit a n
    hit-out a n = to (sound Hitᶠ ((tt , a) , n))

  hit-restrict : ∀ {Δ E} {a : Δ ⇒ A} {n : Δ ⇒ N} (h : E ⇒ Δ) → Hit a n → Hit (a ∘ h) (n ∘ h)
  hit-restrict {a = a} {n} h p = hit-out _ _ (⊩-resp-≈ {φ = ⟦ Hitᶠ ⟧ᶠ} ⟨⟩∘ (⊩-stable {φ = ⟦ Hitᶠ ⟧ᶠ} h (hit-in a n p)))

  hit-glue : ∀ {Δ} {a : Δ ⇒ A} {n : Δ ⇒ N} (c : BinaryCover Δ) →
             Hit (a ∘ e₁ c) (n ∘ e₁ c) → Hit (a ∘ e₂ c) (n ∘ e₂ c) → Hit a n
  hit-glue {a = a} {n} c p q = hit-out a n (⊩-glue {φ = ⟦ Hitᶠ ⟧ᶠ} c
    (⊩-resp-≈ {φ = ⟦ Hitᶠ ⟧ᶠ} (⟺ ⟨⟩∘) (hit-in _ _ p)) (⊩-resp-≈ {φ = ⟦ Hitᶠ ⟧ᶠ} (⟺ ⟨⟩∘) (hit-in _ _ q)))

------------------------------------------------------------------------
-- The core, at a fixed stage: a step dd with 2δ fine enough for ε on
-- [a, b], and a number of steps m that reaches b.

module _ {Γ} {f : Γ ×ᶜ C ⇒ C} where

  evt-core : ∀ {Δ} (g : Δ ⇒ Γ) {a b ε dd : Δ ⇒ C} (m : Δ ⇒ N) →
    a ≤ b → 0# < ε → 0# < dd → b ≤ a + ι ∘ m · dd →
    (∀ {E} (j : E ⇒ Δ) {x x′ : E ⇒ C} → a ∘ j ≤ x → x ≤ b ∘ j → a ∘ j ≤ x′ → x′ ≤ b ∘ j →
       W (dd ∘ j + dd ∘ j) x x′ → W (ε ∘ j) (f ∘ ⟨ g ∘ j , x ⟩) (f ∘ ⟨ g ∘ j , x′ ⟩)) →
    Σ[ s ∈ Δ ⇒ C ]
      ((∀ {E} (j : E ⇒ Δ) {y : E ⇒ C} → a ∘ j ≤ y → y ≤ b ∘ j →
          f ∘ ⟨ g ∘ j , y ⟩ < s ∘ j + (ε ∘ j + ε ∘ j))
      × Locally (λ {E} (k : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ]
          (a ∘ k ≤ x × x ≤ b ∘ k × s ∘ k < f ∘ ⟨ g ∘ k , x ⟩ + ε ∘ k)))
  evt-core {Δ} g {a} {b} {ε} {dd} m a≤b 0<ε 0<d reach cont =
    Mx ∘ ⟨ id , m ⟩ , upper-bound , attained
    where
    u : ∀ {E} → E ⇒ Δ → E ⇒ N → E ⇒ C
    u j i = a ∘ j + ι ∘ i · dd ∘ j

    P : ∀ {E} → E ⇒ Δ → E ⇒ N → E ⇒ C
    P j i = min (b ∘ j) (u j i)

    u-∘ : ∀ {E D} (j : E ⇒ Δ) (i : E ⇒ N) (h : D ⇒ E) → u j i ∘ h ≈ u (j ∘ h) (i ∘ h)
    u-∘ {D = D} j i h = ∘-+ _ _ h ○ H.+-cong D assoc (∘-· _ _ h ○ H.*-cong D assoc assoc)

    P-∘ : ∀ {E D} (j : E ⇒ Δ) (i : E ⇒ N) (h : D ⇒ E) → P j i ∘ h ≈ P (j ∘ h) (i ∘ h)
    P-∘ j i h = pullʳ ⟨⟩∘ ○ min-cong assoc (u-∘ j i h)

    P-cong : ∀ {E} {j j′ : E ⇒ Δ} {i i′ : E ⇒ N} → j ≈ j′ → i ≈ i′ → P j i ≈ P j′ i′
    P-cong {E} p q = min-cong (refl⟩∘⟨ p) (H.+-cong E (refl⟩∘⟨ p) (H.*-cong E (refl⟩∘⟨ q) (refl⟩∘⟨ p)))

    0≤dd∘ : ∀ {E} (j : E ⇒ Δ) → 0# ≤ dd ∘ j
    0≤dd∘ j = ≤-resp-≈ F (∘-0 j) refl (≤-stable j (<⇒≤ 0<d))

    0<d∘ : ∀ {E} (j : E ⇒ Δ) → 0# < dd ∘ j
    0<d∘ j = <-resp-≈ (∘-0 j) refl (<-stable j 0<d)

    0<ε∘ : ∀ {E} (j : E ⇒ Δ) → 0# < ε ∘ j
    0<ε∘ j = <-resp-≈ (∘-0 j) refl (<-stable j 0<ε)

    0<2δ∘ : ∀ {E} (j : E ⇒ Δ) → 0# < dd ∘ j + dd ∘ j
    0<2δ∘ {E} j = <-resp-≈ (H.+-identityʳ E 0#) refl (+-mono-<-< F (0<d∘ j) (0<d∘ j))

    lower : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → a ∘ j ≤ P j i
    lower {E} j i = from ≤-min (≤-stable j a≤b , ≤-resp-≈ F (H.+-identityʳ E _) refl
                      (+-mono-≤ F ≤-refl (0≤-· (ι-nonneg i) (0≤dd∘ j))))

    upper : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → P j i ≤ b ∘ j
    upper j i = min-≤ˡ _ _

    u-suc : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → u j (ℕ.suc i) ≈ u j i + dd ∘ j
    u-suc {E} j i = H.+-congˡ E (H.*-congʳ E (ι-suc i))
                  ○ solve 3 (λ a t d → a :+ (t :+ con (+ 1)) :* d := (a :+ t :* d) :+ d) refl (a ∘ j) (ι ∘ i) (dd ∘ j)
      where open RS E

    P-suc : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → P j (ℕ.suc i) ≤ P j i + dd ∘ j
    P-suc j i = le-plus (Within.lower (min-within (0≤dd∘ j)
                  (within-resp refl refl (⟺ (u-suc j i)) (within-step (0≤dd∘ j)))))

    P-zero : ∀ {E} (j : E ⇒ Δ) → P j ℕ.zero ≈ a ∘ j
    P-zero {E} j = min-cong refl (H.+-congˡ E (H.*-congʳ E (fromℕᴿ-zero {commutativeRing}) ○ H.zeroˡ E _)
                               ○ H.+-identityʳ E _)
                 ○ min-right (≤-stable j a≤b)

    -- the values on the grid, and their running maximum
    fP : Δ ×ᶜ N ⇒ C
    fP = f ∘ ⟨ g ∘ π₁ , P π₁ π₂ ⟩

    fP-at : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → fP ∘ ⟨ j , i ⟩ ≈ f ∘ ⟨ g ∘ j , P j i ⟩
    fP-at j i = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (P-∘ π₁ π₂ ⟨ j , i ⟩ ○ P-cong project₁ project₂))

    Mx : Δ ×ᶜ N ⇒ C
    Mx = ℕ.primrec (fP ∘ ⟨ id , ℕ.zero ⟩) (max (π₂ ∘ π₂) (fP ∘ ⟨ π₁ , ℕ.suc (π₁ ∘ π₂) ⟩))

    Mx-zero : ∀ {E} (j : E ⇒ Δ) → Mx ∘ ⟨ j , ℕ.zero ⟩ ≈ fP ∘ ⟨ j , ℕ.zero ⟩
    Mx-zero j = ℕ.primrec-zero j ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (ℕ.∘-zero j))

    Mx-suc : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → Mx ∘ ⟨ j , ℕ.suc i ⟩ ≈ max (Mx ∘ ⟨ j , i ⟩) (fP ∘ ⟨ j , ℕ.suc i ⟩)
    Mx-suc j i = ℕ.primrec-suc j i ○ max-∘ _ _ _
               ○ max-cong (pullʳ project₂ ○ project₂)
                          (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ (pullʳ project₂ ○ project₁))))

    fP≤Mx : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → fP ∘ ⟨ j , i ⟩ ≤ Mx ∘ ⟨ j , i ⟩
    fP≤Mx = ≤-ind fP Mx (λ j → ≤-resp-≈ F refl (⟺ (Mx-zero j)) ≤-refl)
                        (λ j i _ → ≤-resp-≈ F refl (⟺ (Mx-suc j i)) (≤-maxʳ _ _))

    Mx-mono : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → Mx ∘ ⟨ j , i ⟩ ≤ Mx ∘ ⟨ j , ℕ.suc i ⟩
    Mx-mono j i = ≤-resp-≈ F refl (⟺ (Mx-suc j i)) (≤-maxˡ _ _)

    Mx-cong : ∀ {E} {j j′ : E ⇒ Δ} {i i′ : E ⇒ N} → j ≈ j′ → i ≈ i′ → Mx ∘ ⟨ j , i ⟩ ≈ Mx ∘ ⟨ j′ , i′ ⟩
    Mx-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

    e2 : ∀ {E} → E ⇒ Δ → E ⇒ C
    e2 j = ε ∘ j + ε ∘ j

    e2-cong : ∀ {E} {j j′ : E ⇒ Δ} → j ≈ j′ → e2 j ≈ e2 j′
    e2-cong {E} p = H.+-cong E (refl⟩∘⟨ p) (refl⟩∘⟨ p)

    -- a point within 2δ above a grid point is below the running max + 2ε
    up-from : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) {z : E ⇒ C} → a ∘ j ≤ z → z ≤ b ∘ j →
              P j i ≤ z → z < P j i + (dd ∘ j + dd ∘ j) → f ∘ ⟨ g ∘ j , z ⟩ < Mx ∘ ⟨ j , i ⟩ + e2 j
    up-from {E} j i zl zh l h = ≤-<-trans
      (≤-trans (le-plus (Within.upper w))
               (+-mono-≤ F (≤-resp-≈ F (fP-at j i) refl (fP≤Mx j i)) ≤-refl))
      (+-mono-≤-< F ≤-refl (lt-plus (0<ε∘ j)))
      where
      w : W (ε ∘ j) (f ∘ ⟨ g ∘ j , _ ⟩) (f ∘ ⟨ g ∘ j , P j i ⟩)
      w = cont j zl zh (lower j i) (upper j i) (close (<⇒≤ (0<2δ∘ j)) l h)

    -- Upper bound. The walk runs over Δ × C, with y clamped to [a, b].
    ŷ : Δ ×ᶜ C ⇒ C
    ŷ = min (b ∘ π₁) (max (a ∘ π₁) π₂)

    Gs : (Δ ×ᶜ C) ×ᶜ N ⇒ C
    Gs = P (π₁ ∘ π₁) π₂

    Vs : (Δ ×ᶜ C) ×ᶜ N ⇒ C
    Vs = Mx ∘ (π₁ ⁂ id) + e2 (π₁ ∘ π₁)

    Ys : Δ ×ᶜ C ⇒ C
    Ys = f ∘ ⟨ g ∘ π₁ , ŷ ⟩

    module _ {D} (p : D ⇒ Δ ×ᶜ C) where
      Gs-at : ∀ (n : D ⇒ N) → Gs ∘ ⟨ p , n ⟩ ≈ P (π₁ ∘ p) n
      Gs-at n = P-∘ _ _ _ ○ P-cong (pullʳ project₁) project₂

      Vs-at : ∀ (n : D ⇒ N) → Vs ∘ ⟨ p , n ⟩ ≈ Mx ∘ ⟨ π₁ ∘ p , n ⟩ + e2 (π₁ ∘ p)
      Vs-at n = ∘-+ _ _ _ ○ H.+-cong D (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))
                                      (∘-+ _ _ _ ○ H.+-cong D (pullʳ (pullʳ project₁)) (pullʳ (pullʳ project₁)))

      Ys-at : Ys ∘ p ≈ f ∘ ⟨ g ∘ (π₁ ∘ p) , ŷ ∘ p ⟩
      Ys-at = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ assoc refl)

      ŷ-at : ŷ ∘ p ≈ min (b ∘ (π₁ ∘ p)) (max (a ∘ (π₁ ∘ p)) (π₂ ∘ p))
      ŷ-at = pullʳ ⟨⟩∘ ○ min-cong assoc (max-∘ _ _ _ ○ max-cong assoc refl)

      ŷ-lo : a ∘ (π₁ ∘ p) ≤ ŷ ∘ p
      ŷ-lo = ≤-resp-≈ F refl (⟺ ŷ-at) (from ≤-min (≤-stable (π₁ ∘ p) a≤b , ≤-maxˡ _ _))

      ŷ-hi : ŷ ∘ p ≤ b ∘ (π₁ ∘ p)
      ŷ-hi = ≤-resp-≈ F (⟺ ŷ-at) refl (min-≤ˡ _ _)

      -- the walk restricted along h
      restrict : ∀ {D′} (h : D′ ⇒ D) → (π₁ ∘ p) ∘ h ≈ π₁ ∘ (p ∘ h)
      restrict h = assoc

    base : ∀ {D} (p : D ⇒ Δ ×ᶜ C) → Sweep Gs Vs ŷ Ys p ℕ.zero
    base {D} p = let (c , l , r) = <-cotrans (lt-plus (0<2δ∘ j)) z in c , left c l , up c r
      where
      j = π₁ ∘ p
      z = ŷ ∘ p
      left : ∀ c → (a ∘ j) ∘ e₁ c < z ∘ e₁ c → Gs ∘ ⟨ p ∘ e₁ c , ℕ.zero ∘ e₁ c ⟩ < ŷ ∘ (p ∘ e₁ c)
      left c l = <-resp-≈ (assoc ○ (refl⟩∘⟨ restrict p (e₁ c)) ○ ⟺ (P-zero _) ○ P-cong refl (⟺ (ℕ.∘-zero _))
                           ○ ⟺ (Gs-at (p ∘ e₁ c) _))
                          assoc l
      up : ∀ c → z ∘ e₂ c < (a ∘ j + (dd ∘ j + dd ∘ j)) ∘ e₂ c →
           Ys ∘ (p ∘ e₂ c) < Vs ∘ ⟨ p ∘ e₂ c , ℕ.zero ∘ e₂ c ⟩
      up c r = <-resp-≈ (⟺ (Ys-at (p ∘ e₂ c))) (⟺ (Vs-at (p ∘ e₂ c) _ ○ H.+-congʳ D′ (Mx-cong refl (ℕ.∘-zero _))))
        (up-from j′ ℕ.zero (ŷ-lo (p ∘ e₂ c)) (ŷ-hi (p ∘ e₂ c))
          (≤-resp-≈ F (⟺ (P-zero j′)) refl (ŷ-lo (p ∘ e₂ c)))
          (<-resp-≈ assoc (∘-+ _ _ _ ○ H.+-cong D′ (assoc ○ (refl⟩∘⟨ restrict p (e₂ c)) ○ ⟺ (P-zero j′))
                                        (∘-+ _ _ _ ○ H.+-cong D′ (assoc ○ (refl⟩∘⟨ restrict p (e₂ c)))
                                                                 (assoc ○ (refl⟩∘⟨ restrict p (e₂ c))))) r))
        where
        D′ = BinaryCover.Γ₂ c
        j′ = π₁ ∘ (p ∘ e₂ c)

    stepU : ∀ {D} (p : D ⇒ Δ ×ᶜ C) (n : D ⇒ N) → Ys ∘ p < Vs ∘ ⟨ p , n ⟩ → Ys ∘ p < Vs ∘ ⟨ p , ℕ.suc n ⟩
    stepU p n h = <-≤-trans h (≤-resp-≈ F (⟺ (Vs-at p n)) (⟺ (Vs-at p (ℕ.suc n)))
                    (+-mono-≤ F (Mx-mono (π₁ ∘ p) n) ≤-refl))

    stepL : ∀ {D} (p : D ⇒ Δ ×ᶜ C) (n : D ⇒ N) → Gs ∘ ⟨ p , n ⟩ < ŷ ∘ p → Sweep Gs Vs ŷ Ys p (ℕ.suc n)
    stepL {D} p n hyp =
      let (c , l , r) = <-cotrans (lt-plus (0<d∘ j)) z in c , left c l , up c r
      where
      j = π₁ ∘ p
      z = ŷ ∘ p
      Pn = P j n
      Pn<z : Pn < z
      Pn<z = <-resp-≈ (Gs-at p n) refl hyp
      left : ∀ c → (Pn + dd ∘ j) ∘ e₁ c < z ∘ e₁ c → Gs ∘ ⟨ p ∘ e₁ c , ℕ.suc n ∘ e₁ c ⟩ < ŷ ∘ (p ∘ e₁ c)
      left c l = <-resp-≈ (P-∘ j (ℕ.suc n) (e₁ c) ○ P-cong (restrict p (e₁ c)) refl ○ ⟺ (Gs-at (p ∘ e₁ c) _))
                          assoc
                          (≤-<-trans (≤-stable (e₁ c) (P-suc j n)) l)
      up : ∀ c → z ∘ e₂ c < ((Pn + dd ∘ j) + dd ∘ j) ∘ e₂ c →
           Ys ∘ (p ∘ e₂ c) < Vs ∘ ⟨ p ∘ e₂ c , ℕ.suc n ∘ e₂ c ⟩
      up c r = <-resp-≈ (⟺ (Ys-at (p ∘ e₂ c))) (⟺ (Vs-at (p ∘ e₂ c) _ ○ H.+-congʳ D′ (Mx-cong refl (suc∘ n (e₂ c)))))
        (<-≤-trans
          (up-from j′ (n ∘ e₂ c) (ŷ-lo (p ∘ e₂ c)) (ŷ-hi (p ∘ e₂ c))
            (≤-resp-≈ F Pe assoc (<⇒≤ (<-stable (e₂ c) Pn<z)))
            (<-resp-≈ assoc (∘-+ _ _ _ ○ H.+-cong D′ (∘-+ _ _ _ ○ H.+-cong D′ Pe δe) δe
                             ○ H.+-assoc D′ _ _ _) r))
          (+-mono-≤ F (Mx-mono j′ (n ∘ e₂ c)) ≤-refl))
        where
        D′ = BinaryCover.Γ₂ c
        j′ = π₁ ∘ (p ∘ e₂ c)
        Pe : Pn ∘ e₂ c ≈ P j′ (n ∘ e₂ c)
        Pe = P-∘ j n (e₂ c) ○ P-cong (restrict p (e₂ c)) refl
        δe : (dd ∘ j) ∘ e₂ c ≈ dd ∘ j′
        δe = assoc ○ (refl⟩∘⟨ restrict p (e₂ c))

    upper-bound : ∀ {E} (j : E ⇒ Δ) {y : E ⇒ C} → a ∘ j ≤ y → y ≤ b ∘ j →
                  f ∘ ⟨ g ∘ j , y ⟩ < (Mx ∘ ⟨ id , m ⟩) ∘ j + (ε ∘ j + ε ∘ j)
    upper-bound {E} j {y} lo hi =
      <-resp-≈ (Ys-at q ○ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ project₁) ŷq))
               (Vs-at q (m ∘ j) ○ H.+-cong E (Mx-cong project₁ refl ○ ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ refl)))
                                             (e2-cong project₁))
        (sweep Gs Vs ŷ Ys base stepU stepL q (m ∘ j) pre)
      where
      q : E ⇒ Δ ×ᶜ C
      q = ⟨ j , y ⟩
      ŷq : ŷ ∘ q ≈ y
      ŷq = ŷ-at q ○ min-cong (refl⟩∘⟨ project₁) (max-cong (refl⟩∘⟨ project₁) project₂)
         ○ min-cong refl (le⇒max lo) ○ min-right hi
      reach-j : b ∘ j ≤ u j (m ∘ j)
      reach-j = ≤-resp-≈ F refl (∘-+ _ _ j ○ H.+-congˡ E (∘-· _ _ j ○ H.*-congʳ E assoc)) (≤-stable j reach)
      pre : ŷ ∘ q ≤ Gs ∘ ⟨ q , m ∘ j ⟩
      pre = ≤-resp-≈ F (⟺ ŷq) (⟺ (Gs-at q (m ∘ j) ○ P-cong project₁ refl))
              (≤-trans hi (from ≤-min (≤-refl , reach-j)))

    -- Attained: locally, the running max is within ε of a grid value.
    T : Δ ×ᶜ N ⇒ C
    T = fP + ε ∘ π₁

    T-at : ∀ {E} (j : E ⇒ Δ) (i : E ⇒ N) → T ∘ ⟨ j , i ⟩ ≈ fP ∘ ⟨ j , i ⟩ + ε ∘ j
    T-at {E} j i = ∘-+ _ _ _ ○ H.+-congˡ E (pullʳ project₁)

    hit-base : ∀ {E} (j : E ⇒ Δ) → Hit Mx T j ℕ.zero
    hit-base {E} j = pureᴸ (ℕ.zero , <-resp-≈ (⟺ (Mx-zero j) ○ Mx-cong (⟺ identityʳ) (⟺ identityʳ))
                                              (⟺ (T-at j ℕ.zero) ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ identityʳ) refl))
                                              (lt-plus (0<ε∘ j)))

    hit-step : ∀ {E} (j : E ⇒ Δ) (n : E ⇒ N) → Hit Mx T j n → Hit Mx T j (ℕ.suc n)
    hit-step {E} j n h =
      let (c , l , r) = <-cotrans (lt-plus (0<ε∘ j)) (Z + ε ∘ j) in
      hit-glue Mx T c (new c l) (old c r)
      where
      X Z : E ⇒ C
      X = Mx ∘ ⟨ j , n ⟩
      Z = fP ∘ ⟨ j , ℕ.suc n ⟩
      Xs-eq : ∀ {D} (h : D ⇒ E) → Mx ∘ ⟨ j ∘ h , ℕ.suc n ∘ h ⟩ ≈ max (X ∘ h) (Z ∘ h)
      Xs-eq h = Mx-cong refl (suc∘ n h) ○ Mx-suc (j ∘ h) (n ∘ h)
              ○ ⟺ (max-cong (pullʳ ⟨⟩∘) (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ refl (suc∘ n h))))
      -- the new value is close to the max
      new : ∀ c → X ∘ e₁ c < (Z + ε ∘ j) ∘ e₁ c → Hit Mx T (j ∘ e₁ c) (ℕ.suc n ∘ e₁ c)
      new c l = pureᴸ (ℕ.suc n ∘ e₁ c , <-resp-≈ lhs rhs (from max-< (l , Zlt)))
        where
        D′ = BinaryCover.Γ₁ c
        pos : 0# < (ε ∘ j) ∘ e₁ c
        pos = <-resp-≈ (∘-0 _) refl (<-stable (e₁ c) (0<ε∘ j))
        Zlt : Z ∘ e₁ c < (Z + ε ∘ j) ∘ e₁ c
        Zlt = <-resp-≈ refl (⟺ (∘-+ _ _ _)) (lt-plus pos)
        lhs : max (X ∘ e₁ c) (Z ∘ e₁ c) ≈ Mx ∘ ⟨ (j ∘ e₁ c) ∘ id , (ℕ.suc n ∘ e₁ c) ∘ id ⟩
        lhs = ⟺ (Mx-cong identityʳ identityʳ ○ Xs-eq (e₁ c))
        rhs : (Z + ε ∘ j) ∘ e₁ c ≈ T ∘ ⟨ (j ∘ e₁ c) ∘ id , ℕ.suc n ∘ e₁ c ⟩
        rhs = ∘-+ _ _ _ ○ H.+-cong D′ (pullʳ ⟨⟩∘) assoc ○ ⟺ (T-at (j ∘ e₁ c) _)
            ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ identityʳ) refl)
      -- the new value is below the max, which stays put
      old : ∀ c → (Z + ε ∘ j) ∘ e₂ c < (X + ε ∘ j) ∘ e₂ c → Hit Mx T (j ∘ e₂ c) (ℕ.suc n ∘ e₂ c)
      old c r = mapᴸ (λ k (i , lt) → i , <-resp-≈ (stay k) refl lt) (hit-restrict Mx T (e₂ c) h)
        where
        D′ = BinaryCover.Γ₂ c
        Z≤X : Z ∘ e₂ c ≤ X ∘ e₂ c
        Z≤X = <⇒≤ (cancel (<-resp-≈ (∘-+ _ _ _) (∘-+ _ _ _) r))
        stay : ∀ {D} (k : D ⇒ D′) →
               Mx ∘ ⟨ (j ∘ e₂ c) ∘ k , (n ∘ e₂ c) ∘ k ⟩ ≈ Mx ∘ ⟨ (j ∘ e₂ c) ∘ k , (ℕ.suc n ∘ e₂ c) ∘ k ⟩
        stay k = ⟺ (Mx-cong assoc assoc ○ Xs-eq (e₂ c ∘ k) ○ max-comm _ _
                    ○ le⇒max (≤-resp-≈ F assoc assoc (≤-stable k Z≤X))
                    ○ pullʳ ⟨⟩∘ ○ Mx-cong (⟺ assoc) (⟺ assoc))

    attained : Locally (λ {E} (k : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ]
                 (a ∘ k ≤ x × x ≤ b ∘ k × (Mx ∘ ⟨ id , m ⟩) ∘ k < f ∘ ⟨ g ∘ k , x ⟩ + ε ∘ k))
    attained = mapᴸ (λ {E} k (i , lt) → P k i , lower k i , upper k i
                     , <-resp-≈ (⟺ (pullʳ ⟨⟩∘))
                                (T-at (id ∘ k) i ○ H.+-cong E (fP-at (id ∘ k) i
                                   ○ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ identityˡ) (P-cong identityˡ refl)))
                                   (refl⟩∘⟨ identityˡ))
                                lt)
                 (hit Mx T hit-base hit-step id m)

------------------------------------------------------------------------
-- The approximate extreme value theorem

private
  0<2 : ∀ {X} → 0# {X} < 1# + 1#
  0<2 {X} = <-resp-≈ (H.+-identityʳ X 0#) refl (+-mono-<-< F (0<1′ F) (0<1′ F))

  half : ∀ {X} → X ⇒ C
  half = proj₁ (inverse (#-inr 0<2))

  half-pos : ∀ {X} → 0# {X} < half
  half-pos = inv-pos F 0<2 (proj₂ (inverse (#-inr 0<2)))

  halves : ∀ {X} (ε : X ⇒ C) → ε · half + ε · half ≈ ε
  halves {X} ε = solve 2 (λ ε h → ε :* h :+ ε :* h := ε :* ((con (+ 1) :+ con (+ 1)) :* h)) refl ε half
               ○ H.*-congˡ X (proj₂ (inverse (#-inr 0<2))) ○ H.*-identityʳ X ε
    where open RS X

  -- f y < s + 2e and s < f x + e give f y < f x + 4e
  combine : ∀ {Fy S Fx e ε′ : Γ ⇒ C} → 0# < e → (e + e) + (e + e) ≈ ε′ →
            Fy < S + (e + e) → S < Fx + e → Fy < Fx + ε′
  combine {Γ} {Fy} {S} {Fx} {e} {ε′} pos eq h₁ h₂ = <-trans h₁ (<-trans step₁ step₂)
    where
    open RS Γ
    step₁ : S + (e + e) < (Fx + e) + (e + e)
    step₁ = <-resp-≈ (H.+-comm Γ _ _) (H.+-comm Γ _ _) (+-mono-≤-< F (≤-refl {x = e + e}) h₂)
    step₂ : (Fx + e) + (e + e) < Fx + ε′
    step₂ = <-resp-≈ refl (solve 2 (λ x e → ((x :+ e) :+ (e :+ e)) :+ e := x :+ ((e :+ e) :+ (e :+ e))) refl Fx e
                           ○ H.+-congˡ Γ eq)
              (lt-plus pos)

module _ {Γ} {f : Γ ×ᶜ C ⇒ C} where

  -- Continuous f, a ≤ b, 0 < ε: locally some x ∈ [a, b] has f y < f x + ε
  -- for every y ∈ [a, b], at every later stage.
  approx-evt : IsArchimedean F → Continuous f → ∀ {Δ} (g : Δ ⇒ Γ) {a b ε : Δ ⇒ C} → a ≤ b → 0# < ε →
    Locally (λ {E} (k : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ] (a ∘ k ≤ x × x ≤ b ∘ k ×
      (∀ {D} (j : D ⇒ E) {y : D ⇒ C} → a ∘ (k ∘ j) ≤ y → y ≤ b ∘ (k ∘ j) →
         f ∘ ⟨ g ∘ (k ∘ j) , y ⟩ < f ∘ ⟨ g ∘ (k ∘ j) , x ∘ j ⟩ + ε ∘ (k ∘ j))))
  approx-evt arch cf {Δ} g {a} {b} {ε} a≤b 0<ε =
    IsArchimedean.archimedean arch t >>=ᴸ λ k (m , t<m) →
      let (s , up , att) = evt-core {f = f} (g ∘ k) m (≤-stable k a≤b) (pos∘ k 0<η) (pos∘ k 0<d)
                             (reach k m t<m) (cont k)
      in mapᴸ (λ j (x , l , h , lt) → x , ≤-resp-≈ F assoc refl l , ≤-resp-≈ F refl assoc h
                , λ j′ {y} l′ h′ → fin k j j′ s x (up (j ∘ j′) (≤-resp-≈ F (assoc′ k j j′) refl l′)
                                                       (≤-resp-≈ F refl (assoc′ k j j′) h′)) lt)
              att
    where
    η : Δ ⇒ C
    η = (ε · half) · half

    0<η : 0# < η
    0<η = ·-pos (·-pos 0<ε half-pos) half-pos

    η4 : (η + η) + (η + η) ≈ ε
    η4 = H.+-cong Δ (halves (ε · half)) (halves (ε · half)) ○ halves ε

    pos∘ : ∀ {D} (k : D ⇒ Δ) {x : Δ ⇒ C} → 0# < x → 0# < x ∘ k
    pos∘ k p = <-resp-≈ (∘-0 k) refl (<-stable k p)

    Ka Kb K : Δ ⇒ C
    Ka = 1# + a · a
    Kb = 1# + b · b
    K  = Ka + Kb

    ω : Δ ⇒ C
    ω = modulus cf ∘ pt g K η

    0<ω : 0# < ω
    0<ω = modulus-pos cf g K 0<η

    dd : Δ ⇒ C
    dd = ω · half

    0<d : 0# < dd
    0<d = ·-pos 0<ω half-pos

    δδ : ∀ {D E} (k : D ⇒ Δ) (j : E ⇒ D) → (dd ∘ k) ∘ j + (dd ∘ k) ∘ j ≈ (ω ∘ k) ∘ j
    δδ {E = E} k j = ⟺ (∘-+ _ _ _) ○ (⟺ (∘-+ _ _ _) ⟩∘⟨refl) ○ ((halves ω ⟩∘⟨refl) ⟩∘⟨refl)

    inv = inverse (#-inr 0<d)

    ρ : Δ ⇒ C
    ρ = proj₁ inv

    t : Δ ⇒ C
    t = (b - a) · ρ

    assoc′ : ∀ {D E X Y} (k : D ⇒ Δ) (j : E ⇒ D) (j′ : X ⇒ E) {z : Δ ⇒ Y} → z ∘ ((k ∘ j) ∘ j′) ≈ (z ∘ k) ∘ (j ∘ j′)
    assoc′ k j j′ = (refl⟩∘⟨ assoc) ○ sym-assoc

    -- (b − a) ρ < m gives b ≤ a + m dd
    reach : ∀ {D} (k : D ⇒ Δ) (m : D ⇒ N) → t ∘ k < Spec.⌜_⌝ℕ F m → b ∘ k ≤ a ∘ k + ι ∘ m · dd ∘ k
    reach {D} k m lt = <⇒≤ (0<-⇒< F (<-resp-≈ refl eq₂ (<⇒0<- F (<-resp-≈ eq₁ refl (·-monoʳ-< F (pos∘ k 0<d) lt)))))
      where
      open RS D
      B A R Dk T : D ⇒ C
      B = b ∘ k
      A = a ∘ k
      R = ρ ∘ k
      Dk = dd ∘ k
      T = ι ∘ m · Dk
      dr : Dk · R ≈ 1#
      dr = ⟺ (∘-· dd ρ k) ○ (proj₂ inv ⟩∘⟨refl) ○ ∘-1 k
      eq₁ : t ∘ k · Dk ≈ B - A
      eq₁ = H.*-congʳ D (∘-· _ ρ k ○ H.*-congʳ D (∘-+ b (- a) k ○ H.+-congˡ D (∘-- a k)))
          ○ solve 4 (λ B A R Dk → (B :- A) :* R :* Dk := (B :- A) :* (Dk :* R)) refl B A R Dk
          ○ H.*-congˡ D dr ○ H.*-identityʳ D _
      eq₂ : T - (B - A) ≈ (A + T) - B
      eq₂ = solve 3 (λ T B A → T :- (B :- A) := (A :+ T) :- B) refl T B A

    cont : ∀ {D} (k : D ⇒ Δ) {E} (j : E ⇒ D) {x x′ : E ⇒ C} →
           (a ∘ k) ∘ j ≤ x → x ≤ (b ∘ k) ∘ j → (a ∘ k) ∘ j ≤ x′ → x′ ≤ (b ∘ k) ∘ j →
           W ((dd ∘ k) ∘ j + (dd ∘ k) ∘ j) x x′ →
           W ((η ∘ k) ∘ j) (f ∘ ⟨ (g ∘ k) ∘ j , x ⟩) (f ∘ ⟨ (g ∘ k) ∘ j , x′ ⟩)
    cont {D} k {E} j {x} {x′} l h l′ h′ w =
      within-resp (⟺ assoc) (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ assoc) refl) (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ assoc) refl)
        (continuous cf (g ∘ hk) (pos∘ hk 0<η) (bnd l h) (bnd l′ h′)
          (within-resp (δδ k j ○ assoc ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ refl ⟨⟩∘)) refl refl w))
      where
      hk : E ⇒ Δ
      hk = k ∘ j
      wa : W (Ka ∘ hk) (a ∘ hk) 0#
      wa = within-resp refl refl (∘-0 hk) (within-stable hk (sq-bound a))
      wb : W (Kb ∘ hk) (b ∘ hk) 0#
      wb = within-resp refl refl (∘-0 hk) (within-stable hk (sq-bound b))
      bnd : ∀ {z : E ⇒ C} → (a ∘ k) ∘ j ≤ z → z ≤ (b ∘ k) ∘ j → W (K ∘ hk) z 0#
      bnd p q = within-resp (⟺ (∘-+ Ka Kb hk)) refl refl
                  (between-bound wa wb (≤-resp-≈ F assoc refl p) (≤-resp-≈ F refl assoc q))

    fin : ∀ {D E X} (k : D ⇒ Δ) (j : E ⇒ D) (j′ : X ⇒ E) (s : D ⇒ C) (x : E ⇒ C) {y : X ⇒ C} →
          f ∘ ⟨ (g ∘ k) ∘ (j ∘ j′) , y ⟩ < s ∘ (j ∘ j′) + ((η ∘ k) ∘ (j ∘ j′) + (η ∘ k) ∘ (j ∘ j′)) →
          s ∘ j < f ∘ ⟨ (g ∘ k) ∘ j , x ⟩ + (η ∘ k) ∘ j →
          f ∘ ⟨ g ∘ ((k ∘ j) ∘ j′) , y ⟩ < f ∘ ⟨ g ∘ ((k ∘ j) ∘ j′) , x ∘ j′ ⟩ + ε ∘ ((k ∘ j) ∘ j′)
    fin {X = X} k j j′ s x h₁ h₂ =
      combine (pos∘ hk 0<η) (⟺ (∘-+ _ _ hk ○ H.+-cong X (∘-+ _ _ hk) (∘-+ _ _ hk)) ○ (η4 ⟩∘⟨refl))
        (<-resp-≈ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (assoc′ k j j′ {z = g})) refl)
                  (H.+-cong X (⟺ assoc) (H.+-cong X ηe ηe)) h₁)
        (<-resp-≈ refl (∘-+ _ _ j′ ○ H.+-cong X (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (assoc ○ ⟺ (assoc′ k j j′ {z = g})) refl))
                                                (assoc ○ ηe))
                  (<-stable j′ h₂))
      where
      hk = (k ∘ j) ∘ j′
      ηe : (η ∘ k) ∘ (j ∘ j′) ≈ η ∘ hk
      ηe = ⟺ (assoc′ k j j′)
