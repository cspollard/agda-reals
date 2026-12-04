{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The supremum of a uniformly continuous function on [a, b]
-- (Bishop–Bridges, Constructive Analysis 2.4.4).
--
-- Cauchy completeness gives limits of sequences with a modulus that is
-- a morphism N ⇒ N, so the modulus of continuity is taken in Bishop's
-- form ω : Γ × N ⇒ N (UniformModulus): points of [a, b] within
-- 1/(ω k + 1) have values within 1/(k + 1). It may be given only
-- locally; a Lipschitz f has one (lipschitz-modulus).
--
-- s is the sup of f on [a, b] (IsSup) when it bounds every f y, y ∈ [a, b],
-- and for every ε > 0 locally some x ∈ [a, b] has s < f x + ε. Sups are
-- unique (sup-unique), so local sups descend (sup-descend).
--
-- Existence (sup-exists): locally Archimedes gives a natural L with
-- b ≤ a + L. On Γ × N, s n is the running max of f over the grid of
-- evt-core (Extreme) with error ε n = 1/(2n + 2), a mesh dd with
-- 2 dd = 1/(ω (2n + 1) + 1), and m steps with m dd = L. Then s is
-- regular, its limit is the sup (sup-core), and the local sups descend.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.Sup
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)

open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; +-mono-<-≤; <⇒0<-)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean; IsCauchyComplete; IsRegular; IsLimit)
open import Reals.Analysis.Within regular extensive pnno F
open import Reals.Analysis.Estimates regular extensive pnno F using (·-monoˡ-≤)
open import Reals.Analysis.Bridge regular extensive pnno F using (ι-·; ι-+; ι-suc; ι-nonneg; ι-mono; r-odd)
open import Reals.Analysis.Cauchy regular extensive pnno F using (small)
open import Reals.Analysis.Extreme regular extensive pnno F M using (evt-core)
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⁂∘⟨⟩; ⟨⟩∘; ⟨⟩-cong₂; ⁂∘⁂; ⁂-cong₂; project₁; project₂) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Cover using (Γ′; cover)

private
  variable
    Γ Δ : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

-- y lies in [a, b] at the stage g
In : (a b : Γ ⇒ C) (g : Δ ⇒ Γ) (y : Δ ⇒ C) → Set (o ⊔ ℓ ⊔ e)
In a b g y = a ∘ g ≤ y × y ≤ b ∘ g

------------------------------------------------------------------------
-- Moduli and sups

-- Bishop's modulus of uniform continuity on [a, b], as a morphism
record UniformModulus {Γ} (f : Γ ×ᶜ C ⇒ C) (a b : Γ ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
  field
    ω       : Γ ×ᶜ N ⇒ N
    uniform : ∀ {Δ} (g : Δ ⇒ Γ) (k : Δ ⇒ N) {x y : Δ ⇒ C} → In a b g x → In a b g y →
              W 1/[1+ ω ∘ ⟨ g , k ⟩ ] x y → W 1/[1+ k ] (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩)

record IsSup {Γ} (f : Γ ×ᶜ C ⇒ C) (a b s : Γ ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
  field
    upper  : ∀ {Δ} (g : Δ ⇒ Γ) {y : Δ ⇒ C} → In a b g y → f ∘ ⟨ g , y ⟩ ≤ s ∘ g
    approx : ∀ {Δ} (g : Δ ⇒ Γ) {ε : Δ ⇒ C} → 0# < ε →
             Locally (λ {E} (k : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ]
               (In a b (g ∘ k) x × s ∘ (g ∘ k) < f ∘ ⟨ g ∘ k , x ⟩ + ε ∘ k))

------------------------------------------------------------------------
-- Uniqueness, stability, descent

-- f ∘ (h ⁂ id) evaluated at ⟨ g , y ⟩
at-⁂ : ∀ {A B X Y} (f : Γ ×ᶜ Y ⇒ X) (h : A ⇒ Γ) (g : B ⇒ A) (y : B ⇒ Y) →
       (f ∘ (h ⁂ id)) ∘ ⟨ g , y ⟩ ≈ f ∘ ⟨ h ∘ g , y ⟩
at-⁂ f h g y = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

sup-resp : ∀ {f f′ : Γ ×ᶜ C ⇒ C} {a a′ b b′ s s′ : Γ ⇒ C} →
           f ≈ f′ → a ≈ a′ → b ≈ b′ → s ≈ s′ → IsSup f a b s → IsSup f′ a′ b′ s′
sup-resp {Γ} ef ea eb es p = record
  { upper  = λ g (l , h) → ≤-resp-≈ F (ef ⟩∘⟨refl) (es ⟩∘⟨refl)
               (IsSup.upper p g (≤-resp-≈ F (⟺ ea ⟩∘⟨refl) refl l , ≤-resp-≈ F refl (⟺ eb ⟩∘⟨refl) h))
  ; approx = λ g q → mapᴸ (λ k (x , (l , h) , lt) →
               x , (≤-resp-≈ F (ea ⟩∘⟨refl) refl l , ≤-resp-≈ F refl (eb ⟩∘⟨refl) h)
                 , <-resp-≈ (es ⟩∘⟨refl) (H.+-congʳ _ (ef ⟩∘⟨refl)) lt)
               (IsSup.approx p g q)
  }

module _ {f : Γ ×ᶜ C ⇒ C} {a b : Γ ⇒ C} where

  sup-unique : ∀ {s s′ : Γ ⇒ C} → IsSup f a b s → IsSup f a b s′ → s ≈ s′
  sup-unique {s} {s′} p p′ = ≤-antisym (le p p′) (le p′ p)
    where
    le : ∀ {s s′ : Γ ⇒ C} → IsSup f a b s → IsSup f a b s′ → s ≤ s′
    le {s} {s′} p p′ = mk≤ λ {Δ} g lt →
      runᴸ initial-descends
        (mapᴸ (λ {E} k (x , i , l) → <-irrefl (<-resp-≈ refl (eq g k) (<-≤-trans l
           (+-mono-≤ F (IsSup.upper p′ (g ∘ k) i) ≤-refl))))
        (IsSup.approx p g (<⇒0<- F lt)))
      where
      eq : ∀ {Δ E} (g : Δ ⇒ Γ) (k : E ⇒ Δ) → s′ ∘ (g ∘ k) + (s ∘ g - s′ ∘ g) ∘ k ≈ s ∘ (g ∘ k)
      eq {E = E} g k = H.+-congˡ E (∘-− _ _ k ○ H.+-cong E assoc (H.-‿cong E assoc))
                     ○ solve 2 (λ u v → v :+ (u :- v) := u) refl (s ∘ (g ∘ k)) (s′ ∘ (g ∘ k))
        where open RS E

  sup-stable : ∀ {s : Γ ⇒ C} (h : Δ ⇒ Γ) → IsSup f a b s →
               IsSup (f ∘ (h ⁂ id)) (a ∘ h) (b ∘ h) (s ∘ h)
  sup-stable {s = s} h p = record
    { upper  = λ g (l , u) → ≤-resp-≈ F (⟺ (at-⁂ f h g _)) sym-assoc
                 (IsSup.upper p (h ∘ g) (≤-resp-≈ F assoc refl l , ≤-resp-≈ F refl assoc u))
    ; approx = λ g q → mapᴸ (λ k (x , (l , u) , lt) →
                 x , (≤-resp-≈ F ((refl⟩∘⟨ assoc) ○ sym-assoc) refl l
                   , ≤-resp-≈ F refl ((refl⟩∘⟨ assoc) ○ sym-assoc) u)
                   , <-resp-≈ ((refl⟩∘⟨ assoc) ○ sym-assoc)
                              (H.+-congʳ _ ((refl⟩∘⟨ ⟨⟩-cong₂ assoc refl) ○ ⟺ (at-⁂ f h (g ∘ k) x))) lt)
                 (IsSup.approx p (h ∘ g) q)
    }

  -- a sup on a cover is a sup
  sup-local : ∀ {s : Γ ⇒ C} (c : Cover Γ) →
              IsSup (f ∘ (cover c ⁂ id)) (a ∘ cover c) (b ∘ cover c) (s ∘ cover c) → IsSup f a b s
  sup-local {s} c p = record
    { upper  = λ {Δ} g {y} (l , u) → let (d , m , E) = pullback-cover c g in
        ≤-local d (≤-resp-≈ F (at-⁂ f (cover c) m (y ∘ cover d) ○ (refl⟩∘⟨ (⟨⟩-cong₂ (⟺ E) refl ○ ⟺ ⟨⟩∘)) ○ sym-assoc)
                    (assoc ○ (refl⟩∘⟨ ⟺ E) ○ sym-assoc)
          (IsSup.upper p m (≤-resp-≈ F (lift a E) refl (≤-stable (cover d) l)
                           , ≤-resp-≈ F refl (lift b E) (≤-stable (cover d) u))))
    ; approx = λ {Δ} g {ε} q → let (d , m , E) = pullback-cover c g in
        fix d m E (IsSup.approx p m (<-resp-≈ (∘-0 (cover d)) refl (<-stable (cover d) q)))
    }
    where
    lift : ∀ {Δ D} {g : Δ ⇒ Γ} {cd : D ⇒ Δ} {m : D ⇒ Γ′ c} (x : Γ ⇒ C) →
           g ∘ cd ≈ cover c ∘ m → (x ∘ g) ∘ cd ≈ (x ∘ cover c) ∘ m
    lift x E = assoc ○ (refl⟩∘⟨ E) ○ sym-assoc
    fix : ∀ {Δ} {g : Δ ⇒ Γ} {ε : Δ ⇒ C} (d : Cover Δ) (m : Γ′ d ⇒ Γ′ c) → g ∘ cover d ≈ cover c ∘ m →
          Locally (λ {E} (k : E ⇒ Γ′ d) → Σ[ x ∈ E ⇒ C ]
            (In (a ∘ cover c) (b ∘ cover c) (m ∘ k) x
             × (s ∘ cover c) ∘ (m ∘ k) < (f ∘ (cover c ⁂ id)) ∘ ⟨ m ∘ k , x ⟩ + (ε ∘ cover d) ∘ k)) →
          Locally (λ {E} (k : E ⇒ Δ) → Σ[ x ∈ E ⇒ C ]
            (In a b (g ∘ k) x × s ∘ (g ∘ k) < f ∘ ⟨ g ∘ k , x ⟩ + ε ∘ k))
    fix {g = g} d m E (e ▸ (x , (l , u) , lt)) = (d ⊙ e) ▸
      (x , (≤-resp-≈ F (⟺ (lift′ a)) refl l , ≤-resp-≈ F refl (⟺ (lift′ a′)) u)
         , <-resp-≈ (⟺ (lift′ s)) (H.+-cong _ (at-⁂ f (cover c) (m ∘ cover e) x ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ E′) refl)) assoc) lt)
      where
      a′ = b
      E′ : g ∘ (cover d ∘ cover e) ≈ cover c ∘ (m ∘ cover e)
      E′ = sym-assoc ○ (E ⟩∘⟨refl) ○ assoc
      lift′ : ∀ (x : Γ ⇒ C) → x ∘ (g ∘ (cover d ∘ cover e)) ≈ (x ∘ cover c) ∘ (m ∘ cover e)
      lift′ x = (refl⟩∘⟨ E′) ○ sym-assoc

------------------------------------------------------------------------
-- Existence: the core, with a global modulus and a global bound
-- b ≤ a + L for a natural L

private
  -- x − y ≤ ε ⇔ x ≤ y + ε
  unshift : ∀ {x y ε : Γ ⇒ C} → x - y ≤ ε → x ≤ y + ε
  unshift {Γ} {x} {y} {ε} p = ≤-resp-≈ F (solve 2 (λ x y → (x :- y) :+ y := x) refl x y)
                                        (H.+-comm Γ ε y) (+-monoʳ-≤ F y p)
    where open RS Γ

  shift : ∀ {x y ε : Γ ⇒ C} → x ≤ y + ε → x - y ≤ ε
  shift {Γ} {x} {y} {ε} p = ≤-resp-≈ F refl (solve 2 (λ y ε → (y :+ ε) :- y := ε) refl y ε)
                                      (+-monoʳ-≤ F (- y) p)
    where open RS Γ

  -- x ≤ x + y for 0 ≤ y
  ≤-+ʳ : ∀ {x y : Γ ⇒ C} → 0# ≤ y → x ≤ x + y
  ≤-+ʳ {Γ} {x} p = ≤-resp-≈ F (H.+-identityʳ Γ x) refl (+-mono-≤ F ≤-refl p)

  pos∘ : ∀ {x : Γ ⇒ C} (h : Δ ⇒ Γ) → 0# < x → 0# < x ∘ h
  pos∘ h p = <-resp-≈ (∘-0 h) refl (<-stable h p)

  -- In an Archimedean field, x < y + 2/(n+1) for all n gives x ≤ y
  below : IsArchimedean F → ∀ {x y : Γ ⇒ C} →
          (∀ {Δ} (j : Δ ⇒ Γ) (n : Δ ⇒ N) → x ∘ j < y ∘ j + 2/[1+ n ]) → x ≤ y
  below arch {x} {y} p = mk≤ λ {Δ} j lt →
    runᴸ initial-descends
      (mapᴸ (λ {E} i (n , le) → <-irrefl (<-resp-≈ sym-assoc (eq j i)
         (<-≤-trans (p (j ∘ i) n) (+-monoˡ-≤ F (y ∘ (j ∘ i)) le))))
      (small arch (<⇒0<- F lt)))
    where
    eq : ∀ {Δ E} (j : Δ ⇒ _) (i : E ⇒ Δ) → y ∘ (j ∘ i) + (x ∘ j - y ∘ j) ∘ i ≈ (x ∘ j) ∘ i
    eq {E = E} j i = H.+-congˡ E (∘-− _ _ i ○ H.+-cong E assoc (H.-‿cong E assoc))
                   ○ solve 2 (λ u v → v :+ (u :- v) := u) refl (x ∘ (j ∘ i)) (y ∘ (j ∘ i)) ○ sym-assoc
      where open RS E

  -- moduli are stable
  um-stable : ∀ {Γ Δ} {f : Γ ×ᶜ C ⇒ C} {a b : Γ ⇒ C} (h : Δ ⇒ Γ) → UniformModulus f a b →
              UniformModulus (f ∘ (h ⁂ id)) (a ∘ h) (b ∘ h)
  um-stable {f = f} h U = record
    { ω = ω ∘ (h ⁂ id)
    ; uniform = λ g k {x} {y} (lx , hx) (ly , hy) wd →
        within-resp refl (⟺ (at-⁂ f h g x)) (⟺ (at-⁂ f h g y))
          (uniform (h ∘ g) k (≤-resp-≈ F assoc refl lx , ≤-resp-≈ F refl assoc hx)
                             (≤-resp-≈ F assoc refl ly , ≤-resp-≈ F refl assoc hy)
                             (within-resp (refl⟩∘⟨ at-⁂ ω h g k) refl refl wd))
    }
    where open UniformModulus U

  -- some x ∈ [a, b] has s < f x + ε, at the stage k
  Near : ∀ {Γ Δ} (f : Γ ×ᶜ C ⇒ C) (g : Δ ⇒ Γ) (a b s ε : Δ ⇒ C) {E : Obj} → E ⇒ Δ → Set (o ⊔ ℓ ⊔ e)
  Near f g a b s ε k = Σ[ x ∈ _ ⇒ C ] (a ∘ k ≤ x × x ≤ b ∘ k × s ∘ k < f ∘ ⟨ g ∘ k , x ⟩ + ε ∘ k)

  near-stable : ∀ {Γ Δ} {f : Γ ×ᶜ C ⇒ C} {g : Δ ⇒ Γ} {a b s ε : Δ ⇒ C} → Stable (Near f g a b s ε)
  near-stable {f = f} {g} {a} {b} {s} {ε} {k = k} {k′} j eq (x , l , u , lt) =
    x ∘ j , ≤-resp-≈ F (P a) refl (≤-stable j l) , ≤-resp-≈ F refl (P b) (≤-stable j u)
          , <-resp-≈ (P s) (∘-+ _ _ j ○ H.+-cong _ (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (P g) refl)) (P ε))
                     (<-stable j lt)
    where
    P : ∀ {X} (z : _ ⇒ X) → (z ∘ k) ∘ j ≈ z ∘ k′
    P z = assoc ○ (refl⟩∘⟨ eq)

module _ {f : Γ ×ᶜ C ⇒ C} {a b : Γ ⇒ C} (arch : IsArchimedean F) (cc : IsCauchyComplete F)
         (a≤b : a ≤ b) (U : UniformModulus f a b) (L : Γ ⇒ N) (bL : b ≤ a + ι ∘ L) where

  private
    open UniformModulus U

    A : Obj
    A = Γ ×ᶜ N

    -- ε n = 1/(2n + 2), with 2 ε n = 1/(n + 1)
    n′ : A ⇒ N
    n′ = ℕ.suc (π₂ ℕ.+ π₂)

    ε : A ⇒ C
    ε = 1/[1+ n′ ]

    -- the mesh dd, with 2 dd = 1/(ω (2n + 1) + 1)
    w w′ : A ⇒ N
    w  = ω ∘ ⟨ π₁ , n′ ⟩
    w′ = ℕ.suc (w ℕ.+ w)

    dd : A ⇒ C
    dd = 1/[1+ w′ ]

    -- the number of steps, m dd = L
    m : A ⇒ N
    m = (L ∘ π₁) ℕ.· ℕ.suc w′

    mdd : ι ∘ m · dd ≈ (ι ∘ L) ∘ π₁
    mdd = H.*-congʳ A (ι-· (L ∘ π₁) (ℕ.suc w′)) ○ H.*-assoc A _ _ _
        ○ H.*-congˡ A (inv-at w′) ○ H.*-identityʳ A _ ○ sym-assoc

    reach : b ∘ π₁ ≤ a ∘ π₁ + ι ∘ m · dd
    reach = ≤-resp-≈ F refl (∘-+ _ _ π₁ ○ H.+-congˡ A (⟺ mdd)) (≤-stable π₁ bL)

    cont : ∀ {E} (j : E ⇒ A) {x x′ : E ⇒ C} → (a ∘ π₁) ∘ j ≤ x → x ≤ (b ∘ π₁) ∘ j →
           (a ∘ π₁) ∘ j ≤ x′ → x′ ≤ (b ∘ π₁) ∘ j →
           W (dd ∘ j + dd ∘ j) x x′ → W (ε ∘ j) (f ∘ ⟨ π₁ ∘ j , x ⟩) (f ∘ ⟨ π₁ ∘ j , x′ ⟩)
    cont j l u l′ u′ wd =
      within-resp (⟺ assoc) refl refl
        (uniform (π₁ ∘ j) (n′ ∘ j) (≤-resp-≈ F assoc refl l , ≤-resp-≈ F refl assoc u)
                                   (≤-resp-≈ F assoc refl l′ , ≤-resp-≈ F refl assoc u′)
          (within-resp (⟺ (∘-+ _ _ j) ○ (r-odd w ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ pullʳ ⟨⟩∘)) refl refl wd))

    core = evt-core {f = f} π₁ {a ∘ π₁} {b ∘ π₁} {ε} {dd} m (≤-stable π₁ a≤b) (r-pos n′) (r-pos w′) reach cont

    -- the sequence of grid maxima
    s : A ⇒ C
    s = proj₁ core

    up : ∀ {E} (j : E ⇒ A) {y : E ⇒ C} → (a ∘ π₁) ∘ j ≤ y → y ≤ (b ∘ π₁) ∘ j →
         f ∘ ⟨ π₁ ∘ j , y ⟩ < s ∘ j + (ε ∘ j + ε ∘ j)
    up = proj₁ (proj₂ core)

    att : Locally (Near f π₁ (a ∘ π₁) (b ∘ π₁) s ε)
    att = proj₂ (proj₂ core)

    ε-at : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → ε ∘ ⟨ g , n ⟩ ≈ 1/[1+ ℕ.suc (n ℕ.+ n) ]
    ε-at g n = assoc ○ (refl⟩∘⟨ pullʳ (ℕ.∘-+ π₂ π₂ _ ○ ℕ.+-cong project₂ project₂))

    two-ε : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → ε ∘ ⟨ g , n ⟩ + ε ∘ ⟨ g , n ⟩ ≈ 1/[1+ n ]
    two-ε {Δ} g n = H.+-cong Δ (ε-at g n) (ε-at g n) ○ r-odd n

    ε≤ : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → ε ∘ ⟨ g , n ⟩ ≤ 1/[1+ n ]
    ε≤ g n = ≤-resp-≈ F refl (two-ε g n) (≤-+ʳ (<⇒≤ (pos∘ ⟨ g , n ⟩ (r-pos n′))))

    -- s at one index is below s at another plus 2 ε + ε
    step : ∀ {Δ} (h₁ h₂ : Δ ⇒ A) → π₁ ∘ h₁ ≈ π₁ ∘ h₂ →
           s ∘ h₁ ≤ s ∘ h₂ + ((ε ∘ h₂ + ε ∘ h₂) + ε ∘ h₁)
    step {Δ} h₁ h₂ e = go (restrictᴸ near-stable h₁ att)
      where
      go : Locally (λ j → Near f π₁ (a ∘ π₁) (b ∘ π₁) s ε (h₁ ∘ j)) →
           s ∘ h₁ ≤ s ∘ h₂ + ((ε ∘ h₂ + ε ∘ h₂) + ε ∘ h₁)
      go (c ▸ (x , l , u , lt)) = ≤-local c (≤-resp-≈ F sym-assoc (H.+-assoc _ _ _ _ ○ ⟺ R)
                                   (<⇒≤ (<-trans lt′ (+-mono-<-≤ F fy ≤-refl))))
        where
        k = cover c
        k₁ = h₁ ∘ k
        k₂ = h₂ ∘ k
        e′ : π₁ ∘ k₁ ≈ π₁ ∘ k₂
        e′ = sym-assoc ○ (e ⟩∘⟨refl) ○ assoc
        ab : ∀ (z : Γ ⇒ C) → (z ∘ π₁) ∘ k₁ ≈ (z ∘ π₁) ∘ k₂
        ab z = assoc ○ (refl⟩∘⟨ e′) ○ sym-assoc
        fy : f ∘ ⟨ π₁ ∘ k₂ , x ⟩ < s ∘ k₂ + (ε ∘ k₂ + ε ∘ k₂)
        fy = up k₂ (≤-resp-≈ F (ab a) refl l) (≤-resp-≈ F refl (ab b) u)
        lt′ : s ∘ k₁ < f ∘ ⟨ π₁ ∘ k₂ , x ⟩ + ε ∘ k₁
        lt′ = <-resp-≈ refl (H.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ e′ refl)) lt
        R : (s ∘ h₂ + ((ε ∘ h₂ + ε ∘ h₂) + ε ∘ h₁)) ∘ k ≈ s ∘ k₂ + ((ε ∘ k₂ + ε ∘ k₂) + ε ∘ k₁)
        R = ∘-+ _ _ k ○ H.+-cong _ assoc (∘-+ _ _ k ○ H.+-cong _ (∘-+ _ _ k ○ H.+-cong _ assoc assoc) assoc)

    bound : ∀ {Δ} (g : Δ ⇒ Γ) (m n : Δ ⇒ N) → s ∘ ⟨ g , m ⟩ - s ∘ ⟨ g , n ⟩ ≤ 1/[1+ n ] + 1/[1+ m ]
    bound g m n = shift (≤-trans (step ⟨ g , m ⟩ ⟨ g , n ⟩ (project₁ ○ ⟺ project₁))
                          (+-monoˡ-≤ F _ (+-mono-≤ F (≤-resp-≈ F refl (two-ε g n) ≤-refl) (ε≤ g m))))

    reg : IsRegular F s
    reg = record { modulus = λ g m n →
      mkWithin (≤-resp-≈ F refl (H.+-comm _ _ _) (bound g m n)) (bound g n m) }

    module _ {D} (k : D ⇒ Γ) (l : D ⇒ C) (lim : IsLimit F (s ∘ (k ⁂ id)) l) where

      conv : ∀ {E} (h : E ⇒ D) (n : E ⇒ N) → W 1/[1+ n ] (s ∘ ⟨ k ∘ h , n ⟩) (l ∘ h)
      conv h n = within-resp refl (at-⁂ s k h n) refl (IsLimit.converges lim h n)

      ub : ∀ {E} (h : E ⇒ D) {y} → In (a ∘ k) (b ∘ k) h y → (n : E ⇒ N) →
           f ∘ ⟨ k ∘ h , y ⟩ < l ∘ h + 2/[1+ n ]
      ub h (lo , hi) n =
        <-resp-≈ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ refl) (H.+-assoc _ _ _ _)
          (<-≤-trans (<-resp-≈ refl (H.+-congˡ _ (two-ε (k ∘ h) n)) fy)
                     (+-monoʳ-≤ F _ (unshift (Within.upper (conv h n)))))
        where
        E₁ : ∀ (z : Γ ⇒ C) → (z ∘ k) ∘ h ≈ (z ∘ π₁) ∘ ⟨ k ∘ h , n ⟩
        E₁ z = assoc ○ ⟺ (pullʳ project₁)
        fy = up ⟨ k ∘ h , n ⟩ (≤-resp-≈ F (E₁ a) refl lo) (≤-resp-≈ F refl (E₁ b) hi)

      is-sup : IsSup (f ∘ (k ⁂ id)) (a ∘ k) (b ∘ k) l
      is-sup = record
        { upper  = λ g {y} (lo , hi) → ≤-resp-≈ F (⟺ (at-⁂ f k g y)) refl
            (below arch λ j n → <-resp-≈ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ assoc) refl ○ ⟺ (pullʳ ⟨⟩∘)) (H.+-congʳ _ (⟺ assoc))
              (ub (g ∘ j) (≤-resp-≈ F assoc refl (≤-stable j lo) , ≤-resp-≈ F refl assoc (≤-stable j hi)) n))
        ; approx = λ g {ε₀} q → small arch q >>=ᴸ λ i (n , le) →
            mapᴸ (λ j (x , lo , hi , lt) → appr g i j n le x lo hi lt)
                 (restrictᴸ near-stable ⟨ k ∘ (g ∘ i) , n ⟩ att)
        }
        where
        appr : ∀ {E X Y} (g : E ⇒ D) {ε₀ : E ⇒ C} (i : X ⇒ E) (j : Y ⇒ X) (n : X ⇒ N) →
               2/[1+ n ] ≤ ε₀ ∘ i → (x : Y ⇒ C) →
               (a ∘ π₁) ∘ (⟨ k ∘ (g ∘ i) , n ⟩ ∘ j) ≤ x → x ≤ (b ∘ π₁) ∘ (⟨ k ∘ (g ∘ i) , n ⟩ ∘ j) →
               s ∘ (⟨ k ∘ (g ∘ i) , n ⟩ ∘ j) < f ∘ ⟨ π₁ ∘ (⟨ k ∘ (g ∘ i) , n ⟩ ∘ j) , x ⟩ + ε ∘ (⟨ k ∘ (g ∘ i) , n ⟩ ∘ j) →
               Σ[ x ∈ Y ⇒ C ] (In (a ∘ k) (b ∘ k) (g ∘ (i ∘ j)) x
                 × l ∘ (g ∘ (i ∘ j)) < (f ∘ (k ⁂ id)) ∘ ⟨ g ∘ (i ∘ j) , x ⟩ + ε₀ ∘ (i ∘ j))
        appr {Y = Y} g {ε₀} i j n le x lo hi lt =
          x , (≤-resp-≈ F (AB a) refl lo , ≤-resp-≈ F refl (AB b) hi)
            , <-resp-≈ refl (H.+-congʳ Y Feq) (≤-<-trans step1 (<-≤-trans (+-mono-<-≤ F lt ≤-refl) step3))
          where
          G = g ∘ (i ∘ j)
          h = ⟨ k ∘ (g ∘ i) , n ⟩
          K : π₁ ∘ (h ∘ j) ≈ k ∘ G
          K = pullˡ project₁ ○ assoc ○ (refl⟩∘⟨ assoc)
          AB : ∀ (z : Γ ⇒ C) → (z ∘ π₁) ∘ (h ∘ j) ≈ (z ∘ k) ∘ G
          AB z = assoc ○ (refl⟩∘⟨ K) ○ sym-assoc
          HJ : h ∘ j ≈ ⟨ k ∘ G , n ∘ j ⟩
          HJ = ⟨⟩∘ ○ ⟨⟩-cong₂ (assoc ○ (refl⟩∘⟨ assoc)) refl
          Feq : f ∘ ⟨ π₁ ∘ (h ∘ j) , x ⟩ ≈ (f ∘ (k ⁂ id)) ∘ ⟨ G , x ⟩
          Feq = (refl⟩∘⟨ ⟨⟩-cong₂ K refl) ○ ⟺ (at-⁂ f k G x)
          step1 : l ∘ G ≤ s ∘ (h ∘ j) + 1/[1+ n ∘ j ]
          step1 = ≤-resp-≈ F refl (H.+-congʳ Y (refl⟩∘⟨ ⟺ HJ)) (unshift (Within.lower (conv G (n ∘ j))))
          ε≤′ : ε ∘ (h ∘ j) ≤ 1/[1+ n ∘ j ]
          ε≤′ = ≤-resp-≈ F (refl⟩∘⟨ ⟺ HJ) refl (ε≤ (k ∘ G) (n ∘ j))
          le′ : 1/[1+ n ∘ j ] + 1/[1+ n ∘ j ] ≤ ε₀ ∘ (i ∘ j)
          le′ = ≤-resp-≈ F (∘-+ _ _ j ○ H.+-cong Y assoc assoc) assoc (≤-stable j le)
          step3 : (f ∘ ⟨ π₁ ∘ (h ∘ j) , x ⟩ + ε ∘ (h ∘ j)) + 1/[1+ n ∘ j ] ≤ f ∘ ⟨ π₁ ∘ (h ∘ j) , x ⟩ + ε₀ ∘ (i ∘ j)
          step3 = ≤-resp-≈ F (⟺ (H.+-assoc Y _ _ _)) refl
                    (+-monoˡ-≤ F _ (≤-trans (+-monoʳ-≤ F _ ε≤′) le′))

  sup-core : Locally (λ k → Σ[ l ∈ _ ⇒ C ] IsSup (f ∘ (k ⁂ id)) (a ∘ k) (b ∘ k) l)
  sup-core = mapᴸ (λ k (l , lim) → l , is-sup k l lim) (IsCauchyComplete.limit cc s reg)

-- (a fresh block: sup-descend uses sup-unique and sup-stable at other f, a, b)
module _ {f : Γ ×ᶜ C ⇒ C} {a b : Γ ⇒ C} where

  sup-descend : Locally (λ k → Σ[ s ∈ _ ⇒ C ] IsSup (f ∘ (k ⁂ id)) (a ∘ k) (b ∘ k) s) →
                Σ[ s ∈ Γ ⇒ C ] IsSup f a b s
  sup-descend (c ▸ (s , p)) = proj₁ d , sup-local c (sup-resp refl refl refl (⟺ (proj₂ d)) p)
    where
    cc = cover c
    X : ∀ {D} (h : D ⇒ Γ′ c) → (f ∘ (cc ⁂ id)) ∘ (h ⁂ id) ≈ f ∘ ((cc ∘ h) ⁂ id)
    X h = assoc ○ (refl⟩∘⟨ (⁂∘⁂ ○ ⁂-cong₂ refl identity²))
    St : ∀ {D} (h : D ⇒ Γ′ c) → IsSup (f ∘ ((cc ∘ h) ⁂ id)) (a ∘ (cc ∘ h)) (b ∘ (cc ∘ h)) (s ∘ h)
    St h = sup-resp (X h) assoc assoc refl (sup-stable h p)
    d : Σ[ y ∈ Γ ⇒ C ] y ∘ cc ≈ s
    d = descend c s λ h g eq →
      sup-unique (St h) (sup-resp (refl⟩∘⟨ ⁂-cong₂ (⟺ eq) refl) (refl⟩∘⟨ ⟺ eq) (refl⟩∘⟨ ⟺ eq) refl (St g))

------------------------------------------------------------------------
-- Existence

  sup-exists : IsArchimedean F → IsCauchyComplete F → a ≤ b →
               Locally (λ k → UniformModulus (f ∘ (k ⁂ id)) (a ∘ k) (b ∘ k)) →
               Σ[ s ∈ Γ ⇒ C ] IsSup f a b s
  sup-exists arch cc a≤b um = sup-descend (um >>=ᴸ λ k U →
    IsArchimedean.archimedean arch (b ∘ k - a ∘ k) >>=ᴸ λ k′ (L , lt) →
      mapᴸ (λ j (l , p) → l , sup-resp (Xf k k′ j) (A3 a k k′ j) (A3 b k k′ j) refl p)
        (sup-core arch cc (≤-stable k′ (≤-stable k a≤b)) (um-stable k′ U) L
                  (unshift (≤-resp-≈ F (∘-− _ _ k′) refl (<⇒≤ lt)))))
    where
    A3 : ∀ {X Y Z} (z : Γ ⇒ C) (k : X ⇒ Γ) (k′ : Y ⇒ X) (j : Z ⇒ Y) → ((z ∘ k) ∘ k′) ∘ j ≈ z ∘ (k ∘ (k′ ∘ j))
    A3 z k k′ j = assoc ○ assoc
    Xf : ∀ {X Y Z} (k : X ⇒ Γ) (k′ : Y ⇒ X) (j : Z ⇒ Y) →
         ((f ∘ (k ⁂ id)) ∘ (k′ ⁂ id)) ∘ (j ⁂ id) ≈ f ∘ ((k ∘ (k′ ∘ j)) ⁂ id)
    Xf k k′ j = assoc ○ assoc ○ (refl⟩∘⟨ ((refl⟩∘⟨ ⁂∘⁂) ○ ⁂∘⁂ ○ ⁂-cong₂ refl (identityˡ ○ identity²)))

  -- a Lipschitz f has a modulus: ω k = L′ (k + 1) for a natural L′ > L
  lipschitz-modulus : IsArchimedean F → (L : Γ ⇒ C) →
    (∀ {Δ} (g : Δ ⇒ Γ) {δ x y : Δ ⇒ C} → In a b g x → In a b g y → W δ x y →
       W (δ · L ∘ g) (f ∘ ⟨ g , x ⟩) (f ∘ ⟨ g , y ⟩)) →
    Locally (λ k → UniformModulus (f ∘ (k ⁂ id)) (a ∘ k) (b ∘ k))
  lipschitz-modulus arch L lip = mapᴸ (λ k (L′ , lt) → at k L′ lt) (IsArchimedean.archimedean arch L)
    where
    at : ∀ {D} (k : D ⇒ Γ) (L′ : D ⇒ N) → L ∘ k < ι ∘ L′ → UniformModulus (f ∘ (k ⁂ id)) (a ∘ k) (b ∘ k)
    at {D} k L′ lt = record { ω = ((L′ ∘ π₁) ℕ.· ℕ.suc π₂) ℕ.+ π₂ ; uniform = uni }
      where
      uni : ∀ {E} (g : E ⇒ D) (n : E ⇒ N) {x y : E ⇒ C} → In (a ∘ k) (b ∘ k) g x → In (a ∘ k) (b ∘ k) g y →
            W 1/[1+ (((L′ ∘ π₁) ℕ.· ℕ.suc π₂) ℕ.+ π₂) ∘ ⟨ g , n ⟩ ] x y →
            W 1/[1+ n ] ((f ∘ (k ⁂ id)) ∘ ⟨ g , x ⟩) ((f ∘ (k ⁂ id)) ∘ ⟨ g , y ⟩)
      uni {E} g n {x} {y} (lx , hx) (ly , hy) wd =
        within-resp refl (⟺ (at-⁂ f k g x)) (⟺ (at-⁂ f k g y))
          (within-mono key (lip (k ∘ g) (≤-resp-≈ F assoc refl lx , ≤-resp-≈ F refl assoc hx)
                                        (≤-resp-≈ F assoc refl ly , ≤-resp-≈ F refl assoc hy)
                                        (within-resp (refl⟩∘⟨ Ωeq) refl refl wd)))
        where
        open RS E
        P = L′ ∘ g
        Ω = (P ℕ.· ℕ.suc n) ℕ.+ n
        Ωeq : (((L′ ∘ π₁) ℕ.· ℕ.suc π₂) ℕ.+ π₂) ∘ ⟨ g , n ⟩ ≈ Ω
        Ωeq = ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-· _ _ _ ○ ℕ.·-cong (pullʳ project₁) (pullʳ project₂)) project₂
        -- ι (Ω + 1) = ι (P + 1) ι (n + 1)
        mult : ι ∘ ℕ.suc Ω ≈ ι ∘ ℕ.suc P · ι ∘ ℕ.suc n
        mult = ι-suc Ω ○ H.+-congʳ E (ι-+ _ _ ○ H.+-congʳ E (ι-· P (ℕ.suc n) ○ H.*-congˡ E (ι-suc n)))
             ○ solve 2 (λ p q → (p :* (q :+ con (+ 1)) :+ q) :+ con (+ 1) := (p :+ con (+ 1)) :* (q :+ con (+ 1)))
                     refl (ι ∘ P) (ι ∘ n)
             ○ ⟺ (H.*-cong E (ι-suc P) (ι-suc n))
        r = 1/[1+ Ω ]
        δp : r · ι ∘ ℕ.suc P ≈ 1/[1+ n ]
        δp = ⟺ (H.*-identityʳ E _) ○ H.*-congˡ E (⟺ (inv-at n))
           ○ solve 4 (λ d p q r → (d :* p) :* (q :* r) := ((p :* q) :* d) :* r) refl r (ι ∘ ℕ.suc P) (ι ∘ ℕ.suc n) 1/[1+ n ]
           ○ H.*-congʳ E (H.*-congʳ E (⟺ mult) ○ inv-at Ω) ○ H.*-identityˡ E _
        L≤ : L ∘ (k ∘ g) ≤ ι ∘ ℕ.suc P
        L≤ = ≤-trans (≤-resp-≈ F assoc assoc (<⇒≤ (<-stable g lt)))
                     (≤-resp-≈ F refl (refl⟩∘⟨ (ℕ.+-sucʳ P ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ P))) (ι-mono P (ℕ.suc ℕ.zero)))
        key : 1/[1+ Ω ] · L ∘ (k ∘ g) ≤ 1/[1+ n ]
        key = ≤-resp-≈ F refl δp (·-monoˡ-≤ (<⇒≤ (r-pos Ω)) L≤)
