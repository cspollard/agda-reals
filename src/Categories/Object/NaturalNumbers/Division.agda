{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Division with remainder on a PNNO in a regular extensive category.
--
-- divmod (d , n) = (n div (d + 1) , n mod (d + 1)), by recursion on n.
-- It is correct (n = q (d + 1) + r with r ≤ d) and these properties
-- determine q and r. Scaling n and d + 1 by the same positive factor
-- keeps the quotient and scales the remainder.
--
-- Equations are proved by induction (`by-ind`, which, unlike `by-cases`,
-- passes the inductive hypothesis) and by gluing over the cover that a
-- boolean or a comparison splits the stage into (`by-𝟚`, `glue-≈`).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.NaturalNumbers.Division
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi⇒Epi)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.NaturalNumbers.Order regular extensive pnno

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂)
  renaming (_×_ to _×ᶜ_)
open Cocartesian (Extensive.cocartesian extensive) using (∘[]; []-cong₂)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ A X : Obj

------------------------------------------------------------------------
-- Proof principles

-- An equation holds if it holds on both pieces of a cover.
glue-≈ : ∀ {f g : Γ ⇒ X} (c : BinaryCover Γ) →
         f ∘ e₁ c ≈ g ∘ e₁ c → f ∘ e₂ c ≈ g ∘ e₂ c → f ≈ g
glue-≈ {f = f} {g} c p q =
  RegularEpi⇒Epi (BinaryCover.covers c) f g (∘[] ○ []-cong₂ p q ○ ⟺ ∘[])

-- Any equation holds at an initial stage.
initial-≈ : ∀ {f g : Γ ⇒ X} → IsInitial Γ → f ≈ g
initial-≈ {f = f} {g} i = IsInitial.!-unique₂ i f g

-- Case analysis on a boolean.
by-𝟚 : ∀ (b : Γ ⇒ 𝟚) {f g : Γ ⇒ X} →
       (∀ {Δ} (h : Δ ⇒ Γ) → b ∘ h ≈ true → f ∘ h ≈ g ∘ h) →
       (∀ {Δ} (h : Δ ⇒ Γ) → b ∘ h ≈ false → f ∘ h ≈ g ∘ h) →
       f ≈ g
by-𝟚 b {f} {g} ht hf = go (split b)
  where
  go : Σ[ c ∈ BinaryCover _ ] (b ∘ e₁ c ≈ true × b ∘ e₂ c ≈ false) → f ≈ g
  go (c , t , u) = glue-≈ c (ht (e₁ c) t) (hf (e₂ c) u)

-- Induction, with the inductive hypothesis.
by-ind : ∀ (F G : ∀ {Δ} → Δ ⇒ A → Δ ⇒ N → Δ ⇒ X) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → F π₁ π₂ ∘ ⟨ a , n ⟩ ≈ F a n) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → G π₁ π₂ ∘ ⟨ a , n ⟩ ≈ G a n) →
  (∀ {Δ} (a : Δ ⇒ A) → F a zero ≈ G a zero) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → F a n ≈ G a n → F a (suc n) ≈ G a (suc n)) →
  ∀ (a : Γ ⇒ A) (n : Γ ⇒ N) → F a n ≈ G a n
by-ind F G natF natG hz hs a n =
  ⟺ (natF a n)
  ○ (N-ind {u = F π₁ π₂} {v = G π₁ π₂}
       (λ b → natF b zero ○ hz b ○ ⟺ (natG b zero))
       (λ b m ih → natF b (suc m) ○ hs b m (⟺ (natF b m) ○ ih ○ natG b m)
                   ○ ⟺ (natG b (suc m))) ⟩∘⟨refl)
  ○ natG a n

------------------------------------------------------------------------
-- Cases

module _ {b : Γ ⇒ 𝟚} {x y : Γ ⇒ X} where

  if-at-true : ∀ {h : Δ ⇒ Γ} → b ∘ h ≈ true → (if b then x else y) ∘ h ≈ x ∘ h
  if-at-true t = ∘-if b x y _ ○ if-cong t refl refl ○ if-true _ _

  if-at-false : ∀ {h : Δ ⇒ Γ} → b ∘ h ≈ false → (if b then x else y) ∘ h ≈ y ∘ h
  if-at-false u = ∘-if b x y _ ○ if-cong u refl refl ○ if-false _ _

if-same : ∀ (b : Γ ⇒ 𝟚) (x : Γ ⇒ X) → if b then x else x ≈ x
if-same b x = by-𝟚 b (λ h t → if-at-true t) (λ h u → if-at-false u)

-- A binary operation applied to two cases on the same boolean.
if-op : ∀ {Y Z} (f : Y ×ᶜ Z ⇒ X) (b : Γ ⇒ 𝟚) (x y : Γ ⇒ Y) (x′ y′ : Γ ⇒ Z) →
        f ∘ ⟨ if b then x else y , if b then x′ else y′ ⟩
          ≈ if b then f ∘ ⟨ x , x′ ⟩ else (f ∘ ⟨ y , y′ ⟩)
if-op f b x y x′ y′ = by-𝟚 b
  (λ h t → pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (if-at-true t) (if-at-true t))
           ○ ⟺ (pullʳ ⟨⟩∘) ○ ⟺ (if-at-true t))
  (λ h u → pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (if-at-false u) (if-at-false u))
           ○ ⟺ (pullʳ ⟨⟩∘) ○ ⟺ (if-at-false u))

-- In the true case of x ≟ y, x may be replaced by y.
if-≟-subst : ∀ (F : A ×ᶜ N ⇒ X) (a : Γ ⇒ A) (x y : Γ ⇒ N) (w : Γ ⇒ X) →
  if x ≟ y then F ∘ ⟨ a , x ⟩ else w ≈ if x ≟ y then F ∘ ⟨ a , y ⟩ else w
if-≟-subst F a x y w = by-𝟚 (x ≟ y)
  (λ h t → if-at-true t ○ pullʳ ⟨⟩∘
           ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (to ≟-correct (⟺ (pullʳ ⟨⟩∘) ○ t)))
           ○ ⟺ (pullʳ ⟨⟩∘) ○ ⟺ (if-at-true t))
  (λ h u → if-at-false u ○ ⟺ (if-at-false u))

------------------------------------------------------------------------
-- Some order lemmas

≤-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ N} → x ≈ x′ → y ≈ y′ → x ≤ y → x′ ≤ y′
≤-resp-≈ p q = ⊩-resp-≈ {φ = Leₛ} (⟨⟩-cong₂ p q)

≤-+ʳ : ∀ (x y : Γ ⇒ N) → x ≤ x + y
≤-+ʳ x y = from ≤-correct (+-cong refl (∸-cong (+-comm x y) refl ○ +-∸ y x))

+-cancelʳ-≤ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x + z ≤ y + z → x ≤ y
+-cancelʳ-≤ {x = x} {y} z p = from ≤⇔∸≈zero (⟺ (+-∸-+ x y z) ○ to ≤⇔∸≈zero p)

+-cancelˡ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → z + x ≈ z + y → x ≈ y
+-cancelˡ {x = x} {y} z p = +-cancelʳ z (+-comm x z ○ p ○ +-comm z y)

------------------------------------------------------------------------
-- Division with remainder

-- (d , n) ↦ (n div (d + 1) , n mod (d + 1)).
divmod : N ×ᶜ N ⇒ N ×ᶜ N
divmod = rec ⟨ zero , zero ⟩
  (if π₁ ≟ π₂ ∘ π₂ then ⟨ suc (π₁ ∘ π₂) , zero ⟩ else ⟨ π₁ ∘ π₂ , suc (π₂ ∘ π₂) ⟩)

quot rem : (d n : Γ ⇒ N) → Γ ⇒ N
quot d n = π₁ ∘ divmod ∘ ⟨ d , n ⟩
rem  d n = π₂ ∘ divmod ∘ ⟨ d , n ⟩

quot-∘ : ∀ (d n : Γ ⇒ N) (g : Δ ⇒ Γ) → quot d n ∘ g ≈ quot (d ∘ g) (n ∘ g)
quot-∘ d n g = assoc ○ (refl⟩∘⟨ pullʳ ⟨⟩∘)

rem-∘ : ∀ (d n : Γ ⇒ N) (g : Δ ⇒ Γ) → rem d n ∘ g ≈ rem (d ∘ g) (n ∘ g)
rem-∘ d n g = assoc ○ (refl⟩∘⟨ pullʳ ⟨⟩∘)

quot-cong : ∀ {d d′ n n′ : Γ ⇒ N} → d ≈ d′ → n ≈ n′ → quot d n ≈ quot d′ n′
quot-cong p q = refl⟩∘⟨ refl⟩∘⟨ ⟨⟩-cong₂ p q

rem-cong : ∀ {d d′ n n′ : Γ ⇒ N} → d ≈ d′ → n ≈ n′ → rem d n ≈ rem d′ n′
rem-cong p q = refl⟩∘⟨ refl⟩∘⟨ ⟨⟩-cong₂ p q

private
  -- At the generic element.
  quot-nat : ∀ (d n : Γ ⇒ N) → quot π₁ π₂ ∘ ⟨ d , n ⟩ ≈ quot d n
  quot-nat d n = quot-∘ π₁ π₂ ⟨ d , n ⟩ ○ quot-cong project₁ project₂

  rem-nat : ∀ (d n : Γ ⇒ N) → rem π₁ π₂ ∘ ⟨ d , n ⟩ ≈ rem d n
  rem-nat d n = rem-∘ π₁ π₂ ⟨ d , n ⟩ ○ rem-cong project₁ project₂

divmod-zero : ∀ (d : Γ ⇒ N) → divmod ∘ ⟨ d , zero ⟩ ≈ ⟨ zero , zero ⟩
divmod-zero d = rec-zero d ○ ⟨⟩∘ ○ ⟨⟩-cong₂ (∘-zero d) (∘-zero d)

quot-zero : ∀ (d : Γ ⇒ N) → quot d zero ≈ zero
quot-zero d = (refl⟩∘⟨ divmod-zero d) ○ project₁

rem-zero : ∀ (d : Γ ⇒ N) → rem d zero ≈ zero
rem-zero d = (refl⟩∘⟨ divmod-zero d) ○ project₂

divmod-suc : ∀ (d n : Γ ⇒ N) →
  divmod ∘ ⟨ d , suc n ⟩
    ≈ if d ≟ rem d n then ⟨ suc (quot d n) , zero ⟩ else ⟨ quot d n , suc (rem d n) ⟩
divmod-suc d n =
  rec-suc d n ○ ∘-if _ _ _ _
  ○ if-cong (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (pullʳ project₂)))
            (⟨⟩∘ ○ ⟨⟩-cong₂ (assoc ○ (refl⟩∘⟨ pullʳ project₂)) (∘-zero _))
            (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₂) (assoc ○ (refl⟩∘⟨ pullʳ project₂)))

quot-suc : ∀ (d n : Γ ⇒ N) →
  quot d (suc n) ≈ if d ≟ rem d n then suc (quot d n) else quot d n
quot-suc d n = (refl⟩∘⟨ divmod-suc d n) ○ if-∘ π₁ _ _ _ ○ if-cong refl project₁ project₁

rem-suc : ∀ (d n : Γ ⇒ N) →
  rem d (suc n) ≈ if d ≟ rem d n then zero else suc (rem d n)
rem-suc d n = (refl⟩∘⟨ divmod-suc d n) ○ if-∘ π₂ _ _ _ ○ if-cong refl project₂ project₂

------------------------------------------------------------------------
-- Correctness

divmod-correct : ∀ (d n : Γ ⇒ N) → quot d n · suc d + rem d n ≈ n
divmod-correct = by-ind {A = N}
  (λ d n → quot d n · suc d + rem d n) (λ d n → n)
  (λ d n → ∘-+ _ _ _ ○ +-cong (∘-· _ _ _ ○ ·-cong (quot-nat d n) (∘-suc _ _ ○ (refl⟩∘⟨ project₁)))
                               (rem-nat d n))
  (λ d n → project₂)
  (λ d → +-cong (·-cong (quot-zero d) refl ○ ·-zeroˡ _) (rem-zero d) ○ +-zeroʳ zero)
  step
  where
  step : ∀ {Δ} (d n : Δ ⇒ N) → quot d n · suc d + rem d n ≈ n →
         quot d (suc n) · suc d + rem d (suc n) ≈ suc n
  step {Δ} d n ih = begin
    quot d (suc n) · suc d + rem d (suc n)
      ≈⟨ +-cong (·-cong (quot-suc d n) (⟺ (if-same b (suc d)))) (rem-suc d n) ⟩
    (if b then suc q else q) · (if b then suc d else suc d) + (if b then zero else suc r)
      ≈⟨ +-cong (if-op mul b _ _ _ _) refl ○ if-op add b _ _ _ _ ⟩
    if b then suc q · suc d + zero else (q · suc d + suc r)
      ≈⟨ if-cong refl (+-zeroʳ _ ○ ·-sucˡ q (suc d)) refl ⟩
    if b then q · suc d + suc d else (q · suc d + suc r)
      ≈⟨ if-cong refl (⟺ (Fx d)) refl ○ if-≟-subst F (q · suc d) d r _
         ○ if-cong refl (Fx r) refl ⟩
    if b then q · suc d + suc r else (q · suc d + suc r)
      ≈⟨ if-same b _ ⟩
    q · suc d + suc r                 ≈⟨ +-sucʳ _ _ ⟩
    suc (q · suc d + r)               ≈⟨ refl⟩∘⟨ ih ⟩
    suc n                             ∎
    where
    q = quot d n
    r = rem d n
    b = d ≟ r
    F : N ×ᶜ N ⇒ N
    F = add ∘ ⟨ π₁ , s ∘ π₂ ⟩
    Fx : ∀ (x : Δ ⇒ N) → F ∘ ⟨ q · suc d , x ⟩ ≈ q · suc d + suc x
    Fx x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂))

rem-≤ : ∀ (d n : Γ ⇒ N) → rem d n ≤ d
rem-≤ d n = from ≤-correct (by-ind {A = N}
  (λ d n → rem d n + (d ∸ rem d n)) (λ d n → d)
  (λ d n → ∘-+ _ _ _ ○ +-cong (rem-nat d n) (∘-∸ _ _ _ ○ ∸-cong project₁ (rem-nat d n)))
  (λ d n → project₁)
  (λ d → +-cong (rem-zero d) (∸-cong refl (rem-zero d) ○ ∸-zeroʳ d) ○ +-identityˡ d)
  step d n)
  where
  step : ∀ {Δ} (d n : Δ ⇒ N) → rem d n + (d ∸ rem d n) ≈ d →
         rem d (suc n) + (d ∸ rem d (suc n)) ≈ d
  step {Δ} d n ih = begin
    rem d (suc n) + (d ∸ rem d (suc n))
      ≈⟨ +-cong (rem-suc d n) (∸-cong (⟺ (if-same b d)) (rem-suc d n)) ⟩
    (if b then zero else suc r) + ((if b then d else d) ∸ (if b then zero else suc r))
      ≈⟨ +-cong refl (if-op monus b _ _ _ _) ○ if-op add b _ _ _ _ ⟩
    if b then zero + (d ∸ zero) else (suc r + (d ∸ suc r))
      ≈⟨ if-cong refl (+-identityˡ _ ○ ∸-zeroʳ d) refl ⟩
    if b then d else (suc r + (d ∸ suc r))
      ≈⟨ by-𝟚 b (λ h t → if-at-true t) (λ h u → if-at-false u ○ fls h u) ⟩
    d ∎
    where
    r = rem d n
    b = d ≟ r
    fls : ∀ {Θ} (h : Θ ⇒ _) → b ∘ h ≈ false → (suc r + (d ∸ suc r)) ∘ h ≈ d ∘ h
    fls h u = ∘-+ _ _ _ ○ +-cong (∘-suc r h) (∘-∸ _ _ _ ○ ∸-cong refl (∘-suc r h))
      ○ to ≤-correct (to <⇔suc≤ (≤∧≢⇒< (≤-stable h (from ≤-correct ih)) (⟺ (pullʳ ⟨⟩∘) ○ u)))

------------------------------------------------------------------------
-- Uniqueness

private
  euclid-∘ : ∀ (q d r : Γ ⇒ N) (h : Δ ⇒ Γ) →
             (q · suc d + r) ∘ h ≈ q ∘ h · suc (d ∘ h) + r ∘ h
  euclid-∘ q d r h = ∘-+ _ _ _ ○ +-cong (∘-· _ _ _ ○ ·-cong refl (∘-suc d h)) refl

  restrict : ∀ {d q q′ r r′ : Γ ⇒ N} (h : Δ ⇒ Γ) → q · suc d + r ≈ q′ · suc d + r′ →
             q ∘ h · suc (d ∘ h) + r ∘ h ≈ q′ ∘ h · suc (d ∘ h) + r′ ∘ h
  restrict {d = d} {q} {q′} {r} {r′} h eq =
    ⟺ (euclid-∘ q d r h) ○ (eq ⟩∘⟨refl) ○ euclid-∘ q′ d r′ h

  -- q′ < q is impossible when q (d + 1) + r = q′ (d + 1) + r′ and r′ ≤ d:
  -- then (d + 1) + q′ (d + 1) ≤ q (d + 1) ≤ r′ + q′ (d + 1).
  euclid-< : ∀ {d q q′ r r′ : Γ ⇒ N} →
             q · suc d + r ≈ q′ · suc d + r′ → r′ ≤ d → q′ < q → IsInitial Γ
  euclid-< {d = d} {q} {q′} {r} {r′} eq r′≤d lt = <-irrefl (from <⇔suc≤ sd≤d)
    where
    a : suc d + q′ · suc d ≤ r′ + q′ · suc d
    a = ≤-trans (≤-resp-≈ (·-sucˡ q′ (suc d) ○ +-comm _ _) refl (·-mono-≤ (suc d) (to <⇔suc≤ lt)))
                (≤-resp-≈ refl (eq ○ +-comm _ _) (≤-+ʳ (q · suc d) r))
    sd≤d : suc d ≤ d
    sd≤d = ≤-trans (+-cancelʳ-≤ (q′ · suc d) a) r′≤d

  quot-unique-≥ : ∀ {d q q′ r r′ : Γ ⇒ N} →
                  q · suc d + r ≈ q′ · suc d + r′ → r′ ≤ d → q′ ≤ q → q ≈ q′
  quot-unique-≥ {d = d} {q} {q′} {r} {r′} eq r′≤d ge = go (compare q′ q)
    where
    go : Σ[ c ∈ BinaryCover _ ] (q′ ∘ e₁ c < q ∘ e₁ c × q ∘ e₂ c ≤ q′ ∘ e₂ c) → q ≈ q′
    go (c , lt , le) = glue-≈ c
      (initial-≈ (euclid-< (restrict (e₁ c) eq) (≤-stable (e₁ c) r′≤d) lt))
      (≤-antisym le (≤-stable (e₂ c) ge))

  quot-unique : ∀ {d q q′ r r′ : Γ ⇒ N} →
                q · suc d + r ≈ q′ · suc d + r′ → r ≤ d → r′ ≤ d → q ≈ q′
  quot-unique {d = d} {q} {q′} {r} {r′} eq r≤d r′≤d = go (compare q q′)
    where
    go : Σ[ c ∈ BinaryCover _ ] (q ∘ e₁ c < q′ ∘ e₁ c × q′ ∘ e₂ c ≤ q ∘ e₂ c) → q ≈ q′
    go (c , lt , ge) = glue-≈ c
      (initial-≈ (euclid-< (restrict (e₁ c) (⟺ eq)) (≤-stable (e₁ c) r≤d) lt))
      (quot-unique-≥ (restrict (e₂ c) eq) (≤-stable (e₂ c) r′≤d) ge)

-- Quotient and remainder are determined.
euclid-unique : ∀ {d q q′ r r′ : Γ ⇒ N} →
                q · suc d + r ≈ q′ · suc d + r′ → r ≤ d → r′ ≤ d → q ≈ q′ × r ≈ r′
euclid-unique {q = q} eq r≤d r′≤d =
  q≈q′ , +-cancelˡ (q · _) (eq ○ +-cong (·-cong (⟺ q≈q′) refl) refl)
  where q≈q′ = quot-unique eq r≤d r′≤d

divmod-unique : ∀ {d n q r : Γ ⇒ N} → q · suc d + r ≈ n → r ≤ d →
                quot d n ≈ q × rem d n ≈ r
divmod-unique {d = d} {n} eq r≤d =
  euclid-unique (divmod-correct d n ○ ⟺ eq) (rem-≤ d n) r≤d

-- Exact division.
rem-zero-exact : ∀ {d n : Γ ⇒ N} → rem d n ≈ zero → quot d n · suc d ≈ n
rem-zero-exact {d = d} {n} p = ⟺ (+-zeroʳ _) ○ +-cong refl (⟺ p) ○ divmod-correct d n

quot-multiple : ∀ (d k : Γ ⇒ N) → quot d (k · suc d) ≈ k
quot-multiple d k = proj₁ (divmod-unique (+-zeroʳ (k · suc d)) z≤n)

rem-multiple : ∀ (d k : Γ ⇒ N) → rem d (k · suc d) ≈ zero
rem-multiple d k = proj₂ (divmod-unique (+-zeroʳ (k · suc d)) z≤n)

------------------------------------------------------------------------
-- Scaling: (d + 1)(c + 1) = scale d c + 1, and dividing n (c + 1) by
-- it has the same quotient as n by d + 1, and remainder scaled by c + 1.

scale : (d c : Γ ⇒ N) → Γ ⇒ N
scale d c = d · suc c + c

suc-scale : ∀ (d c : Γ ⇒ N) → suc (scale d c) ≈ suc d · suc c
suc-scale d c = ⟺ (·-sucˡ d (suc c) ○ +-sucʳ _ _)

divmod-scale : ∀ (d c n : Γ ⇒ N) →
  quot (scale d c) (n · suc c) ≈ quot d n × rem (scale d c) (n · suc c) ≈ rem d n · suc c
divmod-scale d c n = divmod-unique eqn le
  where
  eqn : quot d n · suc (scale d c) + rem d n · suc c ≈ n · suc c
  eqn = +-cong (·-cong refl (suc-scale d c) ○ ⟺ (·-assoc _ _ _)) refl
    ○ ⟺ (·-distribʳ (suc c) _ _) ○ ·-cong (divmod-correct d n) refl
  le : rem d n · suc c ≤ scale d c
  le = ≤-trans (·-mono-≤ (suc c) (rem-≤ d n)) (≤-+ʳ _ _)

isZero-·suc : ∀ (x k : Γ ⇒ N) → isZero ∘ (x · suc k) ≈ isZero ∘ x
isZero-·suc x k = by-cases {A = N} (λ k x → isZero ∘ (x · suc k)) (λ k x → isZero ∘ x)
  (λ k x → assoc ○ (refl⟩∘⟨ (∘-· _ _ _ ○ ·-cong project₂ (∘-suc _ _ ○ (refl⟩∘⟨ project₁)))))
  (λ k x → assoc ○ (refl⟩∘⟨ project₂))
  (λ k → (refl⟩∘⟨ ·-zeroˡ _))
  (λ k x → (refl⟩∘⟨ (·-sucˡ x (suc k) ○ +-sucʳ _ _)) ○ isZero-suc _ ○ ⟺ (isZero-suc x))
  k x

------------------------------------------------------------------------
-- Least denominators
--
-- For a numerator a and a denominator q₀ + 1, lden a q₀ is the least m
-- such that q₀ + 1 divides a (m + 1): then a / (q₀ + 1) = a′ / (m + 1)
-- with the least possible denominator. It is found by a search up to
-- q₀, which succeeds since q₀ + 1 divides a (q₀ + 1). It depends only on
-- the ratio of a to q₀ + 1 (lden-resp): no gcd is needed.

-- The test at a candidate m, with the parameter P = (a , q₀).
testm : (N ×ᶜ N) ×ᶜ N ⇒ 𝟚
testm = isZero ∘ rem (π₂ ∘ π₁) ((π₁ ∘ π₁) · suc π₂)

-- search P n: the least m ≤ n passing the test, or n if none does.
searchm : (N ×ᶜ N) ×ᶜ N ⇒ N
searchm = rec zero (if testm then π₂ else suc π₂)

private
  test search : (P : Γ ⇒ N ×ᶜ N) (n : Γ ⇒ N) → Γ ⇒ _
  test P m = testm ∘ ⟨ P , m ⟩
  search P n = searchm ∘ ⟨ P , n ⟩

  test-def : ∀ (P : Γ ⇒ N ×ᶜ N) (m : Γ ⇒ N) →
             test P m ≈ isZero ∘ rem (π₂ ∘ P) ((π₁ ∘ P) · suc m)
  test-def P m = assoc ○ (refl⟩∘⟨ (rem-∘ _ _ _
    ○ rem-cong (pullʳ project₁) (∘-· _ _ _ ○ ·-cong (pullʳ project₁) (∘-suc _ _ ○ (refl⟩∘⟨ project₂)))))

  test-cong : ∀ {P : Γ ⇒ N ×ᶜ N} {m m′ : Γ ⇒ N} → m ≈ m′ → test P m ≈ test P m′
  test-cong p = refl⟩∘⟨ ⟨⟩-cong₂ refl p

  search-cong : ∀ {P : Γ ⇒ N ×ᶜ N} {n n′ : Γ ⇒ N} → n ≈ n′ → search P n ≈ search P n′
  search-cong p = refl⟩∘⟨ ⟨⟩-cong₂ refl p

  ∘-⟨⟩ : ∀ {Y} {f : (N ×ᶜ N) ×ᶜ N ⇒ Y} (P : Γ ⇒ N ×ᶜ N) (n : Γ ⇒ N) (h : Δ ⇒ Γ) →
         (f ∘ ⟨ P , n ⟩) ∘ h ≈ f ∘ ⟨ P ∘ h , n ∘ h ⟩
  ∘-⟨⟩ P n h = pullʳ ⟨⟩∘

  -- At the generic element.
  gen : ∀ {Y} {f : (N ×ᶜ N) ×ᶜ N ⇒ Y} (P : Γ ⇒ N ×ᶜ N) (n : Γ ⇒ N) →
        (f ∘ ⟨ π₁ , π₂ ⟩) ∘ ⟨ P , n ⟩ ≈ f ∘ ⟨ P , n ⟩
  gen P n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ project₂)

  search-zero : ∀ (P : Γ ⇒ N ×ᶜ N) → search P zero ≈ zero
  search-zero P = rec-zero P ○ ∘-zero P

  search-suc : ∀ (P : Γ ⇒ N ×ᶜ N) (n : Γ ⇒ N) →
    search P (suc n) ≈ if test P (search P n) then search P n else suc (search P n)
  search-suc P n = rec-suc P n ○ ∘-if _ _ _ _ ○ if-cong refl project₂ (pullʳ project₂)

  -- The search stops at a success, and otherwise counts up.
  search-inv : ∀ (P : Γ ⇒ N ×ᶜ N) (n : Γ ⇒ N) →
    if test P (search P n) then search P n else n ≈ search P n
  search-inv = by-ind {A = N ×ᶜ N}
    (λ P n → if test P (search P n) then search P n else n) (λ P n → search P n)
    (λ P n → ∘-if _ _ _ _ ○ if-cong (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₁ (gen P n))) (gen P n) project₂)
    gen
    (λ P → if-cong refl refl (⟺ (search-zero P)) ○ if-same _ _)
    step
    where
    step : ∀ {Δ} (P : Δ ⇒ N ×ᶜ N) (n : Δ ⇒ N) →
           if test P (search P n) then search P n else n ≈ search P n →
           if test P (search P (suc n)) then search P (suc n) else suc n ≈ search P (suc n)
    step P n ih = by-𝟚 (test P c)
      (λ h t → ∘-if _ _ _ _
             ○ if-cong (∘-⟨⟩ P c′ h ○ test-cong (c′c h t) ○ ⟺ (∘-⟨⟩ P c h) ○ t) refl refl
             ○ if-true _ _)
      (λ h u → ∘-if _ _ _ _ ○ if-cong refl (c′n h u) refl ○ if-same _ _ ○ ⟺ (c′n h u))
      where
      c = search P n
      c′ = search P (suc n)
      c′c : ∀ {Θ} (h : Θ ⇒ _) → test P c ∘ h ≈ true → c′ ∘ h ≈ c ∘ h
      c′c h t = (search-suc P n ⟩∘⟨refl) ○ if-at-true t
      c′n : ∀ {Θ} (h : Θ ⇒ _) → test P c ∘ h ≈ false → c′ ∘ h ≈ suc n ∘ h
      c′n h u = (search-suc P n ⟩∘⟨refl) ○ if-at-false u ○ ∘-suc c h
              ○ (refl⟩∘⟨ (⟺ (ih ⟩∘⟨refl) ○ if-at-false u)) ○ ⟺ (∘-suc n h)

  -- If n passes, so does the result of the search.
  test-search : ∀ (P : Γ ⇒ N ×ᶜ N) (n : Γ ⇒ N) →
                test P n ≈ true → test P (search P n) ≈ true
  test-search P n p = by-𝟚 (test P (search P n)) (λ h t → t ○ ⟺ (∘-true h))
    (λ h u → ∘-⟨⟩ P _ h
           ○ test-cong (⟺ (search-inv P n ⟩∘⟨refl) ○ if-at-false u)
           ○ ⟺ (∘-⟨⟩ P n h) ○ (p ⟩∘⟨refl))

  -- Once the search succeeds it stays put.
  search-stable : ∀ (P : Γ ⇒ N ×ᶜ N) (n k : Γ ⇒ N) →
                  test P (search P n) ≈ true → search P (n + k) ≈ search P n
  search-stable {Γ} P n k p =
    ⟺ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ (+-cong identityʳ refl))
    ○ by-ind {A = Γ} (λ h k → search (P ∘ h) (n ∘ h + k)) (λ h k → search (P ∘ h) (n ∘ h))
        (λ h k → pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ project₁)
                                       (∘-+ _ _ _ ○ +-cong (pullʳ project₁) project₂)))
        (λ h k → pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₁)))
        (λ h → search-cong (+-zeroʳ _))
        (λ h k ih → search-cong (+-sucʳ _ _) ○ search-suc _ _
                  ○ if-cong (test-cong ih ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (∘-⟨⟩ P n h))
                             ○ ⟺ (∘-⟨⟩ P _ h) ○ (p ⟩∘⟨refl) ○ ∘-true h) refl refl
                  ○ if-true _ _ ○ ih)
        id k
    ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ identityʳ)

  -- Searches with the same tests agree.
  search-resp : ∀ (P P′ : Γ ⇒ N ×ᶜ N) →
    (∀ {Δ} (h : Δ ⇒ Γ) (m : Δ ⇒ N) → test (P ∘ h) m ≈ test (P′ ∘ h) m) →
    ∀ (n : Γ ⇒ N) → search P n ≈ search P′ n
  search-resp {Γ} P P′ H n =
    ⟺ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)
    ○ by-ind {A = Γ} (λ h n → search (P ∘ h) n) (λ h n → search (P′ ∘ h) n)
        (λ h n → pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ project₁) project₂))
        (λ h n → pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ project₁) project₂))
        (λ h → search-zero _ ○ ⟺ (search-zero _))
        (λ h n ih → search-suc _ _
                  ○ if-cong (H h _ ○ test-cong ih) ih (refl⟩∘⟨ ih)
                  ○ ⟺ (search-suc _ _))
        id n
    ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)

lden : (a q₀ : Γ ⇒ N) → Γ ⇒ N
lden a q₀ = searchm ∘ ⟨ ⟨ a , q₀ ⟩ , q₀ ⟩

lden-∘ : ∀ (a q₀ : Γ ⇒ N) (h : Δ ⇒ Γ) → lden a q₀ ∘ h ≈ lden (a ∘ h) (q₀ ∘ h)
lden-∘ a q₀ h = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl)

lden-cong : ∀ {a a′ q₀ q₀′ : Γ ⇒ N} → a ≈ a′ → q₀ ≈ q₀′ → lden a q₀ ≈ lden a′ q₀′
lden-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ (⟨⟩-cong₂ p q) q

private
  test-at : ∀ (a q₀ m : Γ ⇒ N) → test ⟨ a , q₀ ⟩ m ≈ isZero ∘ rem q₀ (a · suc m)
  test-at a q₀ m = test-def _ m ○ (refl⟩∘⟨ rem-cong project₂ (·-cong project₁ refl))

  test-lden : ∀ (a q₀ : Γ ⇒ N) → test ⟨ a , q₀ ⟩ (lden a q₀) ≈ true
  test-lden a q₀ = test-search _ q₀
    (test-at a q₀ q₀ ○ (refl⟩∘⟨ rem-multiple q₀ a) ○ isZero-zero)

-- q₀ + 1 divides a (lden a q₀ + 1).
lden-divides : ∀ (a q₀ : Γ ⇒ N) → rem q₀ (a · suc (lden a q₀)) ≈ zero
lden-divides a q₀ = to isZero-correct (⟺ (test-at a q₀ _) ○ test-lden a q₀)

-- The least denominator depends only on the ratio.
lden-resp : ∀ {a q₀ a′ q₀′ : Γ ⇒ N} → a · suc q₀′ ≈ a′ · suc q₀ → lden a q₀ ≈ lden a′ q₀′
lden-resp {Γ} {a} {q₀} {a′} {q₀′} eq = begin
  search P q₀              ≈⟨ search-stable P q₀ q₀′ (test-lden a q₀) ⟨
  search P (q₀ + q₀′)      ≈⟨ search-resp P P′ same (q₀ + q₀′) ⟩
  search P′ (q₀ + q₀′)     ≈⟨ search-cong (+-comm q₀ q₀′) ⟩
  search P′ (q₀′ + q₀)     ≈⟨ search-stable P′ q₀′ q₀ (test-lden a′ q₀′) ⟩
  search P′ q₀′            ∎
  where
  P = ⟨ a , q₀ ⟩
  P′ = ⟨ a′ , q₀′ ⟩
  -- rem q₀ (a (m+1)) · (q₀′ + 1) = rem q₀′ (a′ (m+1)) · (q₀ + 1), by scaling.
  scaled : ∀ {Δ} (A q q′ A′ m : Δ ⇒ N) → A · suc q′ ≈ A′ · suc q →
           isZero ∘ rem q (A · suc m) ≈ isZero ∘ rem q′ (A′ · suc m)
  scaled A q q′ A′ m e = begin
    isZero ∘ rem q (A · suc m)
      ≈⟨ isZero-·suc _ q′ ⟨
    isZero ∘ (rem q (A · suc m) · suc q′)
      ≈⟨ refl⟩∘⟨ proj₂ (divmod-scale q q′ _) ⟨
    isZero ∘ rem (scale q q′) ((A · suc m) · suc q′)
      ≈⟨ refl⟩∘⟨ rem-cong scale-comm rearr ⟩
    isZero ∘ rem (scale q′ q) ((A′ · suc m) · suc q)
      ≈⟨ refl⟩∘⟨ proj₂ (divmod-scale q′ q _) ⟩
    isZero ∘ (rem q′ (A′ · suc m) · suc q)
      ≈⟨ isZero-·suc _ q ⟩
    isZero ∘ rem q′ (A′ · suc m) ∎
    where
    scale-comm : scale q q′ ≈ scale q′ q
    scale-comm = suc-injective (suc-scale q q′ ○ ·-comm _ _ ○ ⟺ (suc-scale q′ q))
    rearr : (A · suc m) · suc q′ ≈ (A′ · suc m) · suc q
    rearr = ·-assoc _ _ _ ○ ·-cong refl (·-comm _ _) ○ ⟺ (·-assoc _ _ _)
          ○ ·-cong e refl
          ○ ·-assoc _ _ _ ○ ·-cong refl (·-comm _ _) ○ ⟺ (·-assoc _ _ _)
  same : ∀ {Δ} (h : Δ ⇒ Γ) (m : Δ ⇒ N) → test (P ∘ h) m ≈ test (P′ ∘ h) m
  same h m = test-cong {P = P ∘ h} refl ○ (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl)
    ○ test-at (a ∘ h) (q₀ ∘ h) m
    ○ scaled _ _ _ _ m (⟺ (∘-· _ _ _ ○ ·-cong refl (∘-suc _ _)) ○ (eq ⟩∘⟨refl)
                        ○ ∘-· _ _ _ ○ ·-cong refl (∘-suc _ _))
    ○ ⟺ (test-at (a′ ∘ h) (q₀′ ∘ h) m)
    ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ ⟨⟩∘) refl)
