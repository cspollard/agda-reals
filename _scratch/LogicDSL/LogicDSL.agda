{-# OPTIONS --without-K --safe #-}

-- Prototype: goals as codes, one covering monad for ∃ and ∨.

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module LogicDSL
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Function.Base using (case_of_)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive

open Category 𝒞
open HomReasoning
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open Cocartesian (Extensive.cocartesian extensive) using (inject₁; inject₂)

private variable
  Γ Δ : Obj
  p : Level

------------------------------------------------------------------------
-- A local witness: P on one cover (∃), or on the two pieces of a binary
-- cover (∨). No recursion: nested do-blocks do the nesting.

data ◇ {Γ : Obj} (P : ∀ {Δ} → Δ ⇒ Γ → Set p) : Set (o ⊔ ℓ ⊔ e ⊔ p) where
  one : (c : Cover Γ) → P (cover c) → ◇ P
  two : (b : BinaryCover Γ) → P (e₁ b) → P (e₂ b) → ◇ P

choose : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Locally P → ◇ P
choose (c ▸ x) = one c x

module _ (F : OrderedField) where
  private module F = OrderedField F
  open F using (Carrier; _<_; _≤_)

  ----------------------------------------------------------------------
  -- Local statements as codes. Restriction computes, and constructors
  -- are injective, so x and y are inferred from any goal or hypothesis.

  data Goal (Γ : Obj) : Set (o ⊔ ℓ) where
    lt le : (x y : Γ ⇒ Carrier) → Goal Γ
    false : Goal Γ

  infixl 9 _↾_
  _↾_ : Goal Γ → Δ ⇒ Γ → Goal Δ
  lt x y ↾ k = lt (x ∘ k) (y ∘ k)
  le x y ↾ k = le (x ∘ k) (y ∘ k)
  false  ↾ k = false

  Holds : Goal Γ → Set (o ⊔ ℓ ⊔ e)
  Holds (lt x y)    = Level.Lift (o ⊔ ℓ ⊔ e) (x < y)
  Holds (le x y)    = Level.Lift (o ⊔ ℓ ⊔ e) (x ≤ y)
  Holds {Γ} false   = Level.Lift (o ⊔ ℓ ⊔ e) (IsInitial Γ)

  infix 3 ⊢_
  record ⊢_ (g : Goal Γ) : Set (o ⊔ ℓ ⊔ e) where
    constructor proved
    field un : Holds g
  open ⊢_ public

  -- Restriction of a hypothesis to a later stage.
  infixl 9 _↑_
  _↑_ : {g : Goal Γ} → ⊢ g → (k : Δ ⇒ Γ) → ⊢ g ↾ k
  _↑_ {g = lt x y} (proved (Level.lift h)) k = proved (Level.lift (F.<-stable k h))
  _↑_ {g = le x y} (proved (Level.lift (F.mk≤ h))) k =
    proved (Level.lift (F.mk≤ λ j q → h (k ∘ j) (F.<-resp-≈ assoc assoc q)))
  _↑_ {g = false}  (proved (Level.lift i)) k =
    proved (Level.lift (initial-from-map i k))

  -- Local truth is truth.
  descend∃ : (g : Goal Γ) (c : Cover Γ) → ⊢ g ↾ cover c → ⊢ g
  descend∃ (lt x y) c (proved (Level.lift h)) = proved (Level.lift (⊩⟨⟩-descends {φ = F.<ₛ} c h))
  descend∃ (le x y) c (proved (Level.lift (F.mk≤ h))) = proved (Level.lift (from F.≤⇔Refute
    (refute-local (⊩⟨⟩-Stable {φ = F.<ₛ}) (c ▸ refuted λ j q →
      h j (F.<-resp-≈ sym-assoc sym-assoc q)))))
    where open Equivalence
  descend∃ false c (proved (Level.lift i)) = proved (Level.lift (initial-local c i))

  descend∨ : (g : Goal Γ) (b : BinaryCover Γ) → ⊢ g ↾ e₁ b → ⊢ g ↾ e₂ b → ⊢ g
  descend∨ (lt x y) b (proved (Level.lift h)) (proved (Level.lift h′)) =
    proved (Level.lift (glue⟨⟩ {φ = F.<ₛ} b h h′))
  descend∨ (le x y) b (proved (Level.lift (F.mk≤ h))) (proved (Level.lift (F.mk≤ h′))) = proved (Level.lift (from F.≤⇔Refute
    (refute-local st (glue-cover b idᶜ idᶜ ▸ refute-+ (λ j eq q → st j (assoc ○ (refl⟩∘⟨ eq)) q)
      (refuted λ j q → h j (F.<-resp-≈ (flat inject₁) (flat inject₁) q))
      (refuted λ j q → h′ j (F.<-resp-≈ (flat inject₂) (flat inject₂) q))))))
    where
    open Equivalence
    st = ⊩⟨⟩-Stable {φ = F.<ₛ} {x = y} {y = x}
    flat : ∀ {A B C} {z : Γ ⇒ Carrier} {f : B ⇒ Γ} {i : C ⇒ B} {m : C ⇒ Γ} {j : A ⇒ C} →
           f ∘ i ≈ m ∘ id → z ∘ (f ∘ (i ∘ j)) ≈ (z ∘ m) ∘ j
    flat eq = refl⟩∘⟨ (sym-assoc ○ ((eq ○ identityʳ) ⟩∘⟨refl)) ○ sym-assoc
  descend∨ false b (proved (Level.lift i)) (proved (Level.lift i′)) =
    proved (Level.lift (initial-glue b i i′))

  ----------------------------------------------------------------------
  -- What a user sees.

  infixl 1 _>>=_
  _>>=_ : {g : Goal Γ} {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → ◇ P →
          (∀ {Δ} (kx : Σ[ k ∈ Δ ⇒ Γ ] P k) → ⊢ g ↾ proj₁ kx) → ⊢ g
  _>>=_ {g = g} (one c x)   f = descend∃ g c (f (cover c , x))
  _>>=_ {g = g} (two b x y) f = descend∨ g b (f (e₁ b , x)) (f (e₂ b , y))

  cotrans : {x y : Γ ⇒ Carrier} → ⊢ lt x y → (z : Γ ⇒ Carrier) →
            ◇ (λ k → ⊢ lt (x ∘ k) (z ∘ k) ⊎ ⊢ lt (z ∘ k) (y ∘ k))
  cotrans (proved (Level.lift p)) z =
    let (c , l , r) = F.<-cotrans p z
    in two c (inj₁ (proved (Level.lift l))) (inj₂ (proved (Level.lift r)))

  contra-< : {x y : Γ ⇒ Carrier} → ⊢ lt x y → ⊢ lt y x → ⊢ false {Γ}
  contra-< (proved (Level.lift p)) (proved (Level.lift q)) = proved (Level.lift (F.<-asym p q))

  contra-≤ : {x y : Γ ⇒ Carrier} → ⊢ le x y → ⊢ lt y x → ⊢ false {Γ}
  contra-≤ (proved (Level.lift (F.mk≤ h))) (proved (Level.lift q)) =
    proved (Level.lift (h id (F.<-resp-≈ (⟺ identityʳ) (⟺ identityʳ) q)))

  absurd : {g : Goal Γ} → ⊢ false {Γ} → ⊢ g
  absurd {g = lt x y} (proved (Level.lift i)) = proved (Level.lift (⊩-initial i))
  absurd {g = le x y} (proved (Level.lift i)) = proved (Level.lift (F.mk≤ λ j _ → initial-from-map i j))
  absurd {g = false}  h = h

  ≤-intro : {x y : Γ ⇒ Carrier} →
            (∀ {Δ} (k : Δ ⇒ Γ) → ⊢ lt (y ∘ k) (x ∘ k) → ⊢ false {Δ}) → ⊢ le x y
  ≤-intro h = proved (Level.lift (F.mk≤ λ k q → Level.lower (un (h k (proved (Level.lift q))))))

  ----------------------------------------------------------------------
  -- Demonstrations; compare the same lemmas in OrderedField.agda.

  <-trans′ : {x y z : Γ ⇒ Carrier} → ⊢ lt x y → ⊢ lt y z → ⊢ lt x z
  <-trans′ {z = z} p q = do
    k , h ← cotrans p z
    case h of λ where
      (inj₁ x<z) → x<z
      (inj₂ z<y) → absurd (contra-< (q ↑ k) z<y)

  <-≤-trans′ : {x y z : Γ ⇒ Carrier} → ⊢ lt x y → ⊢ le y z → ⊢ lt x z
  <-≤-trans′ {z = z} p q = do
    k , h ← cotrans p z
    case h of λ where
      (inj₁ x<z) → x<z
      (inj₂ z<y) → absurd (contra-≤ (q ↑ k) z<y)

  ≤-trans′ : {x y z : Γ ⇒ Carrier} → ⊢ le x y → ⊢ le y z → ⊢ le x z
  ≤-trans′ {y = y} p q = ≤-intro λ k z<x → do
    j , h ← cotrans z<x (y ∘ k)
    case h of λ where
      (inj₁ z<y) → contra-≤ (q ↑ k ↑ j) z<y
      (inj₂ y<x) → contra-≤ (p ↑ k ↑ j) y<x

  -- Consuming an ∃ (any Locally, e.g. archimedean or density).
  through : {x y : Γ ⇒ Carrier} (z : Γ ⇒ Carrier) →
            Locally (λ k → ⊢ lt (x ∘ k) (z ∘ k) × ⊢ lt (z ∘ k) (y ∘ k)) → ⊢ lt x y
  through z m = do
    k , x<z , z<y ← choose m
    <-trans′ x<z z<y
