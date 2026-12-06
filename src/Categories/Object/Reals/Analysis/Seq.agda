{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Sequences by their action on generalised elements (an optional proof
-- style; see Logic.md §4, "Sequences as evaluators"). A `Seq Γ` carries
--
--   mor  : Γ × N ⇒ C               (the morphism)
--   at   : Δ ⇒ Γ → Δ ⇒ N → Δ ⇒ C   (its value at a stage; β-reduces)
--   spec : mor ∘ ⟨ g , n ⟩ ≈ at g n
--
-- so ⌜ f ⌝ .mor = f, psumˢ s .mor = psum (s .mor), ... hold by
-- definition and morphism-level lemmas apply to `s .mor` unchanged.
-- Naturality of `at` is derived once from `spec`. A goal about
-- `(u ·ˢ v) .at g n` displays as `u .at g n · v .at g n`, so induction
-- proofs (≈-indˢ, ≤-indˢ) state base and step as mathematics, with no
-- `U-at`/`V-at` evaluation lemmas.
--
-- `Tm A B X` is the same idea for a family indexed by ((A × B) × N), with
-- the three components as separate arguments of `at`; `sub` substitutes
-- components, so stage-tuple plumbing is written once, in the combinators.
--
-- Use it for inductions on n over arithmetic summands and for clusters of
-- `-at` helper lemmas; it does not shorten point algebra or estimates.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Categories.Object.Reals.Analysis.Seq
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Level using (_⊔_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (≈-ind)
open import Categories.Object.Reals.Analysis.Series regular extensive pnno F M using (psum; pow; geo-closed; psum-zero; psum-suc; ≤-ind)
open import Categories.Object.Reals.Analysis.Sums regular extensive pnno F M using (psum-cong)
open import Categories.Object.Reals.Analysis.PowerSeries regular extensive pnno F M using (_^_; ^-∘; ^-cong; pow-at; pterm; pterm-at)
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
open Lattice.Lattice regular extensive F M using (max; ∘-max; max-cong; ∣_∣; ∘-∣∣; ∣∣-cong)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ Δ′ A B A′ B′ D X Y : Obj

  C = Carrier

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)

  ^-cong₂ : ∀ {x y : Δ ⇒ C} {n m : Δ ⇒ N} → x ≈ y → n ≈ m → x ^ n ≈ y ^ m
  ^-cong₂ {n = n} p q = ^-cong n p ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl q)

------------------------------------------------------------------------
-- The record

record Seq (Γ : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    mor  : Γ ×ᶜ N ⇒ C
    at   : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ N → Δ ⇒ C
    spec : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → mor ∘ ⟨ g , n ⟩ ≈ at g n

open Seq public

-- pointwise equality and order, as records so that u and v are inferable
infix 4 _≈ˢ_ _≤ˢ_
record _≈ˢ_ (u v : Seq Γ) : Set (o ⊔ ℓ ⊔ e) where
  field pt : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u .at g n ≈ v .at g n
record _≤ˢ_ (u v : Seq Γ) : Set (o ⊔ ℓ ⊔ e) where
  field pt : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u .at g n ≤ v .at g n

open _≈ˢ_ public using (pt)
open _≤ˢ_ renaming (pt to pt≤) public

-- derived, once and for all
at-∘ : ∀ (s : Seq Γ) (g : Δ ⇒ Γ) (n : Δ ⇒ N) (h : Δ′ ⇒ Δ) → s .at g n ∘ h ≈ s .at (g ∘ h) (n ∘ h)
at-∘ s g n h = (⟺ (s .spec g n) ⟩∘⟨refl) ○ pullʳ ⟨⟩∘ ○ s .spec _ _

at-cong : ∀ (s : Seq Γ) {g g′ : Δ ⇒ Γ} {n n′ : Δ ⇒ N} → g ≈ g′ → n ≈ n′ → s .at g n ≈ s .at g′ n′
at-cong s pg pn = ⟺ (s .spec _ _) ○ (refl⟩∘⟨ ⟨⟩-cong₂ pg pn) ○ s .spec _ _

-- from a Seq-form equation to its morphism-level reading
ev : ∀ {u v : Seq Γ} → u ≈ˢ v → ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u .mor ∘ ⟨ g , n ⟩ ≈ v .mor ∘ ⟨ g , n ⟩
ev {u = u} {v} p g n = u .spec g n ○ p .pt g n ○ ⟺ (v .spec g n)

ev≤ : ∀ {u v : Seq Γ} → u ≤ˢ v → ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u .mor ∘ ⟨ g , n ⟩ ≤ v .mor ∘ ⟨ g , n ⟩
ev≤ {u = u} {v} p g n = ≤-resp-≈ F (⟺ (u .spec g n)) (⟺ (v .spec g n)) (p .pt≤ g n)

------------------------------------------------------------------------
-- Combinators (each with its one-line spec)

infixl 7 _·ˢ_
infixl 6 _+ˢ_ _-ˢ_
infix 8 _^ˢ

⌜_⌝ : (Γ ×ᶜ N ⇒ C) → Seq Γ
⌜ f ⌝ .mor = f
⌜ f ⌝ .at g n = f ∘ ⟨ g , n ⟩
⌜ f ⌝ .spec g n = refl

_+ˢ_ _·ˢ_ _-ˢ_ : Seq Γ → Seq Γ → Seq Γ
(u +ˢ v) .mor = u .mor + v .mor
(u +ˢ v) .at g n = u .at g n + v .at g n
(u +ˢ v) .spec g n = ∘-+ _ _ _ ○ H.+-cong _ (u .spec g n) (v .spec g n)
(u ·ˢ v) .mor = u .mor · v .mor
(u ·ˢ v) .at g n = u .at g n · v .at g n
(u ·ˢ v) .spec g n = ∘-· _ _ _ ○ H.*-cong _ (u .spec g n) (v .spec g n)
(u -ˢ v) .mor = u .mor - v .mor
(u -ˢ v) .at g n = u .at g n - v .at g n
(u -ˢ v) .spec g n = ∘-− _ _ _ ○ H.+-cong _ (u .spec g n) (H.-‿cong _ (v .spec g n))

∣_∣ˢ : Seq Γ → Seq Γ
∣ u ∣ˢ .mor = ∣ u .mor ∣
∣ u ∣ˢ .at g n = ∣ u .at g n ∣
∣ u ∣ˢ .spec g n = ∘-∣∣ _ _ ○ ∣∣-cong (u .spec g n)

maxˢ : Seq Γ → Seq Γ → Seq Γ
maxˢ u v .mor = max (u .mor) (v .mor)
maxˢ u v .at g n = max (u .at g n) (v .at g n)
maxˢ u v .spec g n = ∘-max _ _ _ ○ max-cong (u .spec g n) (v .spec g n)

-- a point, constant in the index
constˢ : (Γ ⇒ C) → Seq Γ
constˢ x .mor = x ∘ π₁
constˢ x .at g n = x ∘ g
constˢ x .spec g n = pullʳ project₁

-- a function of the index alone
idxˢ : (N ⇒ C) → Seq Γ
idxˢ f .mor = f ∘ π₂
idxˢ f .at g n = f ∘ n
idxˢ f .spec g n = pullʳ project₂

-- (x ∘ g)ⁿ
_^ˢ : (Γ ⇒ C) → Seq Γ
(x ^ˢ) .mor = pow x
(x ^ˢ) .at g n = (x ∘ g) ^ n
(x ^ˢ) .spec g n = pow-at x g n

-- the powers of the stage itself, gⁿ
powˢ : Seq C
powˢ .mor = pow id
powˢ .at g n = g ^ n
powˢ .spec g n = pow-at id g n ○ ^-cong n identityˡ

-- partial sums
psumˢ : Seq Γ → Seq Γ
psumˢ s = ⌜ psum (s .mor) ⌝

psumˢ-zero : ∀ (s : Seq Γ) (g : Δ ⇒ Γ) → psumˢ s .at g ℕ.zero ≈ 0#
psumˢ-zero s g = psum-zero (s .mor) g

psumˢ-suc : ∀ (s : Seq Γ) (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
            psumˢ s .at g (ℕ.suc n) ≈ psumˢ s .at g n + s .at g n
psumˢ-suc s g n = psum-suc (s .mor) g n ○ H.+-congˡ _ (s .spec g n)

psumˢ-cong : ∀ (u : Seq A) (v : Seq B) (p : D ⇒ A) (q : D ⇒ B) →
  (∀ {E} (h : E ⇒ D) (i : E ⇒ N) → u .at (p ∘ h) i ≈ v .at (q ∘ h) i) →
  ∀ (m : D ⇒ N) → psumˢ u .at p m ≈ psumˢ v .at q m
psumˢ-cong u v p q eq m =
  psum-cong (u .mor) (v .mor) p q (λ h i → u .spec _ i ○ eq h i ○ ⟺ (v .spec _ i)) m

-- Seq-form of geo-closed
geo-closedˢ : ∀ (x : Γ ⇒ C) → (constˢ 1# -ˢ constˢ x) ·ˢ psumˢ (x ^ˢ) ≈ˢ constˢ 1# -ˢ x ^ˢ
geo-closedˢ x .pt g n = H.*-cong _ (H.+-congʳ _ (∘-1 g)) refl ○ geo-closed x g n
  ○ H.+-cong _ (⟺ (∘-1 g)) (H.-‿cong _ (pow-at x g n))

------------------------------------------------------------------------
-- Induction on the index (the conclusion is read off at the given stage)

≈-indˢ : ∀ (u v : Seq Γ) →
  (∀ {Δ} (g : Δ ⇒ Γ) → u .at g ℕ.zero ≈ v .at g ℕ.zero) →
  (∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u .at g n ≈ v .at g n → u .at g (ℕ.suc n) ≈ v .at g (ℕ.suc n)) →
  u ≈ˢ v
≈-indˢ u v base step .pt g n = ⟺ (u .spec g n)
  ○ ≈-ind (u .mor) (v .mor)
      (λ a → u .spec a _ ○ base a ○ ⟺ (v .spec a _))
      (λ a m ih → u .spec a _ ○ step a m (⟺ (u .spec a m) ○ ih ○ v .spec a m) ○ ⟺ (v .spec a _))
      g n
  ○ v .spec g n

≤-indˢ : ∀ (u v : Seq Γ) →
  (∀ {Δ} (g : Δ ⇒ Γ) → u .at g ℕ.zero ≤ v .at g ℕ.zero) →
  (∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → u .at g n ≤ v .at g n → u .at g (ℕ.suc n) ≤ v .at g (ℕ.suc n)) →
  u ≤ˢ v
≤-indˢ u v base step .pt≤ g n = ≤-resp-≈ F (u .spec g n) (v .spec g n)
  (≤-ind (u .mor) (v .mor)
      (λ a → ≤-resp-≈ F (⟺ (u .spec a _)) (⟺ (v .spec a _)) (base a))
      (λ a m ih → ≤-resp-≈ F (⟺ (u .spec a _)) (⟺ (v .spec a _))
         (step a m (≤-resp-≈ F (u .spec a m) (v .spec a m) ih)))
      g n)

------------------------------------------------------------------------
-- Families over ((A × B) × N), the three components as separate arguments

record Tm (A B X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    mor  : (A ×ᶜ B) ×ᶜ N ⇒ X
    at   : ∀ {E} → E ⇒ A → E ⇒ B → E ⇒ N → E ⇒ X
    spec : ∀ {E} (d : E ⇒ A) (M : E ⇒ B) (k : E ⇒ N) → mor ∘ ⟨ ⟨ d , M ⟩ , k ⟩ ≈ at d M k

open Tm public renaming (mor to morᵗ; at to atᵗ; spec to specᵗ)

infixl 7 _·ᵗ_
infix 8 _^ᵗ_
infix 6 _∸ᵗ_

⌜_⌝ᵗ : ((A ×ᶜ B) ×ᶜ N ⇒ X) → Tm A B X
⌜ f ⌝ᵗ .morᵗ = f
⌜ f ⌝ᵗ .atᵗ d M k = f ∘ ⟨ ⟨ d , M ⟩ , k ⟩
⌜ f ⌝ᵗ .specᵗ d M k = refl

-- the three components
var₁ : Tm A B A
var₁ .morᵗ = π₁ ∘ π₁
var₁ .atᵗ d M k = d
var₁ .specᵗ d M k = pullʳ project₁ ○ project₁

var₂ : Tm A B B
var₂ .morᵗ = π₂ ∘ π₁
var₂ .atᵗ d M k = M
var₂ .specᵗ d M k = pullʳ project₁ ○ project₂

var₃ : Tm A B N
var₃ .morᵗ = π₂
var₃ .atᵗ d M k = k
var₃ .specᵗ d M k = project₂

_∘ᵗ_ : (X ⇒ Y) → Tm A B X → Tm A B Y
(f ∘ᵗ t) .morᵗ = f ∘ t .morᵗ
(f ∘ᵗ t) .atᵗ d M k = f ∘ t .atᵗ d M k
(f ∘ᵗ t) .specᵗ d M k = assoc ○ (refl⟩∘⟨ t .specᵗ d M k)

_∸ᵗ_ : Tm A B N → Tm A B N → Tm A B N
(a ∸ᵗ b) .morᵗ = a .morᵗ ℕ.∸ b .morᵗ
(a ∸ᵗ b) .atᵗ d M k = a .atᵗ d M k ℕ.∸ b .atᵗ d M k
(a ∸ᵗ b) .specᵗ d M k = ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (a .specᵗ d M k) (b .specᵗ d M k)

_·ᵗ_ : Tm A B C → Tm A B C → Tm A B C
(u ·ᵗ v) .morᵗ = u .morᵗ · v .morᵗ
(u ·ᵗ v) .atᵗ d M k = u .atᵗ d M k · v .atᵗ d M k
(u ·ᵗ v) .specᵗ d M k = ∘-· _ _ _ ○ H.*-cong _ (u .specᵗ d M k) (v .specᵗ d M k)

_^ᵗ_ : Tm A B C → Tm A B N → Tm A B C
(x ^ᵗ n) .morᵗ = x .morᵗ ^ n .morᵗ
(x ^ᵗ n) .atᵗ d M k = x .atᵗ d M k ^ n .atᵗ d M k
(x ^ᵗ n) .specᵗ d M k = ^-∘ _ _ _ ○ ^-cong₂ (x .specᵗ d M k) (n .specᵗ d M k)

-- substitution of components
sub : Tm A′ B′ X → Tm A B A′ → Tm A B B′ → Tm A B N → Tm A B X
sub f α β δ .morᵗ = f .morᵗ ∘ ⟨ ⟨ α .morᵗ , β .morᵗ ⟩ , δ .morᵗ ⟩
sub f α β δ .atᵗ d M k = f .atᵗ (α .atᵗ d M k) (β .atᵗ d M k) (δ .atᵗ d M k)
sub f α β δ .specᵗ d M k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟨⟩∘ ○ ⟨⟩-cong₂ (α .specᵗ d M k) (β .specᵗ d M k)) (δ .specᵗ d M k))
  ○ f .specᵗ _ _ _

-- the terms cₙ xⁿ of a power series
ptermᵗ : (c : Γ ×ᶜ N ⇒ C) → Tm Γ C C
ptermᵗ c .morᵗ = pterm c
ptermᵗ c .atᵗ g x n = c ∘ ⟨ g , n ⟩ · x ^ n
ptermᵗ c .specᵗ = pterm-at c

-- partial sums
psumᵗ : Tm A B C → Tm A B C
psumᵗ u = ⌜ psum (u .morᵗ) ⌝ᵗ

psumᵗ-cong : ∀ (u : Tm A B C) (v : Seq D) (p : Δ ⇒ A) (q : Δ ⇒ B) (r : Δ ⇒ D) →
  (∀ {E} (h : E ⇒ Δ) (i : E ⇒ N) → u .atᵗ (p ∘ h) (q ∘ h) i ≈ v .at (r ∘ h) i) →
  ∀ (m : Δ ⇒ N) → psumᵗ u .atᵗ p q m ≈ psumˢ v .at r m
psumᵗ-cong u v p q r eq m =
  psum-cong (u .morᵗ) (v .mor) ⟨ p , q ⟩ r
    (λ h i → (refl⟩∘⟨ ⟨⟩-cong₂ ⟨⟩∘ refl) ○ u .specᵗ _ _ i ○ eq h i ○ ⟺ (v .spec _ i)) m

-- bind the first two components to points of Γ
bind : Tm A B C → (Γ ⇒ A) → (Γ ⇒ B) → Seq Γ
bind f a b .mor = f .morᵗ ∘ (⟨ a , b ⟩ ⁂ id)
bind f a b .at g n = f .atᵗ (a ∘ g) (b ∘ g) n
bind f a b .spec g n = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ⟨⟩∘ identityˡ) ○ f .specᵗ _ _ n
