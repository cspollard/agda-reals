{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Proofs in the internal language, written like Agda proofs: the part
-- shared by every level of the do-notation.
--
-- A goal is a code g, and ⊢ g is a record holding its meaning:
--
--   ρ ⊪ φ     the formula φ holds at the environment ρ (ρ ⊨ φ)
--   ρ ⊮ φ     φ is refuted: it holds at ρ at no later stage, except
--             initial ones
--   ⊢ false   the stage is initial
--
-- Unlike ρ ⊨ φ, which computes away, ⊢ g keeps ρ and φ (hence the
-- elements x y … of the statement), so Agda infers them. Restriction of
-- a hypothesis to a later stage k is p ↑ k, for every goal, and every
-- goal descends along covers (descend∃), which is what lets a do-block
-- use local witnesses.
--
-- Open one of
--
--   Do.Regular    ∃                     do over single covers
--   Do.Coherent   ∃ ∨ ⊥ and refutation  do over ∃ and ∨, one notation
--   Do.Heyting    ⇒ ∀ ¬                 Coherent, plus λ-like rules
--
-- and, with a parametrised NNO, Do.Induction.
--
-- Write the type of whatever a do-block binds or a let names, when it
-- does not come from a hypothesis or a lemma with a stated type: the
-- family P of a bind is higher-order, and left to inference it can
-- exhaust time or memory instead of failing. (The foundations assume a
-- regular extensive category throughout, so Do.Regular restricts what a
-- proof uses, not yet the categories it applies to.)
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Do.Base
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive

open Category 𝒞
open Cover using (cover)

private variable
  Γ Δ Δ′ X : Obj
  Ξ : Ctx
  fr : Fragment

------------------------------------------------------------------------
-- Goals

-- The stages where φ holds, over the stage of ρ.
Sat : (ρ : Env Γ Ξ) (φ : Formula fr Ξ) → ∀ {Δ} → Δ ⇒ Γ → Set (lvl φ)
Sat ρ φ k = ρ ∘ᵉ k ⊨ φ

Sat-Stable : (φ : Formula fr Ξ) (ρ : Env Γ Ξ) → Stable (Sat ρ φ)
Sat-Stable φ ρ {k = k} j eq p =
  ⊨-resp φ (≈ᵉ-trans (∘ᵉ-assoc ρ k j) (∘ᵉ-cong ≈ᵉ-refl eq)) (⊨-stable φ j p)

data Goal (Γ : Obj) : Set (o ⊔ ℓ ⊔ e) where
  holds refutes : ∀ {fr Ξ} (ρ : Env Γ Ξ) (φ : Formula fr Ξ) → Goal Γ
  false         : Goal Γ

level : Goal Γ → Level
level (holds ρ φ)   = lvl φ
level (refutes ρ φ) = o ⊔ ℓ ⊔ e ⊔ lvl φ
level false         = o ⊔ ℓ ⊔ e

Holds : (g : Goal Γ) → Set (level g)
Holds (holds ρ φ)   = ρ ⊨ φ
Holds (refutes ρ φ) = Refute (Sat ρ φ)
Holds {Γ} false     = IsInitial Γ

-- The same goal at a later stage.
infixl 9 _↾_
_↾_ : Goal Γ → Δ ⇒ Γ → Goal Δ
holds ρ φ   ↾ k = holds (ρ ∘ᵉ k) φ
refutes ρ φ ↾ k = refutes (ρ ∘ᵉ k) φ
false       ↾ k = false

infix 3 ⊢_
record ⊢_ (g : Goal Γ) : Set (level g) where
  constructor proved
  field proof : Holds g
open ⊢_ public

infix 3 _⊪_ _⊮_
_⊪_ : (ρ : Env Γ Ξ) (φ : Formula fr Ξ) → Set (lvl φ)
ρ ⊪ φ = ⊢ holds ρ φ

_⊮_ : (ρ : Env Γ Ξ) (φ : Formula fr Ξ) → Set (o ⊔ ℓ ⊔ e ⊔ lvl φ)
ρ ⊮ φ = ⊢ refutes ρ φ

------------------------------------------------------------------------
-- Restriction and descent, for every goal

-- A hypothesis at a later stage.
infixl 9 _↑_
_↑_ : {g : Goal Γ} → ⊢ g → (k : Δ ⇒ Γ) → ⊢ g ↾ k
_↑_ {g = holds ρ φ}   (proved p) k = proved (⊨-stable φ k p)
_↑_ {g = refutes ρ φ} (proved r) k = proved (refuted λ j x →
  refuteᴿ r (k ∘ j) (⊨-resp φ (∘ᵉ-assoc ρ k j) x))
_↑_ {g = false}       (proved i) k = proved (initial-from-map i k)

-- True on a cover, so true.
descend∃ : (g : Goal Γ) (c : Cover Γ) → ⊢ g ↾ cover c → ⊢ g
descend∃ (holds ρ φ)   c (proved p) = proved (⊨-local φ c p)
descend∃ (refutes ρ φ) c (proved r) = proved (refute-local (Sat-Stable φ ρ)
  (c ▸ mapᴿ (λ j x → ⊨-resp φ (≈ᵉ-sym (∘ᵉ-assoc ρ (cover c) j)) x) r))
descend∃ false         c (proved i) = proved (initial-local c i)

------------------------------------------------------------------------
-- Falsity

-- Anything holds at an initial stage.
exfalso : {g : Goal Γ} → ⊢ false {Γ} → ⊢ g
exfalso {g = holds ρ φ}   (proved i) = proved (⊨-initial φ i)
exfalso {g = refutes ρ φ} (proved i) = proved (initial⇒Refute i)
exfalso {g = false}       p          = p

-- ... in particular given ⊥.
absurd : {ρ : Env Γ Ξ} {g : Goal Γ} → ρ ⊪ ⊥ᶠ {fr} → ⊢ g
absurd (proved i) = exfalso (proved {g = false} i)

-- A formula and its refutation.
infix 2 _↯_
_↯_ : {ρ : Env Γ Ξ} {φ : Formula fr Ξ} → ρ ⊮ φ → ρ ⊪ φ → ⊢ false {Γ}
_↯_ {ρ = ρ} {φ} (proved r) (proved p) = proved (refuteᴿ r id (⊨-resp φ (≈ᵉ-sym (∘ᵉ-identity ρ)) p))

refute : {ρ : Env Γ Ξ} {φ : Formula fr Ξ} →
         (∀ {Δ} (k : Δ ⇒ Γ) → ρ ∘ᵉ k ⊪ φ → ⊢ false {Δ}) → ρ ⊮ φ
refute h = proved (refuted λ k x → proof (h k (proved x)))

------------------------------------------------------------------------
-- ⊤, ∧, ∃ (≐ is just ≈ : proved eq)

trivial : {ρ : Env Γ Ξ} → ρ ⊪ ⊤ᶠ {fr}
trivial = proved tt

both : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ φ → ρ ⊪ ψ → ρ ⊪ φ ∧ᶠ ψ
both (proved p) (proved q) = proved (p , q)

unpair : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ φ ∧ᶠ ψ → ρ ⊪ φ × ρ ⊪ ψ
unpair (proved (p , q)) = proved p , proved q

give : {ρ : Env Γ Ξ} {φ : Formula fr (Ξ ▹ X)} (b : Γ ⇒ X) → (ρ , b) ⊪ φ → ρ ⊪ ∃ᶠ X φ
give {φ = φ} b (proved p) = proved (⊨-∃-intro φ b p)

-- The witness of an ∃ is local: bind it in a do-block.
obtain : {ρ : Env Γ Ξ} {φ : Formula fr (Ξ ▹ X)} → ρ ⊪ ∃ᶠ X φ →
         Locally (λ {Δ} k → Σ[ b ∈ Δ ⇒ X ] ((ρ ∘ᵉ k , b) ⊪ φ))
obtain (proved m) = mapᴸ (λ _ (b , p) → b , proved p) m
