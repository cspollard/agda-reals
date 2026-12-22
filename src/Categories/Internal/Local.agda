{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Local truth: the "locally" modality of Kripke–Joyal semantics and the
-- statements that descend along covers.
--
-- ∃ and ∨ give a witness only on a cover of the stage, not at the stage
-- itself. This is the categorical counterpart of propositional
-- truncation (HoTT book §3.7: P ∨ Q = ‖P + Q‖, ∃ = ‖Σ‖), and as there it
-- is a monad (HoTT book §7.7; Rijke–Shulman–Spitters, Modalities in
-- HoTT, 2020): Locally P below, with pureᴸ, mapᴸ, _>>=ᴸ_.
--
-- ‖A‖ can only be eliminated into a proposition; a local witness can
-- only be used for a statement that descends along covers (Descends),
-- such as forcing (⊩-local) or initiality (initial-local). runᴸ and
-- recᴸ are the eliminators, as for ‖-‖.
--
-- Negation is refutation at every later stage, Refute P: P holds only at
-- initial stages (Shulman, Stack semantics, 2010, §7; Elephant D1.2.13).
--
-- Local evidence on the two pieces of a binary cover glues to local
-- evidence on the stage when the statement glues over coproducts
-- (Glues, glueᴸ). Two local facts about stable statements combine on a
-- common refinement of their covers (zipᴸ, bothᴸ).
--
-- Stage-indexed statements are families P : ∀ {Δ} → Δ ⇒ Γ → Set p over
-- the maps into Γ (Kripke-style). Then cover (c ⊙ d) = cover c ∘ cover d
-- makes _>>=ᴸ_ need no equations.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Local
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (Level; _⊔_)
open import Data.Product.Base using (_,_; _×_; Σ-syntax; proj₁)
open import Function.Bundles using (module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Subobject.Lattice regular extensive
open import Categories.Internal.Cover regular extensive

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open Cocartesian (Extensive.cocartesian extensive) using ([_,_]; _+_; i₁; i₂; inject₁; inject₂; coproducts)
open import Categories.Category.Cocartesian 𝒞 using (module BinaryCoproducts)
open import Categories.Object.Coproduct 𝒞 using (IsCoproduct⇒Coproduct; up-to-iso)
open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Morphism 𝒞 using (_≅_)
open import Categories.Internal.Image regular using (IsIso⇒RegularEpi)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  variable
    p q r s : Level
    Γ Δ X Y : Obj
    S : Set s

------------------------------------------------------------------------
-- Descent along covers for forcing and for initial stages

-- Gluing a fact over a binary cover.
⊩-glue : ∀ {a : Γ ⇒ X} {φ : Sub X} (c : BinaryCover Γ) →
         a ∘ e₁ c ⊩ φ → a ∘ e₂ c ⊩ φ → a ⊩ φ
⊩-glue {φ = φ} c p q = ⊩-local′ {φ = φ} (BinaryCover.covers c) (⊩-[] {φ = φ} p q)

-- Restricting and gluing a fact about a pair ⟨ x , y ⟩; the pair forms
-- of ⊩-stable, ⊩-local and ⊩-glue.
⊩-later : ∀ {φ : Sub (X ×ᶜ Y)} {x : Γ ⇒ X} {y : Γ ⇒ Y} (h : Δ ⇒ Γ) →
          ⟨ x , y ⟩ ⊩ φ → ⟨ x ∘ h , y ∘ h ⟩ ⊩ φ
⊩-later {φ = φ} h p = ⊩-resp-≈ {φ = φ} ⟨⟩∘ (⊩-stable {φ = φ} h p)

⊩-local⟨⟩ : ∀ {φ : Sub (X ×ᶜ Y)} {x : Γ ⇒ X} {y : Γ ⇒ Y} (c : Cover Γ) →
            ⟨ x ∘ cover c , y ∘ cover c ⟩ ⊩ φ → ⟨ x , y ⟩ ⊩ φ
⊩-local⟨⟩ {φ = φ} c p = ⊩-local {φ = φ} c (⊩-resp-≈ (⟺ ⟨⟩∘) p)

glue⟨⟩ : ∀ {φ : Sub (X ×ᶜ Y)} {x : Γ ⇒ X} {y : Γ ⇒ Y} (c : BinaryCover Γ) →
         ⟨ x ∘ e₁ c , y ∘ e₁ c ⟩ ⊩ φ → ⟨ x ∘ e₂ c , y ∘ e₂ c ⟩ ⊩ φ → ⟨ x , y ⟩ ⊩ φ
glue⟨⟩ {φ = φ} c p q = ⊩-glue {φ = φ} c (⊩-resp-≈ (⟺ ⟨⟩∘) p) (⊩-resp-≈ (⟺ ⟨⟩∘) q)

-- Initial stages descend along covers.
initial-local : (c : Cover Γ) → IsInitial (Γ′ c) → IsInitial Γ
initial-local c i = to ⊩-⊥ (⊩-local {a = id} {φ = ⊥ₛ} c (⊩-initial i))

initial-glue : (c : BinaryCover Γ) → IsInitial (BinaryCover.Γ₁ c) → IsInitial (BinaryCover.Γ₂ c) →
               IsInitial Γ
initial-glue {Γ} c i₁ i₂ =
  to (⊩-⊥ {a = id {Γ}}) (⊩-glue {a = id} {φ = ⊥ₛ {Γ}} c (⊩-initial i₁) (⊩-initial i₂))

-- A map into a coproduct splits its domain (extensivity): the pullbacks
-- of the two injections cover it.
split-+ : ∀ {A B} (h : Δ ⇒ A + B) →
          Σ[ c ∈ BinaryCover Δ ] Σ[ h₁ ∈ BinaryCover.Γ₁ c ⇒ A ] Σ[ h₂ ∈ BinaryCover.Γ₂ c ⇒ B ]
            (h ∘ e₁ c ≈ i₁ ∘ h₁ × h ∘ e₂ c ≈ i₂ ∘ h₂)
split-+ h =
    record { e₁ = L.p₁ ; e₂ = R.p₁
           ; covers = IsIso⇒RegularEpi (record { inv = _≅_.to iso ; iso = _≅_.iso iso }) }
  , L.p₂ , R.p₂ , L.commute , R.commute
  where
  module L = Pullback (Extensive.pullback₁ extensive h)
  module R = Pullback (Extensive.pullback₂ extensive h)
  iso = up-to-iso (BinaryCoproducts.coproduct coproducts)
                  (IsCoproduct⇒Coproduct (Extensive.pullback-of-cp-is-cp extensive h))

------------------------------------------------------------------------
-- Stability: a stage-indexed statement moves along maps over Γ. This
-- packages restriction and ≈-transport as one call.

Stable : (P : ∀ {Δ} → Δ ⇒ Γ → Set p) → Set (o ⊔ ℓ ⊔ e ⊔ p)
Stable {Γ = Γ} P = ∀ {Δ Δ′} {k : Δ ⇒ Γ} {k′ : Δ′ ⇒ Γ} (j : Δ′ ⇒ Δ) → k ∘ j ≈ k′ → P k → P k′

⊩-Stable : ∀ {a : Γ ⇒ X} {φ : Sub X} → Stable (λ k → a ∘ k ⊩ φ)
⊩-Stable {φ = φ} j eq p = ⊩-resp-≈ {φ = φ} (assoc ○ (refl⟩∘⟨ eq)) (⊩-stable {φ = φ} j p)

⊩⟨⟩-Stable : ∀ {φ : Sub (X ×ᶜ Y)} {x : Γ ⇒ X} {y : Γ ⇒ Y} → Stable (λ k → ⟨ x ∘ k , y ∘ k ⟩ ⊩ φ)
⊩⟨⟩-Stable {φ = φ} j eq p =
  ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (assoc ○ (refl⟩∘⟨ eq)) (assoc ○ (refl⟩∘⟨ eq))) (⊩-later {φ = φ} j p)

-- Equations between elements are stable.
≈-Stable : ∀ {f g : Γ ⇒ X} → Stable (λ k → f ∘ k ≈ g ∘ k)
≈-Stable j eq p = (refl⟩∘⟨ ⟺ eq) ○ sym-assoc ○ (p ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ eq)

------------------------------------------------------------------------
-- The "locally" modality: P holds on some cover of Γ.

infix 4 _▸_

record Locally {p} {Γ : Obj} (P : ∀ {Δ} → Δ ⇒ Γ → Set p) : Set (o ⊔ ℓ ⊔ e ⊔ p) where
  constructor _▸_
  field
    cov : Cover Γ
    val : P (cover cov)

module _ {P : ∀ {Δ} → Δ ⇒ Γ → Set p} where

  pureᴸ : P id → Locally P
  pureᴸ x = idᶜ ▸ x

  mapᴸ : {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} → (∀ {Δ} (k : Δ ⇒ Γ) → P k → Q k) → Locally P → Locally Q
  mapᴸ f (c ▸ x) = c ▸ f (cover c) x

  infixl 1 _>>=ᴸ_
  -- Each step may refine the cover; the continuation is at the stage of
  -- the cover it is given, k.
  _>>=ᴸ_ : {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} →
           Locally P → (∀ {Δ} (k : Δ ⇒ Γ) → P k → Locally (λ j → Q (k ∘ j))) → Locally Q
  _>>=ᴸ_ {Q = Q} (c ▸ x) f = go (f (cover c) x)
    where
    go : Locally (λ j → Q (cover c ∘ j)) → Locally Q
    go (d ▸ y) = (c ⊙ d) ▸ y

  -- Moving a local fact to a later stage needs P to be stable.
  restrictᴸ : Stable P → (g : Δ ⇒ Γ) → Locally P → Locally (λ j → P (g ∘ j))
  restrictᴸ st g (c ▸ x) = go (pullback-cover c g)
    where
    go : PulledBack c g → Locally (λ j → P (g ∘ j))
    go (pulled d m eq) = d ▸ st m (⟺ eq) x

  -- Locally P is stable when P is: pull the cover back.
  Locally-Stable : Stable P → Stable (λ k → Locally (λ j → P (k ∘ j)))
  Locally-Stable st {k = k} {k′} j eq (c ▸ x) = go (pullback-cover c j)
    where
    go : PulledBack c j → Locally (λ i → P (k′ ∘ i))
    go (pulled d m sq) = d ▸ st m (pullʳ (⟺ sq) ○ sym-assoc ○ (eq ⟩∘⟨refl)) x

-- Combining two local facts, on a common refinement of their covers.
zipᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} {R : ∀ {Δ} → Δ ⇒ Γ → Set r} →
       Stable P → Stable Q → (∀ {Δ} (k : Δ ⇒ Γ) → P k → Q k → R k) →
       Locally P → Locally Q → Locally R
zipᴸ stP stQ f m n = m >>=ᴸ λ k x →
  mapᴸ (λ j y → f (k ∘ j) (stP j Equiv.refl x) y) (restrictᴸ stQ k n)

bothᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} →
        Stable P → Stable Q → Locally P → Locally Q → Locally (λ k → P k × Q k)
bothᴸ stP stQ = zipᴸ stP stQ (λ _ x y → x , y)

-- Gluing over a binary cover. A statement Glues when it passes from the
-- two summands of a coproduct of stages to the coproduct, i.e. it is a
-- sheaf for the coproduct part of the coherent topology (in an extensive
-- category a finite covering family {Γᵢ → Γ} is one cover ∐ Γᵢ → Γ).
-- Then local evidence on the two pieces of a binary cover is local
-- evidence on Γ, over the glued cover (glue-cover).
Glues : (P : ∀ {Δ} → Δ ⇒ Γ → Set p) → Set (o ⊔ ℓ ⊔ p)
Glues {Γ = Γ} P = ∀ {A B} {k₁ : A ⇒ Γ} {k₂ : B ⇒ Γ} → P k₁ → P k₂ → P [ k₁ , k₂ ]

glueᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Glues P → (b : BinaryCover Γ) →
        Locally (λ k → P (e₁ b ∘ k)) → Locally (λ k → P (e₂ b ∘ k)) → Locally P
glueᴸ gl b (c₁ ▸ x₁) (c₂ ▸ x₂) = glue-cover b c₁ c₂ ▸ gl x₁ x₂

joinᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Locally (λ k → Locally (λ j → P (k ∘ j))) → Locally P
joinᴸ m = m >>=ᴸ λ _ x → x

-- do-notation (open Locally-do): a bind takes the stage and the value
-- together, so `do (k , x) ← m ; …` binds the map k into Γ and x : P k.
module Locally-do where
  infixl 1 _>>=_
  _>>=_ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} → Locally P →
          (∀ {Δ} (kx : Σ[ k ∈ Δ ⇒ Γ ] P k) → Locally (λ j → Q (proj₁ kx ∘ j))) → Locally Q
  m >>= f = m >>=ᴸ λ k x → f (k , x)

------------------------------------------------------------------------
-- Eliminating a local witness: into a statement that descends.

-- S follows from P on any cover of Γ.
Descends : (P : ∀ {Δ} → Δ ⇒ Γ → Set p) → Set s → Set (o ⊔ ℓ ⊔ e ⊔ p ⊔ s)
Descends {Γ = Γ} P S = (c : Cover Γ) → P (cover c) → S

runᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Descends P S → Locally P → S
runᴸ d (c ▸ x) = d c x

-- The Σ-over-a-cover form used by the axioms (archimedean, located, …).
unpackᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Locally P → Σ[ c ∈ Cover Γ ] P (cover c)
unpackᴸ (c ▸ x) = c , x

-- The analogue of ‖-‖-rec: map into a statement that descends, then descend.
recᴸ : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} →
       Descends Q S → (∀ {Δ} (k : Δ ⇒ Γ) → P k → Q k) → Locally P → S
recᴸ d f m = runᴸ d (mapᴸ f m)

⊩-descends : ∀ {a : Γ ⇒ X} {φ : Sub X} → Descends (λ k → a ∘ k ⊩ φ) (a ⊩ φ)
⊩-descends {φ = φ} = ⊩-local {φ = φ}

⊩⟨⟩-descends : ∀ {φ : Sub (X ×ᶜ Y)} {x : Γ ⇒ X} {y : Γ ⇒ Y} →
               Descends (λ k → ⟨ x ∘ k , y ∘ k ⟩ ⊩ φ) (⟨ x , y ⟩ ⊩ φ)
⊩⟨⟩-descends {φ = φ} = ⊩-local⟨⟩ {φ = φ}

initial-descends : Descends {Γ = Γ} (λ {Δ} _ → IsInitial Δ) (IsInitial Γ)
initial-descends = initial-local

Locally-descends : {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Descends (λ k → Locally (λ j → P (k ∘ j))) (Locally P)
Locally-descends c x = joinᴸ (c ▸ x)

------------------------------------------------------------------------
-- The forcing clause of ∃ through Locally (compare ⊩-∃).

⊩-∃-elim : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ : Sub X} → a ⊩ ∃ₛ f φ →
           Locally (λ {Δ} k → Σ[ b ∈ Δ ⇒ X ] (f ∘ b ≈ a ∘ k × b ⊩ φ))
⊩-∃-elim f {φ} p = go (to (⊩-∃ f {φ}) p)
  where
  go : _ → Locally _
  go (c , b , eq , bφ) = c ▸ (b , eq , bφ)

⊩-∃-introᴸ : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ : Sub X} →
             Locally (λ {Δ} k → Σ[ b ∈ Δ ⇒ X ] (f ∘ b ≈ a ∘ k × b ⊩ φ)) → a ⊩ ∃ₛ f φ
⊩-∃-introᴸ f {φ} (c ▸ (b , eq , bφ)) = from (⊩-∃ f {φ}) (c , b , eq , bφ)

------------------------------------------------------------------------
-- Refutation: P holds only at initial stages. This is the forcing of
-- ¬ (⊩-¬ in Logic) and the shape of ≤ in an ordered field.

record Refute {p} {Γ : Obj} (P : ∀ {Δ} → Δ ⇒ Γ → Set p) : Set (o ⊔ ℓ ⊔ e ⊔ p) where
  constructor refuted
  field
    refuteᴿ : ∀ {Δ} (k : Δ ⇒ Γ) → P k → IsInitial Δ

open Refute public using (refuteᴿ)

module _ {P : ∀ {Δ} → Δ ⇒ Γ → Set p} where

  -- Refute is contravariant.
  mapᴿ : {Q : ∀ {Δ} → Δ ⇒ Γ → Set q} → (∀ {Δ} (k : Δ ⇒ Γ) → Q k → P k) → Refute P → Refute Q
  mapᴿ f r = refuted λ k x → refuteᴿ r k (f k x)

  -- Everything is refuted at an initial stage.
  initial⇒Refute : IsInitial Γ → Refute P
  initial⇒Refute i = refuted λ k _ → initial-from-map i k

  -- Refute P is stable when P is.
  Refute-Stable : Stable P → Stable (λ k → Refute (λ j → P (k ∘ j)))
  Refute-Stable st {k = k} {k′} j eq r = refuted λ i x →
    refuteᴿ r (j ∘ i) (st id (identityʳ ○ (⟺ eq ⟩∘⟨refl) ○ assoc) x)

  -- P here and its refutation: the stage is empty.
  absurdᴿ : Refute P → P id → IsInitial Γ
  absurdᴿ r x = refuteᴿ r id x

  refute-later : (g : Δ ⇒ Γ) → Refute P → Refute (λ j → P (g ∘ j))
  refute-later g r = refuted λ j x → refuteᴿ r (g ∘ j) x

  -- A refuted statement is refuted locally too: ¬ P ⇒ ¬ (locally P).
  refute-Locally : Refute P → Refute (λ k → Locally (λ j → P (k ∘ j)))
  refute-Locally r = refuted λ k m → runᴸ initial-descends (mapᴸ (λ j x → refuteᴿ r (k ∘ j) x) m)

  -- Refutation is local (for stable P).
  refute-local : Stable P → Locally (λ k → Refute (λ j → P (k ∘ j))) → Refute P
  refute-local st (c ▸ r) = refuted λ {Δ} k x → go k x (pullback-cover c k)
    where
    go : ∀ {Δ} (k : Δ ⇒ Γ) → P k → PulledBack c k → IsInitial Δ
    go k x (pulled d m eq) = initial-local d (refuteᴿ r m (st (cover d) eq x))

  Refute-descends : Stable P → Descends (λ k → Refute (λ j → P (k ∘ j))) (Refute P)
  Refute-descends st c r = refute-local st (c ▸ r)

-- Refutation glues over a coproduct of stages (for stable P): split
-- any later stage along the injections (split-+).
refute-+ : ∀ {A B} {P : ∀ {Δ} → Δ ⇒ A + B → Set p} → Stable P →
           Refute (λ j → P (i₁ ∘ j)) → Refute (λ j → P (i₂ ∘ j)) → Refute P
refute-+ st r₁ r₂ = refuted λ h x →
  let (c , h₁ , h₂ , eq₁ , eq₂) = split-+ h
  in initial-glue c (refuteᴿ r₁ h₁ (st (e₁ c) eq₁ x)) (refuteᴿ r₂ h₂ (st (e₂ c) eq₂ x))

-- ... and over the two pieces of a binary cover.
refute-glue : ∀ {P : ∀ {Δ} → Δ ⇒ Γ → Set p} → Stable P → (b : BinaryCover Γ) →
              Refute (λ j → P (e₁ b ∘ j)) → Refute (λ j → P (e₂ b ∘ j)) → Refute P
refute-glue {P = P} st b r₁ r₂ = refute-local st (glue-cover b idᶜ idᶜ ▸
  refute-+ (λ j eq x → st j (assoc ○ (refl⟩∘⟨ eq)) x)
    (refuted λ j x → refuteᴿ r₁ j (st id (identityʳ ○ sym-assoc ○ ((inject₁ ○ identityʳ) ⟩∘⟨refl)) x))
    (refuted λ j x → refuteᴿ r₂ j (st id (identityʳ ○ sym-assoc ○ ((inject₂ ○ identityʳ) ⟩∘⟨refl)) x)))
