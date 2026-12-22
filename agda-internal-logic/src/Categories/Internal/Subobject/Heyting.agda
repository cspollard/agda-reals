{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Heyting categories: a coherent category in which every reindexing f^*
-- has a right adjoint ∀_f (Johnstone, Elephant A1.4.10–13).
--
-- Implication is derived, S ⇨ T = ∀_{ι S} (ι S)^* T (Elephant A1.4.13),
-- making each Sub X a Heyting algebra. Toposes and regular LCCCs (for
-- example Setoids) are Heyting categories.
--
-- As in Lattice, everything goes through forcing: ∀ and ⇨ get their
-- Kripke–Joyal clauses (Elephant D1.2.13) first, and the laws are then
-- proved pointwise.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Subobject.Heyting
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Lattice using (IsHeytingAlgebra)

open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Morphism.Reasoning 𝒞
open import Categories.Internal.Subobject.Lattice regular extensive

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)

private
  variable
    Γ X Y : Obj

record HeytingSubobjects : Set (o ⊔ ℓ ⊔ e) where
  field
    ∀ₛ    : (f : X ⇒ Y) → Sub X → Sub Y
    -- f^* ⊣ ∀_f
    ^*⊣∀ : ∀ (f : X ⇒ Y) {S T} → f ^* S ≤ₛ T ⇔ S ≤ₛ ∀ₛ f T

module HeytingSubobjects-Properties (H : HeytingSubobjects) where
  open HeytingSubobjects H

  -- Forcing ∀: a forces ∀_f φ when every element over a stage above Γ
  -- that f sends to a is in φ.
  ⊩-∀ : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ} →
        a ⊩ ∀ₛ f φ ⇔ (∀ {Δ} (g : Δ ⇒ Γ) (b : Δ ⇒ X) → f ∘ b ≈ a ∘ g → b ⊩ φ)
  ⊩-∀ {a = a} f {φ} = mk⇔
    (λ a⊩ {_} g b eq → ⊩-≤ {φ = f ^* ∀ₛ f φ} {φ} counit
       (from (⊩-^* f {∀ₛ f φ}) (⊩-resp-≈ (⟺ eq) (⊩-stable g a⊩))))
    (λ h → ⊩-≤ {φ = ∃ₛ a ⊤ₛ} {∀ₛ f φ} (to (^*⊣∀ f {∃ₛ a ⊤ₛ} {φ}) (⊩⇒≤ {φ = f ^* ∃ₛ a ⊤ₛ} {φ}
         (let (c , b′ , eq , _) = to (⊩-∃ a {⊤ₛ}) (to (⊩-^* f {∃ₛ a ⊤ₛ}) (⊩-ι (f ^* ∃ₛ a ⊤ₛ)))
          in ⊩-local c (h {_} b′ _ (sym-assoc ○ ⟺ eq)))))
       (⊩-resp-≈ identityʳ (⊩-∃-intro a {⊤ₛ} ⊩-⊤)))
    where
    counit : f ^* ∀ₛ f φ ≤ₛ φ
    counit = from (^*⊣∀ f {∀ₛ f φ} {φ}) (≤ₛ-refl {x = ∀ₛ f φ})

  -- Using ∀ at the current stage.
  ⊩-∀-now : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ} → a ⊩ ∀ₛ f φ → (b : Γ ⇒ X) → f ∘ b ≈ a → b ⊩ φ
  ⊩-∀-now f {φ} p b eq = to (⊩-∀ f {φ}) p id b (eq ○ ⟺ identityʳ)

  ∀-cong : ∀ (f : X ⇒ Y) {S T} → S ≅ₛ T → ∀ₛ f S ≅ₛ ∀ₛ f T
  ∀-cong f {S} {T} eq = ⊩-ext {φ = ∀ₛ f S} {∀ₛ f T} (mk⇔
    (λ h → from (⊩-∀ f {T}) λ g b e → ⊩-≅ {φ = S} {T} eq (to (⊩-∀ f {S}) h g b e))
    (λ h → from (⊩-∀ f {S}) λ g b e → ⊩-≅ {φ = T} {S} (≅ₛ-sym {x = S} {T} eq) (to (⊩-∀ f {T}) h g b e)))

  ∀-id : ∀ {S : Sub X} → ∀ₛ id S ≅ₛ S
  ∀-id {S = S} = ⊩-ext {φ = ∀ₛ id S} {S} (mk⇔
    (λ h → ⊩-∀-now id {S} h _ identityˡ)
    (λ h → from (⊩-∀ id {S}) λ g b e → ⊩-resp-≈ (⟺ e ○ identityˡ) (⊩-stable g h)))

  ∀-∘ : ∀ {Z} (f : X ⇒ Y) (g : Y ⇒ Z) {S} → ∀ₛ (g ∘ f) S ≅ₛ ∀ₛ g (∀ₛ f S)
  ∀-∘ f g {S} = ⊩-ext {φ = ∀ₛ (g ∘ f) S} {∀ₛ g (∀ₛ f S)} λ {_} {a} → mk⇔
    (λ h → from (⊩-∀ g {∀ₛ f S}) λ k c e → from (⊩-∀ f {S}) λ k′ b e′ →
       to (⊩-∀ (g ∘ f) {S}) h (k ∘ k′) b
         (assoc ○ (refl⟩∘⟨ e′) ○ extendʳ e))
    (λ h → from (⊩-∀ (g ∘ f) {S}) λ k b e →
       ⊩-∀-now f {S} (to (⊩-∀ g {∀ₛ f S}) h k (f ∘ b) (sym-assoc ○ e)) b Equiv.refl)

  infixr 5 _⇨ₛ_

  -- Implication: S ⇨ T = ∀_{ι S} (ι S)^* T (Elephant A1.4.13).
  _⇨ₛ_ : Sub X → Sub X → Sub X
  S ⇨ₛ T = ∀ₛ (ιₛ S) (ιₛ S ^* T)

  ¬ₛ_ : Sub X → Sub X
  ¬ₛ S = S ⇨ₛ ⊥ₛ

  -- Forcing ⇨: Kripke implication over later stages.
  ⊩-⇨ : ∀ {a : Γ ⇒ X} {φ ψ} →
        a ⊩ φ ⇨ₛ ψ ⇔ (∀ {Δ} (g : Δ ⇒ Γ) → a ∘ g ⊩ φ → a ∘ g ⊩ ψ)
  ⊩-⇨ {a = a} {φ} {ψ} = mk⇔
    (λ a⊩ {_} g (mk⊩ w fac) →
       ⊩-resp-≈ fac (to (⊩-^* (ιₛ φ) {ψ}) (to (⊩-∀ (ιₛ φ) {ιₛ φ ^* ψ}) a⊩ g w fac)))
    (λ h → from (⊩-∀ (ιₛ φ) {ιₛ φ ^* ψ}) λ g b eq →
       from (⊩-^* (ιₛ φ) {ψ}) (⊩-resp-≈ (⟺ eq) (h {_} g (mk⊩ b eq))))

  -- Using ⇨ at the current stage.
  ⊩-⇨-now : ∀ {a : Γ ⇒ X} {φ ψ} → a ⊩ φ ⇨ₛ ψ → a ⊩ φ → a ⊩ ψ
  ⊩-⇨-now {φ = φ} {ψ} p x =
    ⊩-resp-≈ identityʳ (to (⊩-⇨ {φ = φ} {ψ}) p id (⊩-resp-≈ (⟺ identityʳ) x))

  ∀-mono : ∀ (f : X ⇒ Y) {S T} → S ≤ₛ T → ∀ₛ f S ≤ₛ ∀ₛ f T
  ∀-mono f {S} {T} p = ⊩⇒≤ {φ = ∀ₛ f S} {∀ₛ f T} (from (⊩-∀ f {T}) λ g b eq →
    ⊩-≤ {φ = S} {T} p (to (⊩-∀ f {S}) (⊩-ι (∀ₛ f S)) g b eq))

  Sub-isHeytingAlgebra : IsHeytingAlgebra (_≅ₛ_ {X}) _≤ₛ_ _∨ₛ_ _∧ₛ_ _⇨ₛ_ ⊤ₛ ⊥ₛ
  Sub-isHeytingAlgebra = record
    { isBoundedLattice = Sub-isBoundedLattice
    ; exponential      = λ w x y →
        (λ p → ⊩⇒≤ {φ = w} {x ⇨ₛ y} (from (⊩-⇨ {φ = x} {y}) λ g wx →
           ⊩-≤ {φ = w ∧ₛ x} {y} p (from (⊩-∧ {φ = w} {x}) (⊩-stable g (⊩-ι w) , wx))))
      , (λ q → let (ww , wx) = to (⊩-∧ {φ = w} {x}) (⊩-ι (w ∧ₛ x)) in
           ⊩⇒≤ {φ = w ∧ₛ x} {y} (⊩-resp-≈ identityʳ
             (to (⊩-⇨ {φ = x} {y}) (⊩-≤ {φ = w} {x ⇨ₛ y} q ww) id (⊩-resp-≈ (⟺ identityʳ) wx))))
    }

  -- Stability under reindexing
  ^*-⇨ : ∀ (f : X ⇒ Y) {S T} → f ^* (S ⇨ₛ T) ≅ₛ f ^* S ⇨ₛ f ^* T
  ^*-⇨ f {S} {T} = ⊩-ext {φ = f ^* (S ⇨ₛ T)} {f ^* S ⇨ₛ f ^* T} λ {_} {a} → mk⇔
    (λ h → from (⊩-⇨ {a = a} {φ = f ^* S} {f ^* T}) λ g aS →
       from (⊩-^* {a = a ∘ g} f {T}) (⊩-resp-≈ {φ = T} assoc
         (to (⊩-⇨ {a = f ∘ a} {φ = S} {T}) (to (⊩-^* {a = a} f {S ⇨ₛ T}) h) g
           (⊩-resp-≈ {φ = S} sym-assoc (to (⊩-^* {a = a ∘ g} f {S}) aS)))))
    (λ h → from (⊩-^* {a = a} f {S ⇨ₛ T}) (from (⊩-⇨ {a = f ∘ a} {φ = S} {T}) λ g aS →
       ⊩-resp-≈ {φ = T} sym-assoc (to (⊩-^* {a = a ∘ g} f {T})
         (to (⊩-⇨ {a = a} {φ = f ^* S} {f ^* T}) h g
           (from (⊩-^* {a = a ∘ g} f {S}) (⊩-resp-≈ {φ = S} assoc aS))))))

  ^*-¬ : ∀ (f : X ⇒ Y) {S} → f ^* (¬ₛ S) ≅ₛ ¬ₛ (f ^* S)
  ^*-¬ f {S} = ⊩-ext λ {_} {a} → mk⇔
    (λ h → from (⊩-⇨ {a = a} {φ = f ^* S}) λ g x →
       ⊥-move (to (⊩-⇨ {a = f ∘ a} {φ = S}) (to (⊩-^* {a = a} f {¬ₛ S}) h) g
         (⊩-resp-≈ {φ = S} sym-assoc (to (⊩-^* {a = a ∘ g} f {S}) x))))
    (λ h → from (⊩-^* {a = a} f {¬ₛ S}) (from (⊩-⇨ {a = f ∘ a} {φ = S}) λ g x →
       ⊥-move (to (⊩-⇨ {a = a} {φ = f ^* S}) h g
         (from (⊩-^* {a = a ∘ g} f {S}) (⊩-resp-≈ {φ = S} assoc x)))))
    where
    ⊥-move : ∀ {Δ A B} {b : Δ ⇒ A} {c : Δ ⇒ B} → b ⊩ ⊥ₛ → c ⊩ ⊥ₛ
    ⊥-move {b = b} {c} p = from (⊩-⊥ {a = c}) (to (⊩-⊥ {a = b}) p)

  ∀-Beck–Chevalley : ∀ {A B C} {f : A ⇒ B} {g : C ⇒ B} (p : Pullback f g) {S} →
                     g ^* ∀ₛ f S ≅ₛ ∀ₛ (Pullback.p₂ p) (Pullback.p₁ p ^* S)
  ∀-Beck–Chevalley {f = f} {g} p {S} =
    ⊩-ext {φ = g ^* ∀ₛ f S} {∀ₛ P.p₂ (P.p₁ ^* S)} (mk⇔
    (λ h → from (⊩-∀ P.p₂ {P.p₁ ^* S}) λ k b′ eq →
       from (⊩-^* P.p₁ {S}) (to (⊩-∀ f {S}) (to (⊩-^* g {∀ₛ f S}) h) k (P.p₁ ∘ b′)
         (extendʳ P.commute ○ (refl⟩∘⟨ eq) ○ sym-assoc)))
    (λ h → from (⊩-^* g {∀ₛ f S}) (from (⊩-∀ f {S}) λ k b eq →
       let eq′ = eq ○ assoc in
       ⊩-resp-≈ (P.p₁∘universal≈h₁ {eq = eq′})
         (to (⊩-^* P.p₁ {S}) (to (⊩-∀ P.p₂ {P.p₁ ^* S}) h k (P.universal eq′)
           (P.p₂∘universal≈h₂ {eq = eq′}))))))
    where module P = Pullback p
