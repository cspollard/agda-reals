{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The naturals in an ordered field object: n + 1 > 0, so every n + 1 is
-- invertible (the field is a PositivesInvertible ring, NumberObjects).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.OrderedField.Naturals
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; s) renaming (zero to zeroᴺ; suc to sucᴺ)
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open BinaryCover using (e₁; e₂)
open Cover using (Γ′; cover)

private
  variable
    Γ : Obj

-- n + 1 > 0 in any ordered field, by induction on the subobject
-- {n | 0 < n + 1} of ⊤ × N.
fromℕ-suc-pos : (F : OrderedField) (n : Γ ⇒ N) →
                OrderedField._<_ F (OrderedField.0# F) (fromℕᴿ (OrderedField.commutativeRing F) ∘ sucᴺ n)
fromℕ-suc-pos F n = out ! n (N-ind-⊩ φ base step ! n)
  where
  module F = OrderedField F
  ι = fromℕᴿ F.commutativeRing

  ψ : ⊤ ×ᶜ N ⇒ F.Carrier ×ᶜ F.Carrier
  ψ = ⟨ F.0# , ι ∘ s ∘ π₂ ⟩

  φ : Sub (⊤ ×ᶜ N)
  φ = ψ ^* F.<ₛ

  ψ-at : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → ψ ∘ ⟨ a , m ⟩ ≈ ⟨ F.0# , ι ∘ sucᴺ m ⟩
  ψ-at a m = ⟨⟩∘ ○ ⟨⟩-cong₂ (F.∘-0 _) (pullʳ (pullʳ project₂))

  into : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → F.0# F.< ι ∘ sucᴺ m → ⟨ a , m ⟩ ⊩ φ
  into a m p = from (⊩-^* ψ {F.<ₛ}) (⊩-resp-≈ (⟺ (ψ-at a m)) p)

  out : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → ⟨ a , m ⟩ ⊩ φ → F.0# F.< ι ∘ sucᴺ m
  out a m q = ⊩-resp-≈ (ψ-at a m) (to (⊩-^* ψ {F.<ₛ}) q)

  0<1 : ∀ {Δ} → F.0# {Δ} F.< F.1#
  0<1 = F.<-resp-≈ (F.∘-0 !) (F.∘-1 !) (F.<-stable ! F.0<1)

  base : ∀ {Δ} (a : Δ ⇒ ⊤) → ⟨ a , zeroᴺ ⟩ ⊩ φ
  base {Δ} a = into a zeroᴺ (F.<-resp-≈ refl (⟺ one) 0<1)
    where
    module H = CommutativeRingᴬ (F.homRing Δ)
    one : ι ∘ sucᴺ zeroᴺ ≈ F.1#
    one = fromℕᴿ-suc {F.commutativeRing} zeroᴺ ○ H.+-congʳ (fromℕᴿ-zero {F.commutativeRing}) ○ H.+-identityˡ F.1#

  step : ∀ {Δ} (a : Δ ⇒ ⊤) (m : Δ ⇒ N) → ⟨ a , m ⟩ ⊩ φ → ⟨ a , sucᴺ m ⟩ ⊩ φ
  step {Δ} a m q = into a (sucᴺ m)
    (F.<-resp-≈ refl (⟺ (fromℕᴿ-suc {F.commutativeRing} (sucᴺ m))) (F.<-trans (out a m q) x<x+1))
    where
    module H = CommutativeRingᴬ (F.homRing Δ)
    x = ι ∘ sucᴺ m
    x<x+1 : x F.< x F.+ F.1#
    x<x+1 = F.<-resp-≈ (H.+-identityˡ x) (H.+-comm F.1# x) (F.+-mono-< x 0<1)

-- So n + 1 is apart from 0, and has a (global) inverse. Opaque: the
-- inverse is built by descent along a cover, and unfolding it in the
-- types below (1/[1+ n ], embed) runs out of heap.
opaque
  positivesInvertible : (F : OrderedField) → PositivesInvertible (OrderedField.commutativeRing F)
  positivesInvertible F = F.inverse {x = x} x#0
    where
    module F = OrderedField F
    -- Implicits given explicitly, so that fromℕᴿ is not unfolded.
    x : N ⇒ F.Carrier
    x = fromℕᴿ F.commutativeRing ∘ s
    x#0 : x F.# F.0#
    x#0 = F.#-inr {x = x} {y = F.0#}
            (F.<-resp-≈ {x = F.0#} {x′ = F.0#} {y = fromℕᴿ F.commutativeRing ∘ sucᴺ id} {y′ = x}
               refl (refl⟩∘⟨ identityʳ) (fromℕ-suc-pos F id))

------------------------------------------------------------------------
-- A positive element below some natural lies within 1 of a natural,
-- locally. By induction on n over the subobject
--   {(γ, n) | z γ is within 1 of some k}  ∨  {(γ, n) | n < z γ + 1}
-- of Γ × N: at each step cotransitivity of n < n + 1 decides, locally,
-- between n < z (go on) and z < n + 1 (n is the witness).

module _ (F : OrderedField) where
  private
    module F = OrderedField F
    module H (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    ι = fromℕᴿ F.commutativeRing

    0<1 : ∀ {Δ} → F.0# {Δ} F.< F.1#
    0<1 = F.<-resp-≈ (F.∘-0 !) (F.∘-1 !) (F.<-stable ! F.0<1)

    <+1 : ∀ {Δ} (x : Δ ⇒ F.Carrier) → x F.< x F.+ F.1#
    <+1 {Δ} x = F.<-resp-≈ (H.+-identityˡ Δ x) (H.+-comm Δ F.1# x) (F.+-mono-< x 0<1)

    +1-∘ : ∀ {Δ Δ′} (u : Δ ⇒ F.Carrier) (g : Δ′ ⇒ Δ) → (u F.+ F.1#) ∘ g ≈ u ∘ g F.+ F.1#
    +1-∘ {Δ′ = Δ′} u g = F.∘-+ u F.1# g ○ H.+-congˡ Δ′ (F.∘-1 g)

    glue : ∀ {Δ X} {a : Δ ⇒ X} {φ : Sub X} (c : BinaryCover Δ) →
           a ∘ e₁ c ⊩ φ → a ∘ e₂ c ⊩ φ → a ⊩ φ
    glue {φ = φ} c p q = ⊩-local′ {φ = φ} (BinaryCover.covers c) (⊩-[] {φ = φ} p q)

  near-ℕ : ∀ {Γ} {z : Γ ⇒ F.Carrier} {b : Γ ⇒ N} → F.0# F.< z → z F.+ F.1# F.< ι ∘ b →
           Σ[ c ∈ Cover Γ ] Σ[ k ∈ Γ′ c ⇒ N ]
             (ι ∘ k F.< z ∘ cover c F.+ F.1# × z ∘ cover c F.< ι ∘ k F.+ F.1#)
  near-ℕ {Γ} {z} {b} 0<z z+1<b =
    let (c , l , r) = φ-elim (N-ind-⊩ φ base step id b)
        e : id ⊩ Eₛ
        e = glue c l (⊩-initial (F.<-asym r (b-bound c)))
        (c′ , h , π₁h , hS) = to (⊩-∃ π₁ {Sₛ}) e
        (hR , hU) = to (⊩-∧ {φ = Rₛ} {Uₛ}) hS
        zh = refl⟩∘⟨ (π₁h ○ identityˡ)
    in c′ , π₂ ∘ h
       , F.<-resp-≈ refl (H.+-congʳ _ zh) (R-out (⊩-resp-≈ (⟺ g-η) hR))
       , F.<-resp-≈ zh refl (U-out (⊩-resp-≈ (⟺ g-η) hU))
    where
    Rₛ Uₛ Sₛ φ : Sub (Γ ×ᶜ N)
    Rₛ = ⟨ ι ∘ π₂ , (z ∘ π₁) F.+ F.1# ⟩ ^* F.<ₛ
    Uₛ = ⟨ z ∘ π₁ , (ι ∘ π₂) F.+ F.1# ⟩ ^* F.<ₛ
    Sₛ = Rₛ ∧ₛ Uₛ
    Eₛ : Sub Γ
    Eₛ = ∃ₛ π₁ Sₛ
    φ = (π₁ ^* Eₛ) ∨ₛ Rₛ

    R′ U′ : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ N → Set _
    R′ a m = ι ∘ m F.< z ∘ a F.+ F.1#
    U′ a m = z ∘ a F.< ι ∘ m F.+ F.1#

    ^*< : ∀ {Δ} (u v : Γ ×ᶜ N ⇒ F.Carrier) (h : Δ ⇒ Γ ×ᶜ N) →
          h ⊩ ⟨ u , v ⟩ ^* F.<ₛ ⇔ u ∘ h F.< v ∘ h
    ^*< u v h = mk⇔ (λ p → ⊩-resp-≈ ⟨⟩∘ (to (⊩-^* ⟨ u , v ⟩ {F.<ₛ}) p))
                    (λ q → from (⊩-^* ⟨ u , v ⟩ {F.<ₛ}) (⊩-resp-≈ (⟺ ⟨⟩∘) q))

    module _ {Δ} {a : Δ ⇒ Γ} {m : Δ ⇒ N} where
      at-ι : (ι ∘ π₂) ∘ ⟨ a , m ⟩ ≈ ι ∘ m
      at-ι = pullʳ project₂

      at-z : (z ∘ π₁) ∘ ⟨ a , m ⟩ ≈ z ∘ a
      at-z = pullʳ project₁

      R-in : R′ a m → ⟨ a , m ⟩ ⊩ Rₛ
      R-in r = from (^*< _ _ _) (F.<-resp-≈ (⟺ at-ι) (⟺ (+1-∘ _ _ ○ H.+-congʳ _ at-z)) r)

      R-out : ⟨ a , m ⟩ ⊩ Rₛ → R′ a m
      R-out p = F.<-resp-≈ at-ι (+1-∘ _ _ ○ H.+-congʳ _ at-z) (to (^*< _ _ _) p)

      U-in : U′ a m → ⟨ a , m ⟩ ⊩ Uₛ
      U-in u = from (^*< _ _ _) (F.<-resp-≈ (⟺ at-z) (⟺ (+1-∘ _ _ ○ H.+-congʳ _ at-ι)) u)

      U-out : ⟨ a , m ⟩ ⊩ Uₛ → U′ a m
      U-out p = F.<-resp-≈ at-z (+1-∘ _ _ ○ H.+-congʳ _ at-ι) (to (^*< _ _ _) p)

      E-in : R′ a m → U′ a m → a ⊩ Eₛ
      E-in r u = ⊩-resp-≈ project₁ (⊩-∃-intro π₁ {Sₛ} (from (⊩-∧ {φ = Rₛ} {Uₛ}) (R-in r , U-in u)))

      φ-intro₁ : a ⊩ Eₛ → ⟨ a , m ⟩ ⊩ φ
      φ-intro₁ e = ⊩-∨₁ {φ = π₁ ^* Eₛ} {Rₛ} (from (⊩-^* π₁ {Eₛ}) (⊩-resp-≈ (⟺ project₁) e))

      φ-intro₂ : R′ a m → ⟨ a , m ⟩ ⊩ φ
      φ-intro₂ r = ⊩-∨₂ {φ = π₁ ^* Eₛ} {Rₛ} (R-in r)

    module _ {Δ} {a : Δ ⇒ Γ} {m : Δ ⇒ N} where
      φ-elim : ⟨ a , m ⟩ ⊩ φ → Σ[ c ∈ BinaryCover Δ ] (a ∘ e₁ c ⊩ Eₛ × R′ (a ∘ e₂ c) (m ∘ e₂ c))
      φ-elim p =
        let (c , l , r) = to (⊩-∨ {a = ⟨ a , m ⟩} {π₁ ^* Eₛ} {Rₛ}) p
        in c , ⊩-resp-≈ (pullˡ project₁) (to (⊩-^* π₁ {Eₛ}) l) , R-out (⊩-resp-≈ ⟨⟩∘ r)

      glue-φ : (c : BinaryCover Δ) → ⟨ a ∘ e₁ c , m ∘ e₁ c ⟩ ⊩ φ → ⟨ a ∘ e₂ c , m ∘ e₂ c ⟩ ⊩ φ →
               ⟨ a , m ⟩ ⊩ φ
      glue-φ c p q = glue c (⊩-resp-≈ (⟺ ⟨⟩∘) p) (⊩-resp-≈ (⟺ ⟨⟩∘) q)

    R-stable : ∀ {Δ Δ′} {a : Δ ⇒ Γ} {m : Δ ⇒ N} (g : Δ′ ⇒ Δ) → R′ a m → R′ (a ∘ g) (m ∘ g)
    R-stable {a = a} g r = F.<-resp-≈ assoc (+1-∘ (z ∘ a) g ○ H.+-congʳ _ assoc) (F.<-stable g r)

    b-bound : ∀ (c : BinaryCover Γ) → z ∘ id ∘ e₂ c F.+ F.1# F.< ι ∘ b ∘ e₂ c
    b-bound c = F.<-resp-≈ (+1-∘ z _ ○ H.+-congʳ _ (refl⟩∘⟨ ⟺ identityˡ)) assoc (F.<-stable _ z+1<b)

    base : ∀ {Δ} (a : Δ ⇒ Γ) → ⟨ a , zeroᴺ ⟩ ⊩ φ
    base a = φ-intro₂ (F.<-resp-≈ (⟺ (fromℕᴿ-zero {F.commutativeRing})) refl
               (F.<-trans (F.<-resp-≈ (F.∘-0 a) refl (F.<-stable a 0<z)) (<+1 _)))

    -- Either z γ is near n, or n + 1 < z γ + 1.
    step₂ : ∀ {Δ} (a : Δ ⇒ Γ) (m : Δ ⇒ N) → R′ a m → ⟨ a , sucᴺ m ⟩ ⊩ φ
    step₂ a m r =
      let (c , l , u) = F.<-cotrans (<+1 (ι ∘ m)) (z ∘ a)
      in glue-φ c
           (⊩-resp-≈ (⟨⟩-cong₂ refl sym-assoc) (φ-intro₂
             (F.<-resp-≈ (H.+-congʳ _ assoc ○ ⟺ (fromℕᴿ-suc {F.commutativeRing} (m ∘ e₁ c)))
                         (H.+-congʳ _ assoc) (F.+-mono-< F.1# l))))
           (φ-intro₁ (E-in (R-stable (e₂ c) r)
             (F.<-resp-≈ assoc (+1-∘ _ _ ○ H.+-congʳ _ assoc) u)))

    step : ∀ {Δ} (a : Δ ⇒ Γ) (m : Δ ⇒ N) → ⟨ a , m ⟩ ⊩ φ → ⟨ a , sucᴺ m ⟩ ⊩ φ
    step a m p =
      let (c , l , r) = φ-elim p
      in glue-φ c (φ-intro₁ l)
           (⊩-resp-≈ (⟨⟩-cong₂ refl sym-assoc) (step₂ (a ∘ e₂ c) (m ∘ e₂ c) r))
