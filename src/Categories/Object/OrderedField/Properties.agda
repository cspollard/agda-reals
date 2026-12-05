{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Arithmetic of the order in an ordered field object, at generalised
-- elements (Troelstra–van Dalen, Constructivism in Mathematics 5.2).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.OrderedField.Properties
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties
import Reals.RingSolver as RingSolver

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; ⟨⟩∘)
open Terminal (Cartesian.terminal cartesian) using (!)
open BinaryCover using (e₁; e₂)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open Cocartesian (Extensive.cocartesian extensive) using (i₁; i₂) renaming (_+_ to _⊕_)

private
  variable
    Γ Δ : Obj


module _ (F : OrderedField) where
  open OrderedField F

  private
    module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
    module HP (Γ : Obj) = RingProperties (CommutativeRingᴬ.ring (homRing Γ))
    module RS (Γ : Obj) = RingSolver (homRing Γ)

  ----------------------------------------------------------------------
  -- Ring identities used throughout

  -- (u + a) − a = u
  add-sub : ∀ (u a : Γ ⇒ Carrier) → (u + a) - a ≈ u
  add-sub {Γ} u a = H.+-assoc Γ u a (- a) ○ H.+-congˡ Γ (H.-‿inverseʳ Γ a) ○ H.+-identityʳ Γ u

  -- (u − a) + a = u
  sub-add : ∀ (u a : Γ ⇒ Carrier) → (u - a) + a ≈ u
  sub-add {Γ} u a = H.+-assoc Γ u (- a) a ○ H.+-congˡ Γ (H.-‿inverseˡ Γ a) ○ H.+-identityʳ Γ u

  -- a + (b − a) = b
  add-diff : ∀ (a b : Γ ⇒ Carrier) → a + (b - a) ≈ b
  add-diff {Γ} a b = H.+-congˡ Γ (H.+-comm Γ b (- a)) ○ H.sym Γ (H.+-assoc Γ a (- a) b)
                   ○ H.+-congʳ Γ (H.-‿inverseʳ Γ a) ○ H.+-identityˡ Γ b

  -- r + s = q ⇒ q − r = s
  diff-eq : ∀ {r s q : Γ ⇒ Carrier} → r + s ≈ q → q - r ≈ s
  diff-eq {Γ} {r} {s} {q} eq =
      H.+-congʳ Γ (H.sym Γ eq ○ H.+-comm Γ r s) ○ H.+-assoc Γ s r (- r)
    ○ H.+-congˡ Γ (H.-‿inverseʳ Γ r) ○ H.+-identityʳ Γ s

  +1-∘ : ∀ (u : Γ ⇒ Carrier) (g : Δ ⇒ Γ) → (u + 1#) ∘ g ≈ u ∘ g + 1#
  +1-∘ {Δ = Δ} u g = ∘-+ u 1# g ○ H.+-congˡ Δ (∘-1 g)

  0<1′ : 0# {Γ} < 1#
  0<1′ = <-resp-≈ (∘-0 !) (∘-1 !) (<-stable ! 0<1)

  +-monoˡ-< : ∀ {x y : Γ ⇒ Carrier} (z : Γ ⇒ Carrier) → x < y → z + x < z + y
  +-monoˡ-< {Γ} {x} {y} z p = <-resp-≈ (H.+-comm Γ x z) (H.+-comm Γ y z) (+-mono-< z p)

  ----------------------------------------------------------------------
  -- x < y iff 0 < y - x

  <⇒0<- : ∀ {x y : Γ ⇒ Carrier} → x < y → 0# < y - x
  <⇒0<- {Γ} {x} {y} p = <-resp-≈ (H.-‿inverseʳ Γ x) refl (+-mono-< (- x) p)

  0<-⇒< : ∀ {x y : Γ ⇒ Carrier} → 0# < y - x → x < y
  0<-⇒< {Γ} {x} {y} p = <-resp-≈ (H.+-identityˡ Γ x) eq (+-mono-< x p)
    where
    eq : (y - x) + x ≈ y
    eq = H.+-assoc Γ y (- x) x ○ H.+-congˡ Γ (H.-‿inverseˡ Γ x) ○ H.+-identityʳ Γ y

  neg-pos : ∀ {x : Γ ⇒ Carrier} → x < 0# → 0# < - x
  neg-pos {Γ} {x} p = <-resp-≈ refl (H.+-identityˡ Γ (- x)) (<⇒0<- p)

  pos-neg : ∀ {x : Γ ⇒ Carrier} → 0# < - x → x < 0#
  pos-neg {Γ} {x} p = 0<-⇒< (<-resp-≈ refl (⟺ (H.+-identityˡ Γ (- x))) p)

  ----------------------------------------------------------------------
  -- Multiplication

  ·-#0ˡ : ∀ {x y : Γ ⇒ Carrier} → x · y # 0# → x # 0#
  ·-#0ˡ {Γ} {x} {y} p =
    let (z , eq) = inverse p in invertible⇒# {y = y · z} (⟺ (H.*-assoc Γ x y z) ○ eq)

  -- A factor of a positive product with a positive factor is positive.
  pos-cancel : ∀ {x p : Γ ⇒ Carrier} → 0# < p → 0# < x · p → 0# < x
  pos-cancel {Γ} {x} {p} 0<p 0<xp =
    let (c , l , r) = to #⇔ (·-#0ˡ (#-inr 0<xp))
    in glue⟨⟩ {φ = <ₛ} c (⊩-initial (negative (e₁ c) l)) r
    where
    -- x < 0 is impossible: then x · p < 0.
    negative : ∀ {Δ} (g : Δ ⇒ Γ) → x ∘ g < 0# ∘ g → IsInitial Δ
    negative {Δ} g q = <-asym (<-resp-≈ (∘-0 g) (∘-· x p g) (<-stable g 0<xp)) xp<0
      where
      x′ = x ∘ g
      p′ = p ∘ g
      xp<0 : x′ · p′ < 0#
      xp<0 = pos-neg (<-resp-≈ refl (⟺ (HP.-‿distribˡ-* Δ x′ p′))
               (·-pos (neg-pos (<-resp-≈ refl (∘-0 g) q))
                      (<-resp-≈ (∘-0 g) refl (<-stable g 0<p))))

  -- The inverse of a positive element is positive.
  inv-pos : ∀ {p q : Γ ⇒ Carrier} → 0# < p → p · q ≈ 1# → 0# < q
  inv-pos {Γ} {p} {q} 0<p eq = pos-cancel 0<p (<-resp-≈ refl (⟺ eq ○ H.*-comm Γ p q) 0<1′)

  ·-monoʳ-< : ∀ {x y c : Γ ⇒ Carrier} → 0# < c → x < y → x · c < y · c
  ·-monoʳ-< {Γ} {x} {y} {c} 0<c p = 0<-⇒< (<-resp-≈ refl eq (·-pos (<⇒0<- p) 0<c))
    where
    eq : (y - x) · c ≈ y · c - x · c
    eq = H.distribʳ Γ c y (- x) ○ H.+-congˡ Γ (⟺ (HP.-‿distribˡ-* Γ x c))

  ----------------------------------------------------------------------
  -- No least or greatest elements, and midpoints

  <+1 : ∀ (x : Γ ⇒ Carrier) → x < x + 1#
  <+1 {Γ} x = <-resp-≈ (H.+-identityʳ Γ x) refl (+-monoˡ-< x 0<1′)

  -1< : ∀ (x : Γ ⇒ Carrier) → x - 1# < x
  -1< {Γ} x = <-resp-≈ refl (sub-add x 1#) (<+1 (x - 1#))

  -- Between x < y lies (x + y) / 2.
  dense : ∀ {x y : Γ ⇒ Carrier} → x < y → Σ[ m ∈ Γ ⇒ Carrier ] (x < m × m < y)
  dense {Γ} {x} {y} p = go (inverse (#-inr 0<2))
    where
    two : Γ ⇒ Carrier
    two = 1# + 1#
    0<2 : 0# < two
    0<2 = <-trans 0<1′ (<-resp-≈ (H.+-identityˡ Γ 1#) refl (+-mono-< 1# 0<1′))
    go : Σ[ h ∈ Γ ⇒ Carrier ] two · h ≈ 1# → Σ[ m ∈ Γ ⇒ Carrier ] (x < m × m < y)
    go (h , eq) = (x + y) · h
                , <-resp-≈ (half x) refl (·-monoʳ-< 0<h (+-monoˡ-< x p))
                , <-resp-≈ refl (half y) (·-monoʳ-< 0<h (+-mono-< y p))
      where
      0<h : 0# < h
      0<h = inv-pos 0<2 eq
      double : ∀ (u : Γ ⇒ Carrier) → u · two ≈ u + u
      double u = H.distribˡ Γ u 1# 1# ○ H.+-cong Γ (H.*-identityʳ Γ u) (H.*-identityʳ Γ u)
      half : ∀ (u : Γ ⇒ Carrier) → (u + u) · h ≈ u
      half u = H.*-cong Γ (⟺ (double u)) refl ○ H.*-assoc Γ u two h
             ○ H.*-cong Γ refl eq ○ H.*-identityʳ Γ u

  ----------------------------------------------------------------------
  -- ≤: congruence, translation, negation

  ≤-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≈ x′ → y ≈ y′ → x ≤ y → x′ ≤ y′
  ≤-resp-≈ p q (mk≤ f) = mk≤ λ g r → f g (<-resp-≈ (⟺ q ⟩∘⟨refl) (⟺ p ⟩∘⟨refl) r)

  -- ≤ glues over a coproduct of stages (refute-+).
  ≤-split : ∀ {A B} {x y : A ⊕ B ⇒ Carrier} → x ∘ i₁ ≤ y ∘ i₁ → x ∘ i₂ ≤ y ∘ i₂ → x ≤ y
  ≤-split {x = x} {y} (mk≤ f₁) (mk≤ f₂) = mk≤ λ h r →
    refuteᴿ (refute-+ st (refuted λ j q → f₁ j (<-resp-≈ sym-assoc sym-assoc q))
                         (refuted λ j q → f₂ j (<-resp-≈ sym-assoc sym-assoc q))) h r
    where
    st : Stable (λ k → y ∘ k < x ∘ k)
    st j eq q = <-resp-≈ (assoc ○ (refl⟩∘⟨ eq)) (assoc ○ (refl⟩∘⟨ eq)) (<-stable j q)

  -- x − z < y − z from x < y, and back.
  +-cancelʳ-< : ∀ {x y : Γ ⇒ Carrier} (z : Γ ⇒ Carrier) → x + z < y + z → x < y
  +-cancelʳ-< {Γ} {x} {y} z p = <-resp-≈ (cancel x) (cancel y) (+-mono-< (- z) p)
    where
    cancel : ∀ u → (u + z) - z ≈ u
    cancel u = H.+-assoc Γ u z (- z) ○ H.+-congˡ Γ (H.-‿inverseʳ Γ z) ○ H.+-identityʳ Γ u

  +-monoʳ-≤ : ∀ {x y : Γ ⇒ Carrier} (z : Γ ⇒ Carrier) → x ≤ y → x + z ≤ y + z
  +-monoʳ-≤ {Γ} {x} {y} z (mk≤ f) = mk≤ λ {Δ} g r →
    f g (+-cancelʳ-< (z ∘ g) (<-resp-≈ (∘-+ y z g) (∘-+ x z g) r))

  +-monoˡ-≤ : ∀ {x y : Γ ⇒ Carrier} (z : Γ ⇒ Carrier) → x ≤ y → z + x ≤ z + y
  +-monoˡ-≤ {Γ} {x} {y} z p = ≤-resp-≈ (H.+-comm Γ x z) (H.+-comm Γ y z) (+-monoʳ-≤ z p)

  +-mono-≤ : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≤ x′ → y ≤ y′ → x + y ≤ x′ + y′
  +-mono-≤ {x′ = x′} {y = y} p q = ≤-trans (+-monoʳ-≤ y p) (+-monoˡ-≤ x′ q)

  +-mono-<-≤ : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x < x′ → y ≤ y′ → x + y < x′ + y′
  +-mono-<-≤ {x′ = x′} {y = y} p q = <-≤-trans (+-mono-< y p) (+-monoˡ-≤ x′ q)

  +-mono-≤-< : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≤ x′ → y < y′ → x + y < x′ + y′
  +-mono-≤-< {x′ = x′} {y = y} p q = ≤-<-trans (+-monoʳ-≤ y p) (+-monoˡ-< x′ q)

  +-mono-<-< : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x < x′ → y < y′ → x + y < x′ + y′
  +-mono-<-< p q = +-mono-<-≤ p (<⇒≤ q)

  neg-< : ∀ {x y : Γ ⇒ Carrier} → x < y → - y < - x
  neg-< {Γ} {x} {y} p = <-resp-≈ eq₁ eq₂ (+-mono-< (- x - y) p)
    where
    open RS Γ
    eq₁ : x + (- x - y) ≈ - y
    eq₁ = solve 2 (λ x y → x :+ (:- x :- y) := :- y) refl x y
    eq₂ : y + (- x - y) ≈ - x
    eq₂ = solve 2 (λ x y → y :+ (:- x :- y) := :- x) refl x y

  neg-<⁻ : ∀ {x y : Γ ⇒ Carrier} → - y < - x → x < y
  neg-<⁻ {Γ} p = <-resp-≈ (HP.-‿involutive Γ _) (HP.-‿involutive Γ _) (neg-< p)

  neg-≤ : ∀ {x y : Γ ⇒ Carrier} → x ≤ y → - y ≤ - x
  neg-≤ {x = x} {y} (mk≤ f) = mk≤ λ g r →
    f g (neg-<⁻ (<-resp-≈ (∘-- x g) (∘-- y g) r))

  neg-≤⁻ : ∀ {x y : Γ ⇒ Carrier} → - y ≤ - x → x ≤ y
  neg-≤⁻ {Γ} p = ≤-resp-≈ (HP.-‿involutive Γ _) (HP.-‿involutive Γ _) (neg-≤ p)

  -- x ≤ y iff 0 ≤ y − x
  ≤⇒0≤- : ∀ {x y : Γ ⇒ Carrier} → x ≤ y → 0# ≤ y - x
  ≤⇒0≤- {Γ} {x} {y} p = ≤-resp-≈ (H.-‿inverseʳ Γ x) refl (+-monoʳ-≤ (- x) p)

  0≤-⇒≤ : ∀ {x y : Γ ⇒ Carrier} → 0# ≤ y - x → x ≤ y
  0≤-⇒≤ {Γ} {x} {y} p = ≤-resp-≈ (H.+-identityˡ Γ x) eq (+-monoʳ-≤ x p)
    where
    eq : (y - x) + x ≈ y
    eq = H.+-assoc Γ y (- x) x ○ H.+-congˡ Γ (H.-‿inverseˡ Γ x) ○ H.+-identityʳ Γ y
