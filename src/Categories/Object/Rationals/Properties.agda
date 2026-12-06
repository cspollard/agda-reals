{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- More on the concrete rationals Q (Categories.Object.Rationals).
--
-- Inverses: invQ is total, so the laws hold where x # 0#. They follow
-- from inv-correct, as inverses are unique (inv-unique).
--
-- Binary maxima: Q has a decidable order (lt?), so max x y is the
-- case split "if x < y then y else x" (maxQ).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Rationals.Properties
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.OrderedField.Lattice regular extensive as Lattice
open import Categories.Object.Boolean regular extensive
  using (𝟚; true; false; if_then_else_; split; true≢false; ∘-if; if-cong; if-true; if-false; ∘-false)
open import Categories.Object.Rationals regular extensive pnno
  using (Q; ℚ; invQ; inv-correct; lt?; <?-correct)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open BinaryCover using (e₁; e₂)
open OrderedField ℚ

private
  variable
    Γ Δ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module HP (Γ : Obj) = RingProperties (CommutativeRingᴬ.ring (homRing Γ))
  module RS (Γ : Obj) = RingSolver (homRing Γ)

------------------------------------------------------------------------
-- Inverses

invQ-cong : ∀ {x y : Γ ⇒ Q} → x ≈ y → invQ ∘ x ≈ invQ ∘ y
invQ-cong p = refl⟩∘⟨ p

-- Inverses are unique.
inv-unique : ∀ {x a b : Γ ⇒ Q} → x · a ≈ 1# → x · b ≈ 1# → a ≈ b
inv-unique p q = OFP.·-cancelˡ-≈ ℚ (invertible⇒# p) (p ○ ⟺ q)

inv-#0 : ∀ {x : Γ ⇒ Q} → x # 0# → invQ ∘ x # 0#
inv-#0 {Γ} {x} p = invertible⇒# (H.*-comm Γ _ x ○ inv-correct p)

inv-neg : ∀ {x : Γ ⇒ Q} → x # 0# → invQ ∘ (- x) ≈ - (invQ ∘ x)
inv-neg {Γ} {x} p = ⟺ (inv-unique eq (inv-correct (invertible⇒# eq)))
  where
  eq : (- x) · (- (invQ ∘ x)) ≈ 1#
  eq = ⟺ (HP.-‿distribˡ-* Γ x _) ○ H.-‿cong Γ (⟺ (HP.-‿distribʳ-* Γ x _))
    ○ HP.-‿involutive Γ _ ○ inv-correct p

inv-· : ∀ {x y : Γ ⇒ Q} → x # 0# → y # 0# → invQ ∘ (x · y) ≈ (invQ ∘ x) · (invQ ∘ y)
inv-· {Γ} {x} {y} p q = ⟺ (inv-unique eq (inv-correct (invertible⇒# eq)))
  where
  open RS Γ
  eq : (x · y) · ((invQ ∘ x) · (invQ ∘ y)) ≈ 1#
  eq = solve 4 (λ x y a b → (x :* y) :* (a :* b) := (x :* a) :* (y :* b)) refl x y (invQ ∘ x) (invQ ∘ y)
    ○ H.*-cong Γ (inv-correct p) (inv-correct q) ○ H.*-identityˡ Γ 1#

inv-inv : ∀ {x : Γ ⇒ Q} → x # 0# → invQ ∘ (invQ ∘ x) ≈ x
inv-inv {Γ} {x} p = inv-unique (inv-correct (inv-#0 p)) (H.*-comm Γ _ x ○ inv-correct p)

------------------------------------------------------------------------
-- Binary maxima, by cases on the order

-- Generically, over an abstract ordered field and test: with the
-- concrete ℚ the unifier unfolds the order and is very slow.
module _ (K : OrderedField) (lt : OrderedField.Carrier K ×ᶜ OrderedField.Carrier K ⇒ 𝟚)
         (lt-correct : ∀ {Γ} {x y : Γ ⇒ OrderedField.Carrier K} →
                       OrderedField._<_ K x y ⇔ lt ∘ ⟨ x , y ⟩ ≈ true) where
  private
    module K = OrderedField K
    C = K.Carrier

  -- if x < y then y else x
  maxᶜ-by : C ×ᶜ C ⇒ C
  maxᶜ-by = if lt then π₂ else π₁

  private
    module _ {x y : Γ ⇒ C} where
      b : Γ ⇒ 𝟚
      b = lt ∘ ⟨ x , y ⟩

      M : Γ ⇒ C
      M = if b then y else x

      at : maxᶜ-by ∘ ⟨ x , y ⟩ ≈ M
      at = ∘-if lt π₂ π₁ ⟨ x , y ⟩ ○ if-cong refl project₂ project₁

      -- Where the test holds, M = y and x < y.
      M-t : ∀ {k : Δ ⇒ Γ} → b ∘ k ≈ true → M ∘ k ≈ y ∘ k
      M-t {k = k} t = ∘-if b y x k ○ if-cong t refl refl ○ if-true _ _

      lt-t : ∀ {k : Δ ⇒ Γ} → b ∘ k ≈ true → x ∘ k K.< y ∘ k
      lt-t t = from lt-correct (⟺ (pullʳ ⟨⟩∘) ○ t)

      -- Where it fails, M = x and y ≤ x.
      M-f : ∀ {k : Δ ⇒ Γ} → b ∘ k ≈ false → M ∘ k ≈ x ∘ k
      M-f {k = k} u = ∘-if b y x k ○ if-cong u refl refl ○ if-false _ _

      le-f : ∀ {k : Δ ⇒ Γ} → b ∘ k ≈ false → y ∘ k K.≤ x ∘ k
      le-f {k = k} u = K.mk≤ λ h l → true≢false
        (⟺ (to lt-correct (K.<-resp-≈ assoc assoc l)) ○ ⟺ (pullʳ ⟨⟩∘) ○ sym-assoc ○ (u ⟩∘⟨refl) ○ ∘-false h)

      max-< : ∀ {z : Γ ⇒ C} → maxᶜ-by ∘ ⟨ x , y ⟩ K.< z ⇔ (x K.< z × y K.< z)
      max-< {z} = mk⇔ fwd bwd
        where
        fwd : maxᶜ-by ∘ ⟨ x , y ⟩ K.< z → x K.< z × y K.< z
        fwd p with split b
        ... | c , t , u = glue⟨⟩ {φ = K.<ₛ} c (K.<-trans (lt-t t) pt) pf
                        , glue⟨⟩ {φ = K.<ₛ} c pt (K.≤-<-trans (le-f u) pf)
          where
          p′ : M K.< z
          p′ = K.<-resp-≈ at refl p
          pt : y ∘ e₁ c K.< z ∘ e₁ c
          pt = K.<-resp-≈ (M-t t) refl (K.<-stable (e₁ c) p′)
          pf : x ∘ e₂ c K.< z ∘ e₂ c
          pf = K.<-resp-≈ (M-f u) refl (K.<-stable (e₂ c) p′)
        bwd : x K.< z × y K.< z → maxᶜ-by ∘ ⟨ x , y ⟩ K.< z
        bwd (p , q) with split b
        ... | c , t , u = K.<-resp-≈ (⟺ at) refl (glue⟨⟩ {φ = K.<ₛ} c
                            (K.<-resp-≈ (⟺ (M-t t)) refl (K.<-stable (e₁ c) q))
                            (K.<-resp-≈ (⟺ (M-f u)) refl (K.<-stable (e₂ c) p)))

  -- An ordered field with a decidable order has binary maxima.
  max-by : Lattice.Max K
  max-by = record { maxᶜ = maxᶜ-by ; isMax = Lattice.mkIsMax K max-< }

maxQ : Lattice.Max ℚ
maxQ = max-by ℚ lt? <?-correct
