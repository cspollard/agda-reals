{-# OPTIONS --without-K --allow-unsolved-metas #-}

------------------------------------------------------------------------
-- Algebra of power series (M10): sums, scalar multiples and the Cauchy
-- product, generalising Binomial/ExpAdd.
--
-- Sums and multiples are coefficientwise, on a common radius.
--
-- The Cauchy product (a ⋆ b)ₙ = Σ_{i≤n} aᵢ b_{n−i} has every radius
-- s < r of a and b: |(a ⋆ b)ₙ| sⁿ ≤ K_a K_b (n + 1) qⁿ ≤ K_a K_b ρ, with
-- q r = s, (1 − q) ρ = 1, since (n + 1) qⁿ ≤ Σ_{i≤n} qⁱ (radius-⋆).
-- Its partial sums at x differ from the product of the partial sums by
-- a triangle of terms with i + j ≥ n (Binomial.Conv.gap in general
-- form), dominated by the same triangle for |a|, |b| at s, which tends
-- to 0 (cauchy-product).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.OrderedField.Lattice as Lattice

module Reals.Analysis.PowerSeriesAlgebra
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  (M : Lattice.Max regular extensive F)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open OF regular extensive using (cartesian)
import Reals.Specification regular extensive pnno as Spec
open Spec using (Within; IsArchimedean; IsCauchyComplete)
open import Reals.Analysis.Within regular extensive pnno F using (within-resp; within-+; within-neg)
open import Reals.Analysis.Estimates regular extensive F using (bound-·; sq-bound)
open import Reals.Analysis.Limits regular extensive pnno F using (Converges; limit-resp; limit-+; limit-const)
open import Reals.Analysis.Products regular extensive pnno F using (limit-·)
open import Reals.Analysis.Series regular extensive pnno F M using (psum; pow)
open import Reals.Analysis.Sums regular extensive pnno F M using (psum-cong; psum-+; psum-scale)
open import Reals.Analysis.PowerSeries regular extensive pnno F M
import Categories.Object.NaturalNumbers.Order regular extensive pnno as ℕ
open ℕ using (N)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; η) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  C = Carrier

  W : ∀ {Γ} (ε a b : Γ ⇒ C) → Set _
  W = Within F

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  -- a morphism out of A × N is determined by its values at generalised elements
  at-η : ∀ {A X} (f : A ×ᶜ N ⇒ X) → f ∘ ⟨ π₁ , π₂ ⟩ ≈ f
  at-η f = (refl⟩∘⟨ η) ○ identityʳ

  ext : ∀ {A} {u v : A ×ᶜ N ⇒ C} →
        (∀ {E} (b : E ⇒ A) (n : E ⇒ N) → u ∘ ⟨ b , n ⟩ ≈ v ∘ ⟨ b , n ⟩) → u ≈ v
  ext {u = u} {v} f = ⟺ (at-η u) ○ f π₁ π₂ ○ at-η v

  psum-resp : ∀ {A} {u v : A ×ᶜ N ⇒ C} → u ≈ v → psum u ≈ psum v
  psum-resp {u = u} {v} e = ext λ b n → psum-cong u v b b (λ h i → e ⟩∘⟨refl) n

  -- pterm at a generalised element
  pt-pt : ∀ (c : Γ ×ᶜ N ⇒ C) {E} (b : E ⇒ Γ ×ᶜ C) (n : E ⇒ N) →
          pterm c ∘ ⟨ b , n ⟩ ≈ c ∘ ⟨ π₁ ∘ b , n ⟩ · pow π₂ ∘ ⟨ b , n ⟩
  pt-pt {Γ} c {E} b n = ∘-· _ _ _ ○ H.*-congʳ E (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))

------------------------------------------------------------------------
-- Sums and scalar multiples

radius-+ : ∀ {a b : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius b r → IsRadius (a + b) r
radius-+ {a = a} {b} Ra Rb = mkRadius (radius-pos Ra) (bound Ra + bound Rb) bd
  where
  bd : ∀ {Δ} (g : Δ ⇒ _) (n : Δ ⇒ N) → W ((bound Ra + bound Rb) ∘ g) ((a + b) ∘ ⟨ g , n ⟩ · (_ ∘ g) ^ n) 0#
  bd {Δ} g n = within-resp (⟺ (∘-+ _ _ _)) (⟺ (H.*-congʳ Δ (∘-+ _ _ _) ○ H.distribʳ Δ _ _ _)) (H.+-identityʳ Δ 0#)
    (within-+ (bounded Ra g n) (bounded Rb g n))

radius-scale : ∀ (k : Γ ⇒ C) {a : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius (k ∘ π₁ · a) r
radius-scale {Γ} k {a} {r} Ra = mkRadius (radius-pos Ra) ((1# + k · k) · bound Ra) bd
  where
  bd : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
       W (((1# + k · k) · bound Ra) ∘ g) ((k ∘ π₁ · a) ∘ ⟨ g , n ⟩ · (r ∘ g) ^ n) 0#
  bd {Δ} g n = within-resp
    (⟺ (∘-· _ _ _ ○ H.*-congʳ Δ (∘-+ _ _ _ ○ H.+-cong Δ (∘-1 g) (∘-· _ _ _))))
    (⟺ (H.*-congʳ Δ (∘-· _ _ _ ○ H.*-congʳ Δ (pullʳ project₁)) ○ H.*-assoc Δ _ _ _)) refl
    (bound-· (bounded Ra g n) (sq-bound (k ∘ g)))

radius-neg : ∀ {a : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius (- a) r
radius-neg {Γ} {a} {r} Ra = mkRadius (radius-pos Ra) (bound Ra) bd
  where
  bd : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → W (bound Ra ∘ g) ((- a) ∘ ⟨ g , n ⟩ · (r ∘ g) ^ n) 0#
  bd {Δ} g n = within-resp refl
    (solve 2 (λ x y → :- (x :* y) := (:- x) :* y) refl _ _ ○ H.*-congʳ Δ (⟺ (∘-- _ _)))
    (solve 0 (:- con (+ 0) := con (+ 0)) refl)
    (within-neg (bounded Ra g n))
    where open RS Δ

psumP-+ : ∀ (a b : Γ ×ᶜ N ⇒ C) → psumP (a + b) ≈ psumP a + psumP b
psumP-+ {Γ} a b = psum-resp (ext λ {E} p n → pt-pt (a + b) p n
    ○ H.*-congʳ E (∘-+ _ _ _) ○ H.distribʳ E _ _ _
    ○ ⟺ (∘-+ _ _ _ ○ H.+-cong E (pt-pt a p n) (pt-pt b p n)))
  ○ ext (λ p n → psum-+ (pterm a) (pterm b) p n ○ ⟺ (∘-+ _ _ _))

psumP-scale : ∀ (k : Γ ⇒ C) (a : Γ ×ᶜ N ⇒ C) → psumP (k ∘ π₁ · a) ≈ k ∘ π₁ ∘ π₁ · psumP a
psumP-scale {Γ} k a = psum-resp {v = (k ∘ π₁) ∘ π₁ · pterm a} (ext λ {E} p n → pt-pt (k ∘ π₁ · a) p n
    ○ H.*-congʳ E (∘-· _ _ _ ○ H.*-congʳ E (pullʳ project₁)) ○ H.*-assoc E _ _ _
    ○ ⟺ (∘-· _ _ _ ○ H.*-cong E (pullʳ project₁ ○ assoc) (pt-pt a p n)))
  ○ ext (λ {E} p n → psum-scale (k ∘ π₁) (pterm a) p n
    ○ ⟺ (∘-· _ _ _ ○ H.*-congʳ E (pullʳ (pullʳ project₁) ○ sym-assoc)))

series-+ : ∀ {a b : Γ ×ᶜ N ⇒ C} (g : Δ ⇒ Γ) {x l m : Δ ⇒ C} →
           Converges (At a g x) l → Converges (At b g x) m → Converges (At (a + b) g x) (l + m)
series-+ {a = a} {b} g ca cb = limit-resp (⟺ ((psumP-+ a b ⟩∘⟨refl) ○ ∘-+ _ _ _)) refl (limit-+ ca cb)

series-scale : ∀ (k : Γ ⇒ C) {a : Γ ×ᶜ N ⇒ C} (g : Δ ⇒ Γ) {x l : Δ ⇒ C} →
               Converges (At a g x) l → Converges (At (k ∘ π₁ · a) g x) (k ∘ g · l)
series-scale {Δ = Δ} k {a} g {x} ca = limit-resp eq refl (limit-· (limit-const (k ∘ g)) ca)
  where
  eq : (k ∘ g) ∘ π₁ · At a g x ≈ At (k ∘ π₁ · a) g x
  eq = ⟺ ((psumP-scale k a ⟩∘⟨refl) ○ ∘-· _ _ _
         ○ H.*-congʳ (Δ ×ᶜ N) (pullʳ (pullʳ project₁ ○ pullˡ project₁) ○ sym-assoc))

------------------------------------------------------------------------
-- The Cauchy product

-- conv-term a b ((γ, n), i) = aᵢ b_{n−i}
conv-term : (a b : Γ ×ᶜ N ⇒ C) → (Γ ×ᶜ N) ×ᶜ N ⇒ C
conv-term a b = a ∘ (π₁ ⁂ id) · b ∘ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ℕ.∸ π₂ ⟩

-- (a ⋆ b)ₙ = Σ_{i<n+1} aᵢ b_{n−i}
_⋆_ : (a b : Γ ×ᶜ N ⇒ C) → Γ ×ᶜ N ⇒ C
a ⋆ b = psum (conv-term a b) ∘ ⟨ id , ℕ.suc π₂ ⟩

⋆-comm : ∀ (a b : Γ ×ᶜ N ⇒ C) → a ⋆ b ≈ b ⋆ a
⋆-comm = {!!}

radius-⋆ : ∀ {a b : Γ ×ᶜ N ⇒ C} {r s : Γ ⇒ C} → IsRadius a r → IsRadius b r →
           0# < s → s < r → IsRadius (a ⋆ b) s
radius-⋆ = {!!}

cauchy-product : IsArchimedean F → ∀ {a b : Γ ×ᶜ N ⇒ C} {r : Γ ⇒ C} → IsRadius a r → IsRadius b r →
                 ∀ (g : Δ ⇒ Γ) {s x l m : Δ ⇒ C} → W s x 0# → s < r ∘ g →
                 Converges (At a g x) l → Converges (At b g x) m → Converges (At (a ⋆ b) g x) (l · m)
cauchy-product = {!!}
