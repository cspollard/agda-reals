{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Unit and inverse laws for the sum of cuts (M7), stated about any
-- formulas with the right forcing clauses:
--   Z ⇔ (· < 0)  ⇒  Sumₛ Z L ⇔ L,    Z ⇔ (0 < ·)  ⇒  Sumₛ Z U ⇔ U;
--   N ⇔ −U       ⇒  Sumₛ L N ⇔ (· < 0),
--   M ⇔ −L       ⇒  Sumₛ U M ⇔ (0 < ·).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.SumLaws
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.AbelianGroup as AGP

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Locate regular extensive pnno isRationals using (Gap-elim; locate)
open import Reals.Properties.Sum regular extensive pnno isRationals using (Sumₛ; Sum-intro; Sum-intro′; Sum-elim)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  module QP (Γ : Obj) = AGP (CommutativeRingᴬ.+-abelianGroup (ℚ.homRing Γ))
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  variable
    Γ Δ : Obj

  ----------------------------------------------------------------------
  -- Descent along a cover

  local : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {g : Δ ⇒ Γ} {s : Δ ⇒ Qᶜ} (c : Cover Δ) →
          ⟨ g ∘ cover c , s ∘ cover c ⟩ ⊩ φ → ⟨ g , s ⟩ ⊩ φ
  local {φ = φ} {g} {s} c m = ⊩-local {a = ⟨ g , s ⟩} {φ = φ} c (⊩-resp-≈ {φ = φ} (⟺ ⟨⟩∘) m)

  at : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {g : Δ ⇒ Γ} {t : Δ ⇒ Qᶜ} → ⟨ g , t ⟩ ⊩ φ →
       ∀ {E} (h : E ⇒ Δ) → ⟨ g ∘ h , t ∘ h ⟩ ⊩ φ
  at {φ = φ} m h = ⊩-resp-≈ {φ = φ} ⟨⟩∘ (⊩-stable {φ = φ} h m)

  <-local : ∀ {a b : Δ ⇒ Qᶜ} (c : Cover Δ) → a ∘ cover c ℚo.< b ∘ cover c → a ℚo.< b
  <-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = ℚo.<ₛ} c (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ ⟨⟩∘) p)

  ----------------------------------------------------------------------
  -- Ring and order facts

  inv : ∀ {D} (q : D ⇒ Qᶜ) → ℚ.- (ℚ.- q) ≈ q
  inv {D} q = QP.⁻¹-involutive D q

  shift : ∀ {D} (a b : D ⇒ Qᶜ) → a ℚ.+ (b ℚ.- a) ≈ b
  shift {D} a b = QH.+-congˡ D (QH.+-comm D b (ℚ.- a)) ○ QH.sym D (QH.+-assoc D a (ℚ.- a) b)
                ○ QH.+-congʳ D (QH.-‿inverseʳ D a) ○ QH.+-identityˡ D b

  diff : ∀ {D} {r s q : D ⇒ Qᶜ} → r ℚ.+ s ≈ q → q ℚ.- r ≈ s
  diff {D} {r} {s} {q} eq =
      QH.+-congʳ D (QH.sym D eq ○ QH.+-comm D r s) ○ QH.+-assoc D s r (ℚ.- r)
    ○ QH.+-congˡ D (QH.-‿inverseʳ D r) ○ QH.+-identityʳ D s

  cancelʳ : ∀ {D} (y x : D ⇒ Qᶜ) → (y ℚ.- x) ℚ.+ x ≈ y
  cancelʳ {D} y x = QH.+-assoc D y (ℚ.- x) x ○ QH.+-congˡ D (QH.-‿inverseˡ D x) ○ QH.+-identityʳ D y

  ∘-− : ∀ {D E} (x y : D ⇒ Qᶜ) (h : E ⇒ D) → (x ℚ.- y) ∘ h ≈ x ∘ h ℚ.- y ∘ h
  ∘-− {E = E} x y h = ℚ.∘-+ x (ℚ.- y) h ○ QH.+-congˡ E (ℚ.∘-- y h)

  -- (r − a) + (S − r) ≈ S − a
  telescope : ∀ {D} (r a S : D ⇒ Qᶜ) → (r ℚ.- a) ℚ.+ (S ℚ.- r) ≈ S ℚ.- a
  telescope {D} r a S = QH.+-comm D (r ℚ.- a) (S ℚ.- r) ○ QH.+-assoc D S (ℚ.- r) (r ℚ.- a)
    ○ QH.+-congˡ D (QH.sym D (QH.+-assoc D (ℚ.- r) r (ℚ.- a)) ○ QH.+-congʳ D (QH.-‿inverseˡ D r)
                   ○ QH.+-identityˡ D (ℚ.- a))

  -- (A + b) + (T − b) ≈ A + T
  regroup : ∀ {D} (A b T : D ⇒ Qᶜ) → (A ℚ.+ b) ℚ.+ (T ℚ.- b) ≈ A ℚ.+ T
  regroup {D} A b T = QH.+-assoc D A b (T ℚ.- b) ○ QH.+-congˡ D (shift b T)

  -- −(a − b) ≈ b − a
  negdiff : ∀ {D} (a b : D ⇒ Qᶜ) → ℚ.- (a ℚ.- b) ≈ b ℚ.- a
  negdiff {D} a b = QH.sym D (QP.⁻¹-∙-comm D a (ℚ.- b)) ○ QH.+-congˡ D (inv b) ○ QH.+-comm D (ℚ.- a) b

  neg-anti : ∀ {D} {x y : D ⇒ Qᶜ} → x ℚo.< y → ℚ.- y ℚo.< ℚ.- x
  neg-anti {D} {x} {y} p = OFP.0<-⇒< Qf (ℚo.<-resp-≈ refl eq (OFP.<⇒0<- Qf p))
    where
    eq : y ℚ.- x ≈ ℚ.- x ℚ.- ℚ.- y
    eq = QH.+-comm D y (ℚ.- x) ○ QH.+-congˡ D (QH.sym D (inv y))

  lt-neg : ∀ {D} {r : D ⇒ Qᶜ} (x : D ⇒ Qᶜ) → r ℚo.< ℚ.0# → x ℚo.< x ℚ.- r
  lt-neg {D} {r} x p = ℚo.<-resp-≈ (shift r x) (QH.+-identityˡ D (x ℚ.- r)) (ℚo.+-mono-< (x ℚ.- r) p)

  lt-pos : ∀ {D} {r : D ⇒ Qᶜ} (x : D ⇒ Qᶜ) → ℚ.0# ℚo.< r → x ℚ.- r ℚo.< x
  lt-pos {D} {r} x p = ℚo.<-resp-≈ (QH.+-identityˡ D (x ℚ.- r)) (shift r x) (ℚo.+-mono-< (x ℚ.- r) p)

  sub-neg : ∀ {D} {s r : D ⇒ Qᶜ} → s ℚo.< r → s ℚ.- r ℚo.< ℚ.0#
  sub-neg {D} {s} {r} p = ℚo.<-resp-≈ refl (QH.-‿inverseʳ D r) (ℚo.+-mono-< (ℚ.- r) p)

  -- r < r − x ⇒ x < 0
  self-neg : ∀ {D} {r x : D ⇒ Qᶜ} → r ℚo.< r ℚ.- x → x ℚo.< ℚ.0#
  self-neg {D} {r} {x} p =
    ℚo.<-resp-≈ (inv x) (QP.ε⁻¹≈ε D)
      (neg-anti (ℚo.<-resp-≈ refl (diff {r = r} {s = ℚ.- x} (QH.refl D)) (OFP.<⇒0<- Qf p)))

  -- r − x < r ⇒ 0 < x
  self-pos : ∀ {D} {r x : D ⇒ Qᶜ} → r ℚ.- x ℚo.< r → ℚ.0# ℚo.< x
  self-pos {D} {r} {x} p = ℚo.<-resp-≈ refl (diff {r = r ℚ.- x} {s = x} (cancelʳ r x)) (OFP.<⇒0<- Qf p)

  0<-neg : ∀ {D} {s : D ⇒ Qᶜ} → s ℚo.< ℚ.0# → ℚ.0# ℚo.< ℚ.- s
  0<-neg {D} p = ℚo.<-resp-≈ (QP.ε⁻¹≈ε D) refl (neg-anti p)


------------------------------------------------------------------------
-- Unit laws

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) {Z : Sub (Γ ×ᶜ Qᶜ)} where

  Sum-zeroˡ-L : (∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Z ⇔ r ℚo.< ℚ.0#) →
                ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ Z L ⇔ ⟨ g , s ⟩ ⊩ L
  Sum-zeroˡ-L z {Δ} g s = mk⇔ (λ m → fwd (Sum-elim Z L g s m)) (λ m → bwd (to (roundedL ic g s) m))
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ Z × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ L) → ⟨ g , s ⟩ ⊩ L
    fwd (c , r , zr , l) =
      local {φ = L} c (Cuts.L-down ic (g ∘ cover c) l (lt-neg (s ∘ cover c) (to (z (g ∘ cover c) r) zr)))
    bwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (s ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ L) →
          ⟨ g , s ⟩ ⊩ Sumₛ Z L
    bwd (c , r , p , l) = local {φ = Sumₛ Z L} c
      (Sum-intro′ Z L (g ∘ cover c) (from (z (g ∘ cover c) (s ∘ cover c ℚ.- r)) (sub-neg p)) l
        (cancelʳ (s ∘ cover c) r))

  Sum-zeroˡ-U : (∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Z ⇔ ℚ.0# ℚo.< r) →
                ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ Z U ⇔ ⟨ g , s ⟩ ⊩ U
  Sum-zeroˡ-U z {Δ} g s = mk⇔ (λ m → fwd (Sum-elim Z U g s m)) (λ m → bwd (to (roundedU ic g s) m))
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ Z × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ U) → ⟨ g , s ⟩ ⊩ U
    fwd (c , r , zr , u) =
      local {φ = U} c (Cuts.U-up ic (g ∘ cover c) u (lt-pos (s ∘ cover c) (to (z (g ∘ cover c) r) zr)))
    bwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< s ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U) →
          ⟨ g , s ⟩ ⊩ Sumₛ Z U
    bwd (c , r , p , u) = local {φ = Sumₛ Z U} c
      (Sum-intro′ Z U (g ∘ cover c) (from (z (g ∘ cover c) (s ∘ cover c ℚ.- r)) (OFP.<⇒0<- Qf p)) u
        (cancelʳ (s ∘ cover c) r))

------------------------------------------------------------------------
-- Inverse laws

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where

  Sum-invL : ∀ {N : Sub (Γ ×ᶜ Qᶜ)} →
             (∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ N ⇔ ⟨ g , ℚ.- t ⟩ ⊩ U) →
             ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ L N ⇔ s ℚo.< ℚ.0#
  Sum-invL {N} n {Δ} g s = mk⇔ (λ m → fwd (Sum-elim L N g s m)) bwd
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ L × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ N) → s ℚo.< ℚ.0#
    fwd (c , r , l , m) = <-local c (ℚo.<-resp-≈ refl (QH.sym _ (ℚ.∘-0 (cover c))) (self-neg
      (ℚo.<-resp-≈ refl (negdiff (s ∘ cover c) r)
        (Cuts.L<U ic (g ∘ cover c) l (to (n (g ∘ cover c) (s ∘ cover c ℚ.- r)) m)))))
    bwd : s ℚo.< ℚ.0# → ⟨ g , s ⟩ ⊩ Sumₛ L N
    bwd p = go (Gap-elim L U g (ℚ.- s) (locate ic g (0<-neg p)))
      where
      go : Σ[ c ∈ Cover Δ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ g ∘ cover c , a ⟩ ⊩ L × ⟨ g ∘ cover c , a ℚ.+ (ℚ.- s) ∘ cover c ⟩ ⊩ U) →
           ⟨ g , s ⟩ ⊩ Sumₛ L N
      go (c , a , l , u) = local {φ = Sumₛ L N} c (Sum-intro L N (g ∘ cover c) (s ∘ cover c) a l
        (from (n (g ∘ cover c) (s ∘ cover c ℚ.- a))
          (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ refl
            (QH.+-congˡ _ (ℚ.∘-- s (cover c)) ○ QH.sym _ (negdiff (s ∘ cover c) a))) u)))

  Sum-invU : ∀ {M : Sub (Γ ×ᶜ Qᶜ)} →
             (∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ M ⇔ ⟨ g , ℚ.- t ⟩ ⊩ L) →
             ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ U M ⇔ ℚ.0# ℚo.< s
  Sum-invU {M} n {Δ} g s = mk⇔ (λ m → fwd (Sum-elim U M g s m)) bwd
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ U × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ M) → ℚ.0# ℚo.< s
    fwd (c , r , u , m) = <-local c (ℚo.<-resp-≈ (QH.sym _ (ℚ.∘-0 (cover c))) refl (self-pos
      (ℚo.<-resp-≈ (negdiff (s ∘ cover c) r) refl
        (Cuts.L<U ic (g ∘ cover c) (to (n (g ∘ cover c) (s ∘ cover c ℚ.- r)) m) u))))
    bwd : ℚ.0# ℚo.< s → ⟨ g , s ⟩ ⊩ Sumₛ U M
    bwd p = go (Gap-elim L U g s (locate ic g p))
      where
      go : Σ[ c ∈ Cover Δ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
             (⟨ g ∘ cover c , a ⟩ ⊩ L × ⟨ g ∘ cover c , a ℚ.+ s ∘ cover c ⟩ ⊩ U) →
           ⟨ g , s ⟩ ⊩ Sumₛ U M
      go (c , a , l , u) = local {φ = Sumₛ U M} c (Sum-intro U M (g ∘ cover c) (s ∘ cover c) (a ℚ.+ s ∘ cover c) u
        (from (n (g ∘ cover c) (s ∘ cover c ℚ.- (a ℚ.+ s ∘ cover c)))
          (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ refl
            (QH.sym _ (negdiff (s ∘ cover c) (a ℚ.+ s ∘ cover c) ○ diff (QH.+-comm _ (s ∘ cover c) a)))) l)))

------------------------------------------------------------------------
-- Associativity, for formulas φ₁₂, φ₂₃ forced exactly where the sums are.

module _ {Γ} {φ₁ φ₂ φ₃ φ₁₂ φ₂₃ : Sub (Γ ×ᶜ Qᶜ)}
  (e₁₂ : ∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ φ₁₂ ⇔ ⟨ g , t ⟩ ⊩ Sumₛ φ₁ φ₂)
  (e₂₃ : ∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ φ₂₃ ⇔ ⟨ g , t ⟩ ⊩ Sumₛ φ₂ φ₃) where

  Sum-assoc : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ₁₂ φ₃ ⇔ ⟨ g , s ⟩ ⊩ Sumₛ φ₁ φ₂₃
  Sum-assoc {Δ} g s = mk⇔ (λ m → fwd (Sum-elim φ₁₂ φ₃ g s m)) (λ m → bwd (Sum-elim φ₁ φ₂₃ g s m))
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , r ⟩ ⊩ φ₁₂ × ⟨ g ∘ cover c , s ∘ cover c ℚ.- r ⟩ ⊩ φ₃) →
          ⟨ g , s ⟩ ⊩ Sumₛ φ₁ φ₂₃
    fwd (c , r , m₁₂ , m₃) = local {φ = Sumₛ φ₁ φ₂₃} c
      (go (Sum-elim φ₁ φ₂ (g ∘ cover c) r (to (e₁₂ (g ∘ cover c) r) m₁₂)))
      where
      go : Σ[ d ∈ Cover (Γ′ c) ] Σ[ a ∈ Γ′ d ⇒ Qᶜ ]
             (⟨ (g ∘ cover c) ∘ cover d , a ⟩ ⊩ φ₁ × ⟨ (g ∘ cover c) ∘ cover d , r ∘ cover d ℚ.- a ⟩ ⊩ φ₂) →
           ⟨ g ∘ cover c , s ∘ cover c ⟩ ⊩ Sumₛ φ₁ φ₂₃
      go (d , a , m₁ , m₂) = local {φ = Sumₛ φ₁ φ₂₃} d
        (Sum-intro φ₁ φ₂₃ ((g ∘ cover c) ∘ cover d) ((s ∘ cover c) ∘ cover d) a m₁
          (from (e₂₃ ((g ∘ cover c) ∘ cover d) ((s ∘ cover c) ∘ cover d ℚ.- a))
            (Sum-intro′ φ₂ φ₃ ((g ∘ cover c) ∘ cover d) m₂ (at {φ = φ₃} m₃ (cover d))
              (QH.+-congˡ _ (∘-− (s ∘ cover c) r (cover d)) ○ telescope (r ∘ cover d) a ((s ∘ cover c) ∘ cover d)))))
    bwd : Σ[ c ∈ Cover Δ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ g ∘ cover c , a ⟩ ⊩ φ₁ × ⟨ g ∘ cover c , s ∘ cover c ℚ.- a ⟩ ⊩ φ₂₃) →
          ⟨ g , s ⟩ ⊩ Sumₛ φ₁₂ φ₃
    bwd (c , a , m₁ , m₂₃) = local {φ = Sumₛ φ₁₂ φ₃} c
      (go (Sum-elim φ₂ φ₃ (g ∘ cover c) (s ∘ cover c ℚ.- a) (to (e₂₃ (g ∘ cover c) (s ∘ cover c ℚ.- a)) m₂₃)))
      where
      go : Σ[ d ∈ Cover (Γ′ c) ] Σ[ b ∈ Γ′ d ⇒ Qᶜ ]
             (⟨ (g ∘ cover c) ∘ cover d , b ⟩ ⊩ φ₂ ×
              ⟨ (g ∘ cover c) ∘ cover d , (s ∘ cover c ℚ.- a) ∘ cover d ℚ.- b ⟩ ⊩ φ₃) →
           ⟨ g ∘ cover c , s ∘ cover c ⟩ ⊩ Sumₛ φ₁₂ φ₃
      go (d , b , m₂ , m₃) = local {φ = Sumₛ φ₁₂ φ₃} d
        (Sum-intro′ φ₁₂ φ₃ ((g ∘ cover c) ∘ cover d)
          (from (e₁₂ ((g ∘ cover c) ∘ cover d) (a ∘ cover d ℚ.+ b))
            (Sum-intro′ φ₁ φ₂ ((g ∘ cover c) ∘ cover d) (at {φ = φ₁} m₁ (cover d)) m₂ (QH.refl _)))
          m₃
          (regroup (a ∘ cover d) b ((s ∘ cover c ℚ.- a) ∘ cover d)
            ○ QH.+-congˡ _ (∘-− (s ∘ cover c) a (cover d)) ○ shift (a ∘ cover d) ((s ∘ cover c) ∘ cover d)))

------------------------------------------------------------------------
-- Translation: a rational in U₁ ∩ φ₂ gives, locally, one in
-- Sumₛ U₁ U₃ ∩ Sumₛ φ₂ L₃ (used for x < y ⇒ x + z < y + z).

module _ {Γ} {L₁ U₁ L₃ U₃ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₃ : S.IsCut isRationals L₃ U₃) {φ₂ : Sub (Γ ×ᶜ Qᶜ)} where

  Sum-between : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U₁ → ⟨ g , q ⟩ ⊩ φ₂ →
                Σ[ c ∈ Cover Δ ] Σ[ d ∈ Cover (Γ′ c) ] Σ[ p ∈ Γ′ d ⇒ Qᶜ ]
                  (⟨ (g ∘ cover c) ∘ cover d , p ⟩ ⊩ Sumₛ U₁ U₃ × ⟨ (g ∘ cover c) ∘ cover d , p ⟩ ⊩ Sumₛ φ₂ L₃)
  Sum-between {Δ} g q u m = go (to (roundedU ic₁ g q) u)
    where
    go : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U₁) →
         Σ[ c ∈ Cover Δ ] Σ[ d ∈ Cover (Γ′ c) ] Σ[ p ∈ Γ′ d ⇒ Qᶜ ]
           (⟨ (g ∘ cover c) ∘ cover d , p ⟩ ⊩ Sumₛ U₁ U₃ × ⟨ (g ∘ cover c) ∘ cover d , p ⟩ ⊩ Sumₛ φ₂ L₃)
    go (c , r , r<q , u′) =
      go₂ (Gap-elim L₃ U₃ (g ∘ cover c) (q ∘ cover c ℚ.- r) (locate ic₃ (g ∘ cover c) (OFP.<⇒0<- Qf r<q)))
      where
      go₂ : Σ[ d ∈ Cover (Γ′ c) ] Σ[ a ∈ Γ′ d ⇒ Qᶜ ]
              (⟨ (g ∘ cover c) ∘ cover d , a ⟩ ⊩ L₃ ×
               ⟨ (g ∘ cover c) ∘ cover d , a ℚ.+ (q ∘ cover c ℚ.- r) ∘ cover d ⟩ ⊩ U₃) →
            Σ[ c ∈ Cover Δ ] Σ[ d ∈ Cover (Γ′ c) ] Σ[ p ∈ Γ′ d ⇒ Qᶜ ]
              (⟨ (g ∘ cover c) ∘ cover d , p ⟩ ⊩ Sumₛ U₁ U₃ × ⟨ (g ∘ cover c) ∘ cover d , p ⟩ ⊩ Sumₛ φ₂ L₃)
      go₂ (d , a , l₃ , u₃) = c , d , (q ∘ cover c) ∘ cover d ℚ.+ a
        , Sum-intro′ U₁ U₃ ((g ∘ cover c) ∘ cover d) (at {φ = U₁} u′ (cover d)) u₃
            (QH.+-congˡ _ (QH.+-congˡ _ (∘-− (q ∘ cover c) r (cover d))
              ○ QH.+-comm _ a ((q ∘ cover c) ∘ cover d ℚ.- r ∘ cover d))
            ○ QH.sym _ (QH.+-assoc _ (r ∘ cover d) ((q ∘ cover c) ∘ cover d ℚ.- r ∘ cover d) a)
            ○ QH.+-congʳ _ (shift (r ∘ cover d) ((q ∘ cover c) ∘ cover d)))
        , Sum-intro′ φ₂ L₃ ((g ∘ cover c) ∘ cover d) (at {φ = φ₂} (at {φ = φ₂} m (cover c)) (cover d)) l₃
            (QH.refl _)
