{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Unit and inverse laws for the sum of cuts, stated about any
-- formulas with the right forcing clauses:
--   Z ⇔ (· < 0)  ⇒  Sumₛ Z L ⇔ L,    Z ⇔ (0 < ·)  ⇒  Sumₛ Z U ⇔ U;
--   N ⇔ −U       ⇒  Sumₛ L N ⇔ (· < 0),
--   M ⇔ −L       ⇒  Sumₛ U M ⇔ (0 < ·);
-- and their mirror images (Sum-zeroʳ-L/U, Sum-invL′/U′) by Sum-swap;
-- Sum-neg: if φ′ ⇔ φ(−·) and ψ′ ⇔ ψ(−·) then Sumₛ φ′ ψ′ ⇔ Sumₛ φ ψ (−·).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.SumLaws
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)
import Algebra.Properties.AbelianGroup as AGP

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive using (∙; _▹_)
open import Categories.Internal.Proof.Named regular extensive
  using ( Lemma; fact; prove; qed; at-elements; get
        ; _>>=_; done; reflᵖ
        ; _⟹_; _&_; _∧ⱽ_; ∃ⱽ)
  renaming (eq to equation)
open import Categories.Object.OrderedField.Ring regular extensive ℚ
  using (ring; solved; _:+_; _:-_; _:=_)
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
import Categories.Object.Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Categories.Object.Reals.Properties.Locate regular extensive pnno isRationals using (Gap-elim; locate)
open import Categories.Object.Reals.Properties.Sum regular extensive pnno isRationals using (Sumₛ; Sum-intro; Sum-intro′; Sum-elim; Sum-comm; split; join)
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  module QP (Γ : Obj) = AGP (CommutativeRingᴬ.+-abelianGroup (ℚ.homRing Γ))
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  open import Categories.Object.OrderedField.Named regular extensive Qf
    using (<⇒0<-; add-diff)

  variable
    Γ Δ : Obj

  ----------------------------------------------------------------------
  -- Descent along a cover

  local : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {g : Δ ⇒ Γ} {s : Δ ⇒ Qᶜ} (c : Cover Δ) →
          ⟨ g ∘ cover c , s ∘ cover c ⟩ ⊩ φ → ⟨ g , s ⟩ ⊩ φ
  local {φ = φ} {g} {s} c m = ⊩-local {a = ⟨ g , s ⟩} {φ = φ} c (⊩-resp-≈ {φ = φ} (⟺ ⟨⟩∘) m)

  <-local : ∀ {a b : Δ ⇒ Qᶜ} (c : Cover Δ) → a ∘ cover c ℚo.< b ∘ cover c → a ℚo.< b
  <-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = ℚo.<ₛ} c (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ ⟨⟩∘) p)

  ----------------------------------------------------------------------
  -- Ring and order facts

  inv : ∀ {D} (q : D ⇒ Qᶜ) → ℚ.- (ℚ.- q) ≈ q
  inv {D} q = QP.⁻¹-involutive D q

  shift : ∀ {D} (a b : D ⇒ Qᶜ) → a ℚ.+ (b ℚ.- a) ≈ b
  shift = OFP.add-diff Qf

  diff : ∀ {D} {r s q : D ⇒ Qᶜ} → r ℚ.+ s ≈ q → q ℚ.- r ≈ s
  diff = OFP.diff-eq Qf

  cancelʳ : ∀ {D} (y x : D ⇒ Qᶜ) → (y ℚ.- x) ℚ.+ x ≈ y
  cancelʳ = OFP.sub-add Qf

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
-- Commutativity as an equivalence

Sum-swap : ∀ {Γ} (φ ψ : Sub (Γ ×ᶜ Qᶜ)) {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) →
           ⟨ g , s ⟩ ⊩ Sumₛ φ ψ ⇔ ⟨ g , s ⟩ ⊩ Sumₛ ψ φ
Sum-swap φ ψ g s = mk⇔ (Sum-comm φ ψ g s) (Sum-comm ψ φ g s)

------------------------------------------------------------------------
-- Unit laws

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) {Z : Sub (Γ ×ᶜ Qᶜ)} where

  Sum-zeroˡ-L : (∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Z ⇔ r ℚo.< ℚ.0#) →
                ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ Z L ⇔ ⟨ g , s ⟩ ⊩ L
  Sum-zeroˡ-L z {Δ} g s = mk⇔ (λ m → fwd (Sum-elim Z L g s m)) (λ m → bwd (to (roundedL ic g s) m))
    where
    fwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ Z × ⟨ g ∘ k , s ∘ k ℚ.- r ⟩ ⊩ L)) → ⟨ g , s ⟩ ⊩ L
    fwd (c ▸ (r , zr , l)) =
      local {φ = L} c (Cuts.L-down ic (g ∘ cover c) l (lt-neg (s ∘ cover c) (to (z (g ∘ cover c) r) zr)))
    bwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (s ∘ k ℚo.< r × ⟨ g ∘ k , r ⟩ ⊩ L)) →
          ⟨ g , s ⟩ ⊩ Sumₛ Z L
    bwd (c ▸ (r , p , l)) = local {φ = Sumₛ Z L} c
      (Sum-intro′ Z L (g ∘ cover c) (from (z (g ∘ cover c) (s ∘ cover c ℚ.- r)) (sub-neg p)) l
        (cancelʳ (s ∘ cover c) r))

  Sum-zeroˡ-U : (∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Z ⇔ ℚ.0# ℚo.< r) →
                ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ Z U ⇔ ⟨ g , s ⟩ ⊩ U
  Sum-zeroˡ-U z {Δ} g s = mk⇔ (λ m → fwd (Sum-elim Z U g s m)) (λ m → bwd (to (roundedU ic g s) m))
    where
    fwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ Z × ⟨ g ∘ k , s ∘ k ℚ.- r ⟩ ⊩ U)) → ⟨ g , s ⟩ ⊩ U
    fwd (c ▸ (r , zr , u)) =
      local {φ = U} c (Cuts.U-up ic (g ∘ cover c) u (lt-pos (s ∘ cover c) (to (z (g ∘ cover c) r) zr)))
    bwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r ℚo.< s ∘ k × ⟨ g ∘ k , r ⟩ ⊩ U)) →
          ⟨ g , s ⟩ ⊩ Sumₛ Z U
    bwd (c ▸ (r , p , u)) = local {φ = Sumₛ Z U} c
      (Sum-intro′ Z U (g ∘ cover c) (from (z (g ∘ cover c) (s ∘ cover c ℚ.- r)) (OFP.<⇒0<- Qf p)) u
        (cancelʳ (s ∘ cover c) r))

  Sum-zeroʳ-L : (∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Z ⇔ r ℚo.< ℚ.0#) →
                ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ L Z ⇔ ⟨ g , s ⟩ ⊩ L
  Sum-zeroʳ-L z g s = mk⇔ (λ m → to (Sum-zeroˡ-L z g s) (Sum-comm L Z g s m))
                          (λ m → Sum-comm Z L g s (from (Sum-zeroˡ-L z g s) m))

  Sum-zeroʳ-U : (∀ {Δ} (g : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → ⟨ g , r ⟩ ⊩ Z ⇔ ℚ.0# ℚo.< r) →
                ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ U Z ⇔ ⟨ g , s ⟩ ⊩ U
  Sum-zeroʳ-U z g s = mk⇔ (λ m → to (Sum-zeroˡ-U z g s) (Sum-comm U Z g s m))
                          (λ m → Sum-comm Z U g s (from (Sum-zeroˡ-U z g s) m))

------------------------------------------------------------------------
-- Inverse laws

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where

  Sum-invL : ∀ {N : Sub (Γ ×ᶜ Qᶜ)} →
             (∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ N ⇔ ⟨ g , ℚ.- t ⟩ ⊩ U) →
             ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ L N ⇔ s ℚo.< ℚ.0#
  Sum-invL {N} n {Δ} g s = mk⇔ (λ m → fwd (Sum-elim L N g s m)) bwd
    where
    fwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ L × ⟨ g ∘ k , s ∘ k ℚ.- r ⟩ ⊩ N)) → s ℚo.< ℚ.0#
    fwd (c ▸ (r , l , m)) = <-local c (ℚo.<-resp-≈ refl (QH.sym _ (ℚ.∘-0 (cover c))) (self-neg
      (ℚo.<-resp-≈ refl (negdiff (s ∘ cover c) r)
        (Cuts.L<U ic (g ∘ cover c) l (to (n (g ∘ cover c) (s ∘ cover c ℚ.- r)) m)))))
    bwd : s ℚo.< ℚ.0# → ⟨ g , s ⟩ ⊩ Sumₛ L N
    bwd p = go (Gap-elim L U g (ℚ.- s) (locate ic g (0<-neg p)))
      where
      go : Locally (λ k → Σ[ a ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , a ⟩ ⊩ L × ⟨ g ∘ k , a ℚ.+ (ℚ.- s) ∘ k ⟩ ⊩ U)) →
           ⟨ g , s ⟩ ⊩ Sumₛ L N
      go (c ▸ (a , l , u)) = local {φ = Sumₛ L N} c (Sum-intro L N (g ∘ cover c) (s ∘ cover c) a l
        (from (n (g ∘ cover c) (s ∘ cover c ℚ.- a))
          (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ refl
            (QH.+-congˡ _ (ℚ.∘-- s (cover c)) ○ QH.sym _ (negdiff (s ∘ cover c) a))) u)))

  Sum-invU : ∀ {M : Sub (Γ ×ᶜ Qᶜ)} →
             (∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ M ⇔ ⟨ g , ℚ.- t ⟩ ⊩ L) →
             ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ U M ⇔ ℚ.0# ℚo.< s
  Sum-invU {M} n {Δ} g s = mk⇔ (λ m → fwd (Sum-elim U M g s m)) bwd
    where
    fwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ U × ⟨ g ∘ k , s ∘ k ℚ.- r ⟩ ⊩ M)) → ℚ.0# ℚo.< s
    fwd (c ▸ (r , u , m)) = <-local c (ℚo.<-resp-≈ (QH.sym _ (ℚ.∘-0 (cover c))) refl (self-pos
      (ℚo.<-resp-≈ (negdiff (s ∘ cover c) r) refl
        (Cuts.L<U ic (g ∘ cover c) (to (n (g ∘ cover c) (s ∘ cover c ℚ.- r)) m) u))))
    bwd : ℚ.0# ℚo.< s → ⟨ g , s ⟩ ⊩ Sumₛ U M
    bwd p = go (Gap-elim L U g s (locate ic g p))
      where
      go : Locally (λ k → Σ[ a ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , a ⟩ ⊩ L × ⟨ g ∘ k , a ℚ.+ s ∘ k ⟩ ⊩ U)) →
           ⟨ g , s ⟩ ⊩ Sumₛ U M
      go (c ▸ (a , l , u)) = local {φ = Sumₛ U M} c (Sum-intro U M (g ∘ cover c) (s ∘ cover c) (a ℚ.+ s ∘ cover c) u
        (from (n (g ∘ cover c) (s ∘ cover c ℚ.- (a ℚ.+ s ∘ cover c)))
          (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ refl
            (QH.sym _ (negdiff (s ∘ cover c) (a ℚ.+ s ∘ cover c) ○ diff (QH.+-comm _ (s ∘ cover c) a)))) l)))

  Sum-invL′ : ∀ {N : Sub (Γ ×ᶜ Qᶜ)} →
              (∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ N ⇔ ⟨ g , ℚ.- t ⟩ ⊩ U) →
              ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ N L ⇔ s ℚo.< ℚ.0#
  Sum-invL′ {N} n g s = mk⇔ (λ m → to (Sum-invL n g s) (Sum-comm N L g s m))
                            (λ p → Sum-comm L N g s (from (Sum-invL n g s) p))

  Sum-invU′ : ∀ {M : Sub (Γ ×ᶜ Qᶜ)} →
              (∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ M ⇔ ⟨ g , ℚ.- t ⟩ ⊩ L) →
              ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ M U ⇔ ℚ.0# ℚo.< s
  Sum-invU′ {M} n g s = mk⇔ (λ m → to (Sum-invU n g s) (Sum-comm M U g s m))
                            (λ p → Sum-comm U M g s (from (Sum-invU n g s) p))

------------------------------------------------------------------------
-- Negation: −(a + b) = (−a) + (−b), at the level of formulas.

module _ {Γ} {φ ψ φ′ ψ′ : Sub (Γ ×ᶜ Qᶜ)}
  (eφ : ∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ φ′ ⇔ ⟨ g , ℚ.- t ⟩ ⊩ φ)
  (eψ : ∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ ψ′ ⇔ ⟨ g , ℚ.- t ⟩ ⊩ ψ) where

  private
    -- −r + −(t − r) ≈ −t
    negsum : ∀ {D} (r t : D ⇒ Qᶜ) → ℚ.- r ℚ.+ ℚ.- (t ℚ.- r) ≈ ℚ.- t
    negsum {D} r t = QP.⁻¹-∙-comm D r (t ℚ.- r) ○ QH.-‿cong D (shift r t)

    inv⊩ : ∀ {χ : Sub (Γ ×ᶜ Qᶜ)} {D} {g : D ⇒ Γ} {t : D ⇒ Qᶜ} → ⟨ g , t ⟩ ⊩ χ → ⟨ g , ℚ.- (ℚ.- t) ⟩ ⊩ χ
    inv⊩ {χ} {t = t} = ⊩-resp-≈ {φ = χ} (⟨⟩-cong₂ refl (QH.sym _ (inv t)))

  Sum-neg : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′ ⇔ ⟨ g , ℚ.- s ⟩ ⊩ Sumₛ φ ψ
  Sum-neg {Δ} g s = mk⇔ (λ m → fwd (Sum-elim φ′ ψ′ g s m)) (λ m → bwd (Sum-elim φ ψ g (ℚ.- s) m))
    where
    fwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ φ′ × ⟨ g ∘ k , s ∘ k ℚ.- r ⟩ ⊩ ψ′)) →
          ⟨ g , ℚ.- s ⟩ ⊩ Sumₛ φ ψ
    fwd (c ▸ (r , a , b)) = local {φ = Sumₛ φ ψ} c
      (Sum-intro′ φ ψ (g ∘ cover c) (to (eφ (g ∘ cover c) r) a) (to (eψ (g ∘ cover c) (s ∘ cover c ℚ.- r)) b)
        (negsum r (s ∘ cover c) ○ QH.sym _ (ℚ.∘-- s (cover c))))
    bwd : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ φ × ⟨ g ∘ k , (ℚ.- s) ∘ k ℚ.- r ⟩ ⊩ ψ)) →
          ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
    bwd (c ▸ (r , a , b)) = local {φ = Sumₛ φ′ ψ′} c
      (Sum-intro′ φ′ ψ′ (g ∘ cover c) (from (eφ (g ∘ cover c) (ℚ.- r)) (inv⊩ {χ = φ} a))
        (from (eψ (g ∘ cover c) (ℚ.- ((ℚ.- s) ∘ cover c ℚ.- r))) (inv⊩ {χ = ψ} b))
        (QP.⁻¹-∙-comm _ r ((ℚ.- s) ∘ cover c ℚ.- r) ○ QH.-‿cong _ (shift r ((ℚ.- s) ∘ cover c))
          ○ QH.-‿cong _ (ℚ.∘-- s (cover c)) ○ inv (s ∘ cover c)))

------------------------------------------------------------------------
-- Associativity, for formulas φ₁₂, φ₂₃ forced exactly where the sums are.

module _ {Γ} {φ₁ φ₂ φ₃ φ₁₂ φ₂₃ : Sub (Γ ×ᶜ Qᶜ)}
  (e₁₂ : ∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ φ₁₂ ⇔ ⟨ g , t ⟩ ⊩ Sumₛ φ₁ φ₂)
  (e₂₃ : ∀ {Δ} (g : Δ ⇒ Γ) (t : Δ ⇒ Qᶜ) → ⟨ g , t ⟩ ⊩ φ₂₃ ⇔ ⟨ g , t ⟩ ⊩ Sumₛ φ₂ φ₃) where

  private
    to₁₂ : Lemma
    to₁₂ = fact (∙ ▹ Γ ▹ Qᶜ) (λ p t → φ₁₂ [ p , t ] ⟹ Sumₛ φ₁ φ₂ [ p , t ]) ≡-refl
      λ p t → to (e₁₂ p t)

    from₁₂ : Lemma
    from₁₂ = fact (∙ ▹ Γ ▹ Qᶜ) (λ p t → Sumₛ φ₁ φ₂ [ p , t ] ⟹ φ₁₂ [ p , t ]) ≡-refl
      λ p t → from (e₁₂ p t)

    to₂₃ : Lemma
    to₂₃ = fact (∙ ▹ Γ ▹ Qᶜ) (λ p t → φ₂₃ [ p , t ] ⟹ Sumₛ φ₂ φ₃ [ p , t ]) ≡-refl
      λ p t → to (e₂₃ p t)

    from₂₃ : Lemma
    from₂₃ = fact (∙ ▹ Γ ▹ Qᶜ) (λ p t → Sumₛ φ₂ φ₃ [ p , t ] ⟹ φ₂₃ [ p , t ]) ≡-refl
      λ p t → from (e₂₃ p t)

    -- (r − a) + (s − r) ≈ s − a
    telescope : Lemma
    telescope = ring 3 (λ r a s → (r :- a) :+ (s :- r) := s :- a) solved

    -- (a + b) + ((s − a) − b) ≈ s
    regroup : Lemma
    regroup = ring 3 (λ a b s → (a :+ b) :+ ((s :- a) :- b) := s) solved

    assoc⇒ˡ : Lemma
    assoc⇒ˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p s → Sumₛ φ₁₂ φ₃ [ p , s ] ⟹ Sumₛ φ₁ φ₂₃ [ p , s ])
      (λ { p s s∈ → do
        (r , r∈φ₁₂ , s-r∈φ₃) ← get (split φ₁₂ φ₃) s∈
        r∈φ₁+φ₂              ← get to₁₂ r∈φ₁₂
        (a , a∈φ₁ , r-a∈φ₂)  ← get (split φ₁ φ₂) r∈φ₁+φ₂
        s-a∈φ₂+φ₃            ← get (join φ₂ φ₃) r-a∈φ₂ s-r∈φ₃ (equation telescope)
        s-a∈φ₂₃              ← get from₂₃ s-a∈φ₂+φ₃
        s∈sum                ← get (join φ₁ φ₂₃) a∈φ₁ s-a∈φ₂₃ (equation add-diff)
        done s∈sum })
      qed

    assoc⇐ˡ : Lemma
    assoc⇐ˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p s → Sumₛ φ₁ φ₂₃ [ p , s ] ⟹ Sumₛ φ₁₂ φ₃ [ p , s ])
      (λ { p s s∈ → do
        (a , a∈φ₁ , s-a∈φ₂₃)  ← get (split φ₁ φ₂₃) s∈
        s-a∈φ₂+φ₃             ← get to₂₃ s-a∈φ₂₃
        (b , b∈φ₂ , s-a-b∈φ₃) ← get (split φ₂ φ₃) s-a∈φ₂+φ₃
        a+b∈φ₁+φ₂             ← get (join φ₁ φ₂) a∈φ₁ b∈φ₂ reflᵖ
        a+b∈φ₁₂               ← get from₁₂ a+b∈φ₁+φ₂
        s∈sum                 ← get (join φ₁₂ φ₃) a+b∈φ₁₂ s-a-b∈φ₃ (equation regroup)
        done s∈sum })
      qed

  Sum-assoc : ∀ {Δ} (g : Δ ⇒ Γ) (s : Δ ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ₁₂ φ₃ ⇔ ⟨ g , s ⟩ ⊩ Sumₛ φ₁ φ₂₃
  Sum-assoc g s = mk⇔ (at-elements assoc⇒ˡ g s) (at-elements assoc⇐ˡ g s)

------------------------------------------------------------------------
-- Translation: a rational in U₁ ∩ φ₂ gives, locally, one in
-- Sumₛ U₁ U₃ ∩ Sumₛ φ₂ L₃ (used for x < y ⇒ x + z < y + z).

module _ {Γ} {L₁ U₁ L₃ U₃ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₃ : S.IsCut isRationals L₃ U₃) {φ₂ : Sub (Γ ×ᶜ Qᶜ)} where

  private
    module C₁ = CutFacts ic₁
    module C₃ = CutFacts ic₃

    -- r + (a + (q − r)) ≈ q + a
    swap : Lemma
    swap = ring 3 (λ q r a → r :+ (a :+ (q :- r)) := q :+ a) solved

    betweenˡ : Lemma
    betweenˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → U₁ [ p , q ] & φ₂ [ p , q ] ⟹
                 ∃[ t ∶ Qᶜ ] (Sumₛ U₁ U₃ [ p , t ] ∧ⱽ Sumₛ φ₂ L₃ [ p , t ]))
      (λ { p q q∈U₁ q∈φ₂ → do
        (r , r<q , r∈U₁)      ← get C₁.roundU q∈U₁
        0<q-r                 ← get <⇒0<- r<q
        (a , a∈L₃ , a+q-r∈U₃) ← get C₃.gap 0<q-r
        q+a∈U                 ← get (join U₁ U₃) r∈U₁ a+q-r∈U₃ (equation swap)
        q+a∈φ₂+L₃             ← get (join φ₂ L₃) q∈φ₂ a∈L₃ reflᵖ
        done (q ℚ.‵+ a , q+a∈U , q+a∈φ₂+L₃) })
      qed

  Sum-between : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U₁ → ⟨ g , q ⟩ ⊩ φ₂ →
                Locally (λ k → Locally (λ j → Σ[ p ∈ _ ⇒ Qᶜ ] (⟨ (g ∘ k) ∘ j , p ⟩ ⊩ Sumₛ U₁ U₃ × ⟨ (g ∘ k) ∘ j , p ⟩ ⊩ Sumₛ φ₂ L₃)))
  Sum-between g q u m = mapᴸ
    (λ k (r , a , b) → pureᴸ (r , ⊩-resp-≈ {φ = Sumₛ U₁ U₃} (⟨⟩-cong₂ (⟺ identityʳ) refl) a
                                , ⊩-resp-≈ {φ = Sumₛ φ₂ L₃} (⟨⟩-cong₂ (⟺ identityʳ) refl) b))
    (at-elements betweenˡ g q (u , m))
