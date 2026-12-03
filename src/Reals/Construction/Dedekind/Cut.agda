{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the object of Dedekind cuts.
--
-- With a power object PQ of the rationals, a pair (L, U) of predicates
-- on Γ × ℚ is a map Γ ⇒ PQ × PQ. The cut conditions of the
-- specification (IsCut) are one formula Cutₛ on PQ × PQ, built with
-- ∃, ∀ (Heyting), ⇨, ∨ and ⊥; its forcing clause (cut-⇔) is IsCut
-- itself. The Dedekind reals are its domain ℝᴰ, so a generalised
-- element of ℝᴰ is exactly a cut at that stage.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Internal.PowerObject as PO

module Reals.Construction.Dedekind.Cut
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open HeytingSubobjects heyting
open HeytingSubobjects-Properties heyting
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η; unique′; _⁂_)
  renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qᶜ = ℚ.Carrier
  module PQ = PO.PowerObject PQ
  P = PQ.P

  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- Pairs of predicates, and membership

PP : Obj
PP = P ×ᶜ P

-- q is in the predicate named by p
infix 4 _∋_
_∋_ : Δ ⇒ P → Δ ⇒ Qᶜ → Set _
p ∋ q = ⟨ p , q ⟩ ⊩ PQ.∈ₛ

∋-resp : ∀ {p p′ : Δ ⇒ P} {q q′ : Δ ⇒ Qᶜ} → p ≈ p′ → q ≈ q′ → p ∋ q → p′ ∋ q′
∋-resp p≈ q≈ = ⊩-resp-≈ {φ = PQ.∈ₛ} (⟨⟩-cong₂ p≈ q≈)

∋-stable : ∀ {p : Γ ⇒ P} {q : Γ ⇒ Qᶜ} (g : Δ ⇒ Γ) → p ∋ q → p ∘ g ∋ q ∘ g
∋-stable g m = ⊩-resp-≈ {φ = PQ.∈ₛ} ⟨⟩∘ (⊩-stable {φ = PQ.∈ₛ} g m)

-- The lower and upper predicates of c : Γ ⇒ PQ × PQ.
lower upper : Γ ⇒ PP → Sub (Γ ×ᶜ Qᶜ)
lower c = PQ.extent (π₁ ∘ c)
upper c = PQ.extent (π₂ ∘ c)

⊩-lower : ∀ (c : Γ ⇒ PP) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ lower c ⇔ π₁ ∘ (c ∘ g) ∋ q
⊩-lower c g q = mk⇔
  (λ h → ∋-resp assoc refl (to (PQ.⊩-extent (π₁ ∘ c) g q) h))
  (λ h → from (PQ.⊩-extent (π₁ ∘ c) g q) (∋-resp sym-assoc refl h))

⊩-upper : ∀ (c : Γ ⇒ PP) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ upper c ⇔ π₂ ∘ (c ∘ g) ∋ q
⊩-upper c g q = mk⇔
  (λ h → ∋-resp assoc refl (to (PQ.⊩-extent (π₂ ∘ c) g q) h))
  (λ h → from (PQ.⊩-extent (π₂ ∘ c) g q) (∋-resp sym-assoc refl h))

------------------------------------------------------------------------
-- Atomic formulas in a context C

module _ {C : Obj} where
  -- f₂ ∈ f₁
  Mem : C ⇒ P → C ⇒ Qᶜ → Sub C
  Mem f₁ f₂ = ⟨ f₁ , f₂ ⟩ ^* PQ.∈ₛ

  ⊩-Mem : ∀ (f₁ : C ⇒ P) (f₂ : C ⇒ Qᶜ) (a : Δ ⇒ C) → a ⊩ Mem f₁ f₂ ⇔ f₁ ∘ a ∋ f₂ ∘ a
  ⊩-Mem f₁ f₂ a = mk⇔
    (λ h → ⊩-resp-≈ {φ = PQ.∈ₛ} ⟨⟩∘ (to (⊩-^* ⟨ f₁ , f₂ ⟩ {PQ.∈ₛ}) h))
    (λ h → from (⊩-^* ⟨ f₁ , f₂ ⟩ {PQ.∈ₛ}) (⊩-resp-≈ {φ = PQ.∈ₛ} (⟺ ⟨⟩∘) h))

  -- f₁ < f₂
  Lt : C ⇒ Qᶜ → C ⇒ Qᶜ → Sub C
  Lt f₁ f₂ = ⟨ f₁ , f₂ ⟩ ^* ℚo.<ₛ

  ⊩-Lt : ∀ (f₁ f₂ : C ⇒ Qᶜ) (a : Δ ⇒ C) → a ⊩ Lt f₁ f₂ ⇔ f₁ ∘ a ℚo.< f₂ ∘ a
  ⊩-Lt f₁ f₂ a = mk⇔
    (λ h → ⊩-resp-≈ {φ = ℚo.<ₛ} ⟨⟩∘ (to (⊩-^* ⟨ f₁ , f₂ ⟩ {ℚo.<ₛ}) h))
    (λ h → from (⊩-^* ⟨ f₁ , f₂ ⟩ {ℚo.<ₛ}) (⊩-resp-≈ {φ = ℚo.<ₛ} (⟺ ⟨⟩∘) h))

------------------------------------------------------------------------
-- Quantifying over a rational

module _ {X : Obj} where
  -- ∀ q. φ(a, q)
  ⊩-∀ℚ : ∀ {a : Γ ⇒ X} {φ : Sub (X ×ᶜ Qᶜ)} →
         a ⊩ ∀ₛ π₁ φ ⇔ (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ a ∘ g , q ⟩ ⊩ φ)
  ⊩-∀ℚ {a = a} {φ} = mk⇔
    (λ h {Δ} g q → to (⊩-∀ {a = a} π₁ {φ}) h {Δ} g ⟨ a ∘ g , q ⟩ project₁)
    (λ h → from (⊩-∀ {a = a} π₁ {φ}) λ {Δ} g b eq →
       ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ eq) refl ○ g-η) (h {Δ} g (π₂ ∘ b)))

  -- ∃ q. φ(a, q)
  ⊩-∃ℚ : ∀ {a : Γ ⇒ X} {φ : Sub (X ×ᶜ Qᶜ)} →
         a ⊩ ∃ₛ π₁ φ ⇔ (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ a ∘ cover c , q ⟩ ⊩ φ)
  ⊩-∃ℚ {a = a} {φ} = mk⇔
    (λ h → let (c , b , eq , bφ) = to (⊩-∃ π₁ {φ}) h
           in c , π₂ ∘ b , ⊩-resp-≈ {φ = φ} (⟺ g-η ○ ⟨⟩-cong₂ eq refl) bφ)
    (λ (c , q , φq) → from (⊩-∃ π₁ {φ}) (c , ⟨ a ∘ cover c , q ⟩ , project₁ , φq))

  -- Kripke implication, used at the current stage.
  ⇨-now : ∀ {a : Γ ⇒ X} {φ ψ : Sub X} → a ⊩ φ ⇨ₛ ψ → a ⊩ φ → a ⊩ ψ
  ⇨-now {a = a} {φ} {ψ} h p =
    ⊩-resp-≈ {φ = ψ} identityʳ (to (⊩-⇨ {φ = φ} {ψ}) h id (⊩-resp-≈ {φ = φ} (⟺ identityʳ) p))

------------------------------------------------------------------------
-- The cut formula, on PP × ℚ (one rational q) and PP × ℚ × ℚ (q, r)

private
  C₁ C₂ : Obj
  C₁ = PP ×ᶜ Qᶜ
  C₂ = C₁ ×ᶜ Qᶜ

  -- q ∈ L, q ∈ U
  L₁ U₁ : Sub C₁
  L₁ = Mem (π₁ ∘ π₁) π₂
  U₁ = Mem (π₂ ∘ π₁) π₂

  -- r ∈ L, r ∈ U, q ∈ L, q < r, r < q
  L₂ U₂ Lq₂ q<r r<q : Sub C₂
  L₂  = Mem (π₁ ∘ (π₁ ∘ π₁)) π₂
  U₂  = Mem (π₂ ∘ (π₁ ∘ π₁)) π₂
  Lq₂ = Mem (π₁ ∘ (π₁ ∘ π₁)) (π₂ ∘ π₁)
  q<r = Lt (π₂ ∘ π₁) π₂
  r<q = Lt π₂ (π₂ ∘ π₁)

  ExL ExU : Sub C₁
  ExL = ∃ₛ π₁ (q<r ∧ₛ L₂)
  ExU = ∃ₛ π₁ (r<q ∧ₛ U₂)

InhLₛ InhUₛ RndLₛ RndUₛ Disjₛ Locₛ : Sub PP
InhLₛ = ∃ₛ π₁ L₁
InhUₛ = ∃ₛ π₁ U₁
RndLₛ = ∀ₛ π₁ ((L₁ ⇨ₛ ExL) ∧ₛ (ExL ⇨ₛ L₁))
RndUₛ = ∀ₛ π₁ ((U₁ ⇨ₛ ExU) ∧ₛ (ExU ⇨ₛ U₁))
Disjₛ = ∀ₛ π₁ ((L₁ ∧ₛ U₁) ⇨ₛ ⊥ₛ)
Locₛ  = ∀ₛ π₁ (∀ₛ π₁ (q<r ⇨ₛ (Lq₂ ∨ₛ U₂)))

T₅ T₄ T₃ T₂ : Sub PP
T₅ = Disjₛ ∧ₛ Locₛ
T₄ = RndUₛ ∧ₛ T₅
T₃ = RndLₛ ∧ₛ T₄
T₂ = InhUₛ ∧ₛ T₃

Cutₛ : Sub PP
Cutₛ = InhLₛ ∧ₛ T₂

------------------------------------------------------------------------
-- Forcing the cut formula is being a cut

private
  -- Points of C₁ and C₂, and the formulas there.
  ∘⟨⟨⟩⟩ : ∀ {c′ : Γ ⇒ PP} {q r : Γ ⇒ Qᶜ} (k : Δ ⇒ Γ) →
          ⟨ ⟨ c′ , q ⟩ , r ⟩ ∘ k ≈ ⟨ ⟨ c′ ∘ k , q ∘ k ⟩ , r ∘ k ⟩
  ∘⟨⟨⟩⟩ k = ⟨⟩∘ ○ ⟨⟩-cong₂ ⟨⟩∘ refl

  pL₁ : ∀ (c′ : Δ ⇒ PP) (q : Δ ⇒ Qᶜ) → ⟨ c′ , q ⟩ ⊩ L₁ ⇔ π₁ ∘ c′ ∋ q
  pL₁ c′ q = mk⇔ (λ h → ∋-resp (pullʳ project₁) project₂ (to (⊩-Mem (π₁ ∘ π₁) π₂ ⟨ c′ , q ⟩) h))
                 (λ h → from (⊩-Mem (π₁ ∘ π₁) π₂ ⟨ c′ , q ⟩) (∋-resp (⟺ (pullʳ project₁)) (⟺ project₂) h))

  pU₁ : ∀ (c′ : Δ ⇒ PP) (q : Δ ⇒ Qᶜ) → ⟨ c′ , q ⟩ ⊩ U₁ ⇔ π₂ ∘ c′ ∋ q
  pU₁ c′ q = mk⇔ (λ h → ∋-resp (pullʳ project₁) project₂ (to (⊩-Mem (π₂ ∘ π₁) π₂ ⟨ c′ , q ⟩) h))
                 (λ h → from (⊩-Mem (π₂ ∘ π₁) π₂ ⟨ c′ , q ⟩) (∋-resp (⟺ (pullʳ project₁)) (⟺ project₂) h))

  c₂ : ∀ {c′ : Δ ⇒ PP} {q r : Δ ⇒ Qᶜ} → (π₁ ∘ π₁) ∘ ⟨ ⟨ c′ , q ⟩ , r ⟩ ≈ c′
  c₂ = pullʳ project₁ ○ project₁

  q₂ : ∀ {c′ : Δ ⇒ PP} {q r : Δ ⇒ Qᶜ} → (π₂ ∘ π₁) ∘ ⟨ ⟨ c′ , q ⟩ , r ⟩ ≈ q
  q₂ = pullʳ project₁ ○ project₂

  pL₂ : ∀ (c′ : Δ ⇒ PP) (q r : Δ ⇒ Qᶜ) → ⟨ ⟨ c′ , q ⟩ , r ⟩ ⊩ L₂ ⇔ π₁ ∘ c′ ∋ r
  pL₂ c′ q r = mk⇔ (λ h → ∋-resp (pullʳ c₂) project₂ (to (⊩-Mem (π₁ ∘ (π₁ ∘ π₁)) π₂ ⟨ ⟨ c′ , q ⟩ , r ⟩) h))
                   (λ h → from (⊩-Mem (π₁ ∘ (π₁ ∘ π₁)) π₂ ⟨ ⟨ c′ , q ⟩ , r ⟩) (∋-resp (⟺ (pullʳ c₂)) (⟺ project₂) h))

  pU₂ : ∀ (c′ : Δ ⇒ PP) (q r : Δ ⇒ Qᶜ) → ⟨ ⟨ c′ , q ⟩ , r ⟩ ⊩ U₂ ⇔ π₂ ∘ c′ ∋ r
  pU₂ c′ q r = mk⇔ (λ h → ∋-resp (pullʳ c₂) project₂ (to (⊩-Mem (π₂ ∘ (π₁ ∘ π₁)) π₂ ⟨ ⟨ c′ , q ⟩ , r ⟩) h))
                   (λ h → from (⊩-Mem (π₂ ∘ (π₁ ∘ π₁)) π₂ ⟨ ⟨ c′ , q ⟩ , r ⟩) (∋-resp (⟺ (pullʳ c₂)) (⟺ project₂) h))

  pLq₂ : ∀ (c′ : Δ ⇒ PP) (q r : Δ ⇒ Qᶜ) → ⟨ ⟨ c′ , q ⟩ , r ⟩ ⊩ Lq₂ ⇔ π₁ ∘ c′ ∋ q
  pLq₂ c′ q r = mk⇔ (λ h → ∋-resp (pullʳ c₂) q₂ (to (⊩-Mem (π₁ ∘ (π₁ ∘ π₁)) (π₂ ∘ π₁) ⟨ ⟨ c′ , q ⟩ , r ⟩) h))
                    (λ h → from (⊩-Mem (π₁ ∘ (π₁ ∘ π₁)) (π₂ ∘ π₁) ⟨ ⟨ c′ , q ⟩ , r ⟩) (∋-resp (⟺ (pullʳ c₂)) (⟺ q₂) h))

  pq<r : ∀ (c′ : Δ ⇒ PP) (q r : Δ ⇒ Qᶜ) → ⟨ ⟨ c′ , q ⟩ , r ⟩ ⊩ q<r ⇔ q ℚo.< r
  pq<r c′ q r = mk⇔ (λ h → ℚo.<-resp-≈ q₂ project₂ (to (⊩-Lt (π₂ ∘ π₁) π₂ ⟨ ⟨ c′ , q ⟩ , r ⟩) h))
                    (λ h → from (⊩-Lt (π₂ ∘ π₁) π₂ ⟨ ⟨ c′ , q ⟩ , r ⟩) (ℚo.<-resp-≈ (⟺ q₂) (⟺ project₂) h))

  pr<q : ∀ (c′ : Δ ⇒ PP) (q r : Δ ⇒ Qᶜ) → ⟨ ⟨ c′ , q ⟩ , r ⟩ ⊩ r<q ⇔ r ℚo.< q
  pr<q c′ q r = mk⇔ (λ h → ℚo.<-resp-≈ project₂ q₂ (to (⊩-Lt π₂ (π₂ ∘ π₁) ⟨ ⟨ c′ , q ⟩ , r ⟩) h))
                    (λ h → from (⊩-Lt π₂ (π₂ ∘ π₁) ⟨ ⟨ c′ , q ⟩ , r ⟩) (ℚo.<-resp-≈ (⟺ project₂) (⟺ q₂) h))

  -- ∃ r > q. r ∈ L, at a point
  pExL : ∀ (c′ : Δ ⇒ PP) (q : Δ ⇒ Qᶜ) → ⟨ c′ , q ⟩ ⊩ ExL ⇔
         (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (q ∘ cover d ℚo.< r × π₁ ∘ (c′ ∘ cover d) ∋ r))
  pExL c′ q = mk⇔
    (λ h → let (d , r , φr) = to (⊩-∃ℚ {a = ⟨ c′ , q ⟩} {q<r ∧ₛ L₂}) h
               (lt , m) = to (⊩-∧ {φ = q<r} {L₂}) (⊩-resp-≈ {φ = q<r ∧ₛ L₂} (⟨⟩-cong₂ ⟨⟩∘ refl) φr)
           in d , r , to (pq<r (c′ ∘ cover d) (q ∘ cover d) r) lt , to (pL₂ (c′ ∘ cover d) (q ∘ cover d) r) m)
    (λ (d , r , lt , m) → from (⊩-∃ℚ {a = ⟨ c′ , q ⟩} {q<r ∧ₛ L₂}) (d , r ,
       ⊩-resp-≈ {φ = q<r ∧ₛ L₂} (⟨⟩-cong₂ (⟺ ⟨⟩∘) refl)
         (from (⊩-∧ {φ = q<r} {L₂}) (from (pq<r (c′ ∘ cover d) (q ∘ cover d) r) lt , from (pL₂ (c′ ∘ cover d) (q ∘ cover d) r) m))))

  pExU : ∀ (c′ : Δ ⇒ PP) (q : Δ ⇒ Qᶜ) → ⟨ c′ , q ⟩ ⊩ ExU ⇔
         (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (r ℚo.< q ∘ cover d × π₂ ∘ (c′ ∘ cover d) ∋ r))
  pExU c′ q = mk⇔
    (λ h → let (d , r , φr) = to (⊩-∃ℚ {a = ⟨ c′ , q ⟩} {r<q ∧ₛ U₂}) h
               (lt , m) = to (⊩-∧ {φ = r<q} {U₂}) (⊩-resp-≈ {φ = r<q ∧ₛ U₂} (⟨⟩-cong₂ ⟨⟩∘ refl) φr)
           in d , r , to (pr<q (c′ ∘ cover d) (q ∘ cover d) r) lt , to (pU₂ (c′ ∘ cover d) (q ∘ cover d) r) m)
    (λ (d , r , lt , m) → from (⊩-∃ℚ {a = ⟨ c′ , q ⟩} {r<q ∧ₛ U₂}) (d , r ,
       ⊩-resp-≈ {φ = r<q ∧ₛ U₂} (⟨⟩-cong₂ (⟺ ⟨⟩∘) refl)
         (from (⊩-∧ {φ = r<q} {U₂}) (from (pr<q (c′ ∘ cover d) (q ∘ cover d) r) lt , from (pU₂ (c′ ∘ cover d) (q ∘ cover d) r) m))))

  -- Kripke implication at a point of C₁, from its instances at later stages
  ⇨-at₁ : ∀ {c′ : Δ ⇒ PP} {q : Δ ⇒ Qᶜ} {φ ψ : Sub C₁} →
          (∀ {Δ′} (k : Δ′ ⇒ Δ) → ⟨ c′ ∘ k , q ∘ k ⟩ ⊩ φ → ⟨ c′ ∘ k , q ∘ k ⟩ ⊩ ψ) →
          ⟨ c′ , q ⟩ ⊩ φ ⇨ₛ ψ
  ⇨-at₁ {φ = φ} {ψ} h = from (⊩-⇨ {φ = φ} {ψ}) λ k p →
    ⊩-resp-≈ {φ = ψ} (⟺ ⟨⟩∘) (h k (⊩-resp-≈ {φ = φ} ⟨⟩∘ p))

  ⇨-at₂ : ∀ {c′ : Δ ⇒ PP} {q r : Δ ⇒ Qᶜ} {φ ψ : Sub C₂} →
          (∀ {Δ′} (k : Δ′ ⇒ Δ) → ⟨ ⟨ c′ ∘ k , q ∘ k ⟩ , r ∘ k ⟩ ⊩ φ → ⟨ ⟨ c′ ∘ k , q ∘ k ⟩ , r ∘ k ⟩ ⊩ ψ) →
          ⟨ ⟨ c′ , q ⟩ , r ⟩ ⊩ φ ⇨ₛ ψ
  ⇨-at₂ {φ = φ} {ψ} h = from (⊩-⇨ {φ = φ} {ψ}) λ k p →
    ⊩-resp-≈ {φ = ψ} (⟺ (∘⟨⟨⟩⟩ k)) (h k (⊩-resp-≈ {φ = φ} (∘⟨⟨⟩⟩ k) p))

  -- The lower/upper predicates at stage g, in terms of c ∘ g.
  low : ∀ (c : Γ ⇒ PP) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ lower c ⇔ ⟨ c ∘ g , q ⟩ ⊩ L₁
  low c g q = mk⇔ (λ h → from (pL₁ (c ∘ g) q) (to (⊩-lower c g q) h))
                  (λ h → from (⊩-lower c g q) (to (pL₁ (c ∘ g) q) h))

  upp : ∀ (c : Γ ⇒ PP) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ upper c ⇔ ⟨ c ∘ g , q ⟩ ⊩ U₁
  upp c g q = mk⇔ (λ h → from (pU₁ (c ∘ g) q) (to (⊩-upper c g q) h))
                  (λ h → from (⊩-upper c g q) (to (pU₁ (c ∘ g) q) h))

  module Fields (c : Γ ⇒ PP) where
    private
      module C = S.IsCut {isRationals = isRationals}

    inhL : c ⊩ InhLₛ ⇔ (Σ[ d ∈ Cover Γ ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ cover d , q ⟩ ⊩ lower c)
    inhL = mk⇔
      (λ h → let (d , q , m) = to (⊩-∃ℚ {a = c} {L₁}) h in d , q , from (low c (cover d) q) m)
      (λ (d , q , m) → from (⊩-∃ℚ {a = c} {L₁}) (d , q , to (low c (cover d) q) m))

    inhU : c ⊩ InhUₛ ⇔ (Σ[ d ∈ Cover Γ ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ cover d , q ⟩ ⊩ upper c)
    inhU = mk⇔
      (λ h → let (d , q , m) = to (⊩-∃ℚ {a = c} {U₁}) h in d , q , from (upp c (cover d) q) m)
      (λ (d , q , m) → from (⊩-∃ℚ {a = c} {U₁}) (d , q , to (upp c (cover d) q) m))

    -- ∃ r > q in lower c, at stage g
    exL : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ c ∘ g , q ⟩ ⊩ ExL ⇔
          (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (q ∘ cover d ℚo.< r × ⟨ g ∘ cover d , r ⟩ ⊩ lower c))
    exL g q = mk⇔
      (λ h → let (d , r , lt , m) = to (pExL (c ∘ g) q) h
             in d , r , lt , from (⊩-lower c (g ∘ cover d) r) (∋-resp (refl⟩∘⟨ assoc) refl m))
      (λ (d , r , lt , m) → from (pExL (c ∘ g) q)
         (d , r , lt , ∋-resp (refl⟩∘⟨ sym-assoc) refl (to (⊩-lower c (g ∘ cover d) r) m)))

    exU : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ c ∘ g , q ⟩ ⊩ ExU ⇔
          (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (r ℚo.< q ∘ cover d × ⟨ g ∘ cover d , r ⟩ ⊩ upper c))
    exU g q = mk⇔
      (λ h → let (d , r , lt , m) = to (pExU (c ∘ g) q) h
             in d , r , lt , from (⊩-upper c (g ∘ cover d) r) (∋-resp (refl⟩∘⟨ assoc) refl m))
      (λ (d , r , lt , m) → from (pExU (c ∘ g) q)
         (d , r , lt , ∋-resp (refl⟩∘⟨ sym-assoc) refl (to (⊩-upper c (g ∘ cover d) r) m)))

    RoundedL RoundedU : Set _
    RoundedL = ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ lower c ⇔
               (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (q ∘ cover d ℚo.< r × ⟨ g ∘ cover d , r ⟩ ⊩ lower c))
    RoundedU = ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ upper c ⇔
               (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (r ℚo.< q ∘ cover d × ⟨ g ∘ cover d , r ⟩ ⊩ upper c))

    rndL : c ⊩ RndLₛ ⇔ RoundedL
    rndL = mk⇔
      (λ h {Δ} g q → let both = to (⊩-∧ {φ = L₁ ⇨ₛ ExL} {ExL ⇨ₛ L₁}) (to (⊩-∀ℚ {a = c} {(L₁ ⇨ₛ ExL) ∧ₛ (ExL ⇨ₛ L₁)}) h g q)
                     in mk⇔ (λ m → to (exL g q) (⇨-now {φ = L₁} {ExL} (proj₁ both) (to (low c g q) m)))
                            (λ ex → from (low c g q) (⇨-now {φ = ExL} {L₁} (proj₂ both) (from (exL g q) ex))))
      (λ rnd → from (⊩-∀ℚ {a = c} {(L₁ ⇨ₛ ExL) ∧ₛ (ExL ⇨ₛ L₁)}) λ g q →
         from (⊩-∧ {φ = L₁ ⇨ₛ ExL} {ExL ⇨ₛ L₁})
           ( ⇨-at₁ {φ = L₁} {ExL} (λ k m → re-exL g k q
               (from (exL (g ∘ k) (q ∘ k)) (to (rnd (g ∘ k) (q ∘ k)) (from (low c (g ∘ k) (q ∘ k)) (re-L₁ g k q m)))))
           , ⇨-at₁ {φ = ExL} {L₁} (λ k ex → re-L₁′ g k q
               (to (low c (g ∘ k) (q ∘ k)) (from (rnd (g ∘ k) (q ∘ k)) (to (exL (g ∘ k) (q ∘ k)) (re-exL′ g k q ex)))))))
      where
      re : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ≈ ⟨ c ∘ (g ∘ k) , q ∘ k ⟩
      re g k q = ⟨⟩-cong₂ assoc refl
      re-L₁ : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ L₁ → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ L₁
      re-L₁ g k q = ⊩-resp-≈ {φ = L₁} (re g k q)
      re-L₁′ : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ L₁ → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ L₁
      re-L₁′ g k q = ⊩-resp-≈ {φ = L₁} (⟺ (re g k q))
      re-exL : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ ExL → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ ExL
      re-exL g k q = ⊩-resp-≈ {φ = ExL} (⟺ (re g k q))
      re-exL′ : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ ExL → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ ExL
      re-exL′ g k q = ⊩-resp-≈ {φ = ExL} (re g k q)

    rndU : c ⊩ RndUₛ ⇔ RoundedU
    rndU = mk⇔
      (λ h {Δ} g q → let both = to (⊩-∧ {φ = U₁ ⇨ₛ ExU} {ExU ⇨ₛ U₁}) (to (⊩-∀ℚ {a = c} {(U₁ ⇨ₛ ExU) ∧ₛ (ExU ⇨ₛ U₁)}) h g q)
                     in mk⇔ (λ m → to (exU g q) (⇨-now {φ = U₁} {ExU} (proj₁ both) (to (upp c g q) m)))
                            (λ ex → from (upp c g q) (⇨-now {φ = ExU} {U₁} (proj₂ both) (from (exU g q) ex))))
      (λ rnd → from (⊩-∀ℚ {a = c} {(U₁ ⇨ₛ ExU) ∧ₛ (ExU ⇨ₛ U₁)}) λ g q →
         from (⊩-∧ {φ = U₁ ⇨ₛ ExU} {ExU ⇨ₛ U₁})
           ( ⇨-at₁ {φ = U₁} {ExU} (λ k m → re-exU g k q
               (from (exU (g ∘ k) (q ∘ k)) (to (rnd (g ∘ k) (q ∘ k)) (from (upp c (g ∘ k) (q ∘ k)) (re-U₁ g k q m)))))
           , ⇨-at₁ {φ = ExU} {U₁} (λ k ex → re-U₁′ g k q
               (to (upp c (g ∘ k) (q ∘ k)) (from (rnd (g ∘ k) (q ∘ k)) (to (exU (g ∘ k) (q ∘ k)) (re-exU′ g k q ex)))))))
      where
      re : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ≈ ⟨ c ∘ (g ∘ k) , q ∘ k ⟩
      re g k q = ⟨⟩-cong₂ assoc refl
      re-U₁ : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ U₁ → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ U₁
      re-U₁ g k q = ⊩-resp-≈ {φ = U₁} (re g k q)
      re-U₁′ : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ U₁ → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ U₁
      re-U₁′ g k q = ⊩-resp-≈ {φ = U₁} (⟺ (re g k q))
      re-exU : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ ExU → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ ExU
      re-exU g k q = ⊩-resp-≈ {φ = ExU} (⟺ (re g k q))
      re-exU′ : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ⟨ (c ∘ g) ∘ k , q ∘ k ⟩ ⊩ ExU → ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ ExU
      re-exU′ g k q = ⊩-resp-≈ {φ = ExU} (re g k q)

    Disjoint : Set _
    Disjoint = ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ lower c → ⟨ g , q ⟩ ⊩ upper c → IsInitial Δ

    disj : c ⊩ Disjₛ ⇔ Disjoint
    disj = mk⇔
      (λ h {Δ} g q l u → to (⊩-⊥ {a = ⟨ c ∘ g , q ⟩})
         (⇨-now {φ = L₁ ∧ₛ U₁} {⊥ₛ} (to (⊩-∀ℚ {a = c} {(L₁ ∧ₛ U₁) ⇨ₛ ⊥ₛ}) h g q)
           (from (⊩-∧ {φ = L₁} {U₁}) (to (low c g q) l , to (upp c g q) u))))
      (λ dj → from (⊩-∀ℚ {a = c} {(L₁ ∧ₛ U₁) ⇨ₛ ⊥ₛ}) λ {Δ} g q →
         ⇨-at₁ {c′ = c ∘ g} {q} {φ = L₁ ∧ₛ U₁} {⊥ₛ} λ {Δ′} k lu →
           from (⊩-⊥ {Γ = Δ′} {a = ⟨ (c ∘ g) ∘ k , q ∘ k ⟩}) (go g k q dj
             (to (⊩-∧ {φ = L₁} {U₁}) (⊩-resp-≈ {φ = L₁ ∧ₛ U₁} (⟨⟩-cong₂ assoc refl) lu))))
      where
      go : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (k : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → Disjoint →
           (⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ L₁ × ⟨ c ∘ (g ∘ k) , q ∘ k ⟩ ⊩ U₁) → IsInitial Δ′
      go g k q dj (l , u) = dj (g ∘ k) (q ∘ k) (from (low c (g ∘ k) (q ∘ k)) l) (from (upp c (g ∘ k) (q ∘ k)) u)

    Located : Set _
    Located = ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q ℚo.< r →
              Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ lower c × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ upper c)

    -- the two disjuncts at a point, moved along a map k
    split-at : ∀ {Δ Δ′} (c′ : Δ ⇒ PP) (q r : Δ ⇒ Qᶜ) (k : Δ′ ⇒ Δ) →
               (⟨ ⟨ c′ , q ⟩ , r ⟩ ∘ k ⊩ Lq₂ ⇔ π₁ ∘ (c′ ∘ k) ∋ q ∘ k) × (⟨ ⟨ c′ , q ⟩ , r ⟩ ∘ k ⊩ U₂ ⇔ π₂ ∘ (c′ ∘ k) ∋ r ∘ k)
    split-at c′ q r k =
      mk⇔ (λ h → to (pLq₂ (c′ ∘ k) (q ∘ k) (r ∘ k)) (⊩-resp-≈ {φ = Lq₂} (∘⟨⟨⟩⟩ k) h))
          (λ h → ⊩-resp-≈ {φ = Lq₂} (⟺ (∘⟨⟨⟩⟩ k)) (from (pLq₂ (c′ ∘ k) (q ∘ k) (r ∘ k)) h)) ,
      mk⇔ (λ h → to (pU₂ (c′ ∘ k) (q ∘ k) (r ∘ k)) (⊩-resp-≈ {φ = U₂} (∘⟨⟨⟩⟩ k) h))
          (λ h → ⊩-resp-≈ {φ = U₂} (⟺ (∘⟨⟨⟩⟩ k)) (from (pU₂ (c′ ∘ k) (q ∘ k) (r ∘ k)) h))

    LocBody : Sub C₂
    LocBody = q<r ⇨ₛ (Lq₂ ∨ₛ U₂)

    loc-to : c ⊩ Locₛ → Located
    loc-to h {Δ} g {q} {r} lt = go (to (⊩-∨ {a = pt} {φ = Lq₂} {U₂}) at)
      where
      pt : Δ ⇒ C₂
      pt = ⟨ ⟨ c ∘ g , q ⟩ , r ⟩
      inner : ⟨ ⟨ c ∘ g , q ⟩ ∘ id , r ⟩ ⊩ LocBody
      inner = to (⊩-∀ℚ {a = ⟨ c ∘ g , q ⟩} {LocBody}) (to (⊩-∀ℚ {a = c} {∀ₛ π₁ LocBody}) h g q) id r
      at : pt ⊩ Lq₂ ∨ₛ U₂
      at = ⇨-now {a = pt} {φ = q<r} {Lq₂ ∨ₛ U₂}
             (⊩-resp-≈ {φ = LocBody} (⟨⟩-cong₂ identityʳ refl) inner) (from (pq<r (c ∘ g) q r) lt)
      go : Σ[ b ∈ BinaryCover Δ ] (pt ∘ e₁ b ⊩ Lq₂ × pt ∘ e₂ b ⊩ U₂) →
           Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ lower c × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ upper c)
      go (b , l , u) =
        b , from (⊩-lower c (g ∘ e₁ b) (q ∘ e₁ b)) (∋-resp (refl⟩∘⟨ assoc) refl (to (proj₁ (split-at (c ∘ g) q r (e₁ b))) l))
          , from (⊩-upper c (g ∘ e₂ b) (r ∘ e₂ b)) (∋-resp (refl⟩∘⟨ assoc) refl (to (proj₂ (split-at (c ∘ g) q r (e₂ b))) u))

    loc-from : Located → c ⊩ Locₛ
    loc-from lc = from (⊩-∀ℚ {a = c} {∀ₛ π₁ LocBody}) λ {Δ} g q →
      from (⊩-∀ℚ {a = ⟨ c ∘ g , q ⟩} {LocBody}) λ {Δ′} g′ r → step g q g′ r
      where
      fin : ∀ {Δ″} (c′ : Δ″ ⇒ PP) (g″ : Δ″ ⇒ Γ) (q″ r″ : Δ″ ⇒ Qᶜ) → c ∘ g″ ≈ c′ →
            Σ[ b ∈ BinaryCover Δ″ ] (⟨ g″ ∘ e₁ b , q″ ∘ e₁ b ⟩ ⊩ lower c × ⟨ g″ ∘ e₂ b , r″ ∘ e₂ b ⟩ ⊩ upper c) →
            ⟨ ⟨ c′ , q″ ⟩ , r″ ⟩ ⊩ Lq₂ ∨ₛ U₂
      fin c′ g″ q″ r″ eq (b , l , u) = from (⊩-∨ {a = ⟨ ⟨ c′ , q″ ⟩ , r″ ⟩} {φ = Lq₂} {U₂})
        ( b
        , from (proj₁ (split-at c′ q″ r″ (e₁ b))) (∋-resp (refl⟩∘⟨ (sym-assoc ○ (eq ⟩∘⟨refl))) refl (to (⊩-lower c (g″ ∘ e₁ b) (q″ ∘ e₁ b)) l))
        , from (proj₂ (split-at c′ q″ r″ (e₂ b))) (∋-resp (refl⟩∘⟨ (sym-assoc ○ (eq ⟩∘⟨refl))) refl (to (⊩-upper c (g″ ∘ e₂ b) (r″ ∘ e₂ b)) u)))
      step : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (g′ : Δ′ ⇒ Δ) (r : Δ′ ⇒ Qᶜ) → ⟨ ⟨ c ∘ g , q ⟩ ∘ g′ , r ⟩ ⊩ LocBody
      step g q g′ r = ⊩-resp-≈ {φ = LocBody} (⟨⟩-cong₂ (⟺ ⟨⟩∘) refl)
        (⇨-at₂ {c′ = (c ∘ g) ∘ g′} {q ∘ g′} {r} {q<r} {Lq₂ ∨ₛ U₂} λ {Δ″} k lt →
          fin (((c ∘ g) ∘ g′) ∘ k) (g ∘ (g′ ∘ k)) ((q ∘ g′) ∘ k) (r ∘ k) (sym-assoc ○ sym-assoc)
            (lc (g ∘ (g′ ∘ k)) (to (pq<r (((c ∘ g) ∘ g′) ∘ k) ((q ∘ g′) ∘ k) (r ∘ k)) lt)))

    loc : c ⊩ Locₛ ⇔ Located
    loc = mk⇔ loc-to loc-from

cut-⇔ : ∀ (c : Γ ⇒ PP) → c ⊩ Cutₛ ⇔ S.IsCut isRationals (lower c) (upper c)
cut-⇔ {Γ} c = mk⇔ to′ from′
  where
  open Fields c

  to′ : c ⊩ Cutₛ → S.IsCut isRationals (lower c) (upper c)
  to′ h = record
    { inhabitedL = to inhL i₁
    ; inhabitedU = to inhU i₂
    ; roundedL   = λ {Δ} → to rndL r₁ {Δ}
    ; roundedU   = λ {Δ} → to rndU r₂ {Δ}
    ; disjoint   = λ {Δ} → to disj d {Δ}
    ; located    = λ {Δ} → to loc l {Δ}
    }
    where
    i₁ : c ⊩ InhLₛ
    i₁ = proj₁ (to (⊩-∧ {a = c} {φ = InhLₛ} {T₂}) h)
    h₂ : c ⊩ T₂
    h₂ = proj₂ (to (⊩-∧ {a = c} {φ = InhLₛ} {T₂}) h)
    i₂ : c ⊩ InhUₛ
    i₂ = proj₁ (to (⊩-∧ {a = c} {φ = InhUₛ} {T₃}) h₂)
    h₃ : c ⊩ T₃
    h₃ = proj₂ (to (⊩-∧ {a = c} {φ = InhUₛ} {T₃}) h₂)
    r₁ : c ⊩ RndLₛ
    r₁ = proj₁ (to (⊩-∧ {a = c} {φ = RndLₛ} {T₄}) h₃)
    h₄ : c ⊩ T₄
    h₄ = proj₂ (to (⊩-∧ {a = c} {φ = RndLₛ} {T₄}) h₃)
    r₂ : c ⊩ RndUₛ
    r₂ = proj₁ (to (⊩-∧ {a = c} {φ = RndUₛ} {T₅}) h₄)
    h₅ : c ⊩ T₅
    h₅ = proj₂ (to (⊩-∧ {a = c} {φ = RndUₛ} {T₅}) h₄)
    d : c ⊩ Disjₛ
    d  = proj₁ (to (⊩-∧ {a = c} {φ = Disjₛ} {Locₛ}) h₅)
    l : c ⊩ Locₛ
    l  = proj₂ (to (⊩-∧ {a = c} {φ = Disjₛ} {Locₛ}) h₅)

  from′ : S.IsCut isRationals (lower c) (upper c) → c ⊩ Cutₛ
  from′ ic =
    from (⊩-∧ {a = c} {φ = InhLₛ} {T₂}) (from inhL IC.inhabitedL ,
    from (⊩-∧ {a = c} {φ = InhUₛ} {T₃}) (from inhU IC.inhabitedU ,
    from (⊩-∧ {a = c} {φ = RndLₛ} {T₄}) (from rndL (λ {Δ} → IC.roundedL {Δ}) ,
    from (⊩-∧ {a = c} {φ = RndUₛ} {T₅}) (from rndU (λ {Δ} → IC.roundedU {Δ}) ,
    from (⊩-∧ {a = c} {φ = Disjₛ} {Locₛ}) (from disj (λ {Δ} → IC.disjoint {Δ}) , from loc (λ {Δ} → IC.located {Δ}))))))
    where module IC = S.IsCut ic

------------------------------------------------------------------------
-- The object of Dedekind cuts

ℝᴰ : Obj
ℝᴰ = domₛ Cutₛ

-- The cut of an element.
cutOf : Γ ⇒ ℝᴰ → Γ ⇒ PP
cutOf x = ιₛ Cutₛ ∘ x

isCut : ∀ (x : Γ ⇒ ℝᴰ) → S.IsCut isRationals (lower (cutOf x)) (upper (cutOf x))
isCut x = to (cut-⇔ (cutOf x)) (mk⊩ x refl)

-- The lower and upper parts of an element.
Lo Up : Γ ⇒ ℝᴰ → Sub (Γ ×ᶜ Qᶜ)
Lo x = lower (cutOf x)
Up x = upper (cutOf x)

-- Composing equivalences (stdlib's _⇔-∘_ in diagrammatic order).
⇔-trans : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → A ⇔ B → B ⇔ C → A ⇔ C
⇔-trans f g = g ⇔-∘ f

-- The element of a cut.
fromCut : ∀ (c : Γ ⇒ PP) → S.IsCut isRationals (lower c) (upper c) → Γ ⇒ ℝᴰ
fromCut c ic = _⊩_.witness (from (cut-⇔ c) ic)

cutOf-fromCut : ∀ (c : Γ ⇒ PP) (ic : S.IsCut isRationals (lower c) (upper c)) → cutOf (fromCut c ic) ≈ c
cutOf-fromCut c ic = _⊩_.factors (from (cut-⇔ c) ic)

-- Two elements with the same cut are equal.
cut-ext : ∀ {x y : Γ ⇒ ℝᴰ} → cutOf x ≈ cutOf y → x ≈ y
cut-ext {x = x} {y} = ιₛ-mono Cutₛ x y
