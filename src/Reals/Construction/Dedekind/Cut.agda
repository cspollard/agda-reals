{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the object of Dedekind cuts.
--
-- With a power object PQ of the rationals, a pair (L, U) of predicates
-- on Γ × ℚ is a map Γ ⇒ PQ × PQ. The cut conditions of the
-- specification (IsCut) are one formula Cutᶠ in the context (c : PQ × PQ),
-- written in the Heyting fragment of Categories.Internal.Formula with
-- ∃, ∀, ⇒, ¬ and ∨, and Cutₛ = ⟦ Cutᶠ ⟧ᶠ. Its forcing clause (cut-⇔) is
-- IsCut itself: sound turns forcing into the Kripke reading ⊨, and each
-- field of IsCut is that reading up to associativity. The Dedekind reals are its domain ℝᴰ, so a generalised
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
import Categories.Internal.Formula as Formula
import Categories.Internal.Term as Term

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
open import Function.Construct.Symmetry using (⇔-sym)
open import Data.Unit.Polymorphic.Base using (tt)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open Formula regular extensive
  using ( Ctx; ∙; _▹_; Formula; Fmᴴ; Tmᶠ; Env; _∈ᶠ_; _∧ᶠ_; _∨ᶠ_; _⇒ᶠ_; ¬ᶠ_; ⊥ᶠ; ∃ᶠ; ∀ᶠ
        ; Var; var; _⇔ᶠ_; ∃ⁿ; ∀ⁿ; Λⁿ; ⟦_⟧ᶠ; _⊨_; _∘ᵉ_; _≈ᵉ_; ≈ᵉ-sym; sound; ⊨-resp; ⊨-⇒-now; ⊨-∀-now)
open HeytingSubobjects heyting
open HeytingSubobjects-Properties heyting
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
open Term cartesian using (‵⟨_,_⟩; _⊚_)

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

-- Membership f₂ ∈ f₁ as a subobject of C (used by Dedekind.Order).
module _ {C : Obj} where
  Mem : C ⇒ P → C ⇒ Qᶜ → Sub C
  Mem f₁ f₂ = ⟨ f₁ , f₂ ⟩ ^* PQ.∈ₛ

  ⊩-Mem : ∀ (f₁ : C ⇒ P) (f₂ : C ⇒ Qᶜ) (a : Δ ⇒ C) → a ⊩ Mem f₁ f₂ ⇔ f₁ ∘ a ∋ f₂ ∘ a
  ⊩-Mem f₁ f₂ a = mk⇔
    (λ h → ⊩-resp-≈ {φ = PQ.∈ₛ} ⟨⟩∘ (to (⊩-^* ⟨ f₁ , f₂ ⟩ {PQ.∈ₛ}) h))
    (λ h → from (⊩-^* ⟨ f₁ , f₂ ⟩ {PQ.∈ₛ}) (⊩-resp-≈ {φ = PQ.∈ₛ} (⟺ ⟨⟩∘) h))

-- ∃ q. φ(a, q), for subobjects built by hand (used by Dedekind.Order).
⊩-∃ℚ : ∀ {X} {a : Γ ⇒ X} {φ : Sub (X ×ᶜ Qᶜ)} →
       a ⊩ ∃ₛ π₁ φ ⇔ (Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ a ∘ cover c , q ⟩ ⊩ φ)
⊩-∃ℚ {a = a} {φ} = mk⇔
  (λ h → let (c , b , eq , bφ) = to (⊩-∃ π₁ {φ}) h
         in c , π₂ ∘ b , ⊩-resp-≈ {φ = φ} (⟺ g-η ○ ⟨⟩-cong₂ eq refl) bφ)
  (λ (c , q , φq) → from (⊩-∃ π₁ {φ}) (c , ⟨ a ∘ cover c , q ⟩ , project₁ , φq))

------------------------------------------------------------------------
-- The cut formula, on a pair c = (L, U) of predicates

module _ {fr} {Ξ : Ctx} where
  -- q ∈ L, q ∈ U, q < r
  infix 5 _∈L_ _∈U_ _‵<_
  _∈L_ _∈U_ : Tmᶠ Ξ Qᶜ → Tmᶠ Ξ PP → Formula fr Ξ
  q ∈L c = ‵⟨ π₁ ⊚ c , q ⟩ ∈ᶠ PQ.∈ₛ
  q ∈U c = ‵⟨ π₂ ⊚ c , q ⟩ ∈ᶠ PQ.∈ₛ

  _‵<_ : Tmᶠ Ξ Qᶜ → Tmᶠ Ξ Qᶜ → Formula fr Ξ
  q ‵< r = ‵⟨ q , r ⟩ ∈ᶠ ℚo.<ₛ

-- The cut conditions on c = (L, U), with named variables. They elaborate
-- to de Bruijn syntax; the proofs below name the pieces that way.
Cutᶠ : Fmᴴ heyting (∙ ▹ PP)
Cutᶠ = Λᶠ[ c ∶ PP ]
     (∃ᶠ[ q ∶ Qᶜ ] q ∈L c)
  ∧ᶠ (∃ᶠ[ r ∶ Qᶜ ] r ∈U c)
  ∧ᶠ (∀ᶠ[ q ∶ Qᶜ ] (q ∈L c ⇔ᶠ (∃ᶠ[ r ∶ Qᶜ ] q ‵< r ∧ᶠ r ∈L c)))
  ∧ᶠ (∀ᶠ[ r ∶ Qᶜ ] (r ∈U c ⇔ᶠ (∃ᶠ[ q ∶ Qᶜ ] q ‵< r ∧ᶠ q ∈U c)))
  ∧ᶠ (∀ᶠ[ q ∶ Qᶜ ] ¬ᶠ (q ∈L c ∧ᶠ q ∈U c))
  ∧ᶠ (∀ᶠ[ q ∶ Qᶜ ] ∀ᶠ[ r ∶ Qᶜ ] (q ‵< r ⇒ᶠ q ∈L c ∨ᶠ r ∈U c))

-- The pieces of Cutᶠ the proofs below work with, over the context
-- (c , q) or (c , q , r); var n is the variable at level n.
private
  module Pieces where
    c : Var 0
    c = var 0
    q : Var 1
    q = var 1
    r : Var 2
    r = var 2

    Fm₁ : Set _
    Fm₁ = Fmᴴ heyting (∙ ▹ PP ▹ Qᶜ)

    -- q ∈ L, q ∈ U, ∃ r > q. r ∈ L, ∃ r < q. r ∈ U.
    Lᶠ Uᶠ ExLᶠ ExUᶠ : Fm₁
    Lᶠ   = q ∈L c
    Uᶠ   = q ∈U c
    ExLᶠ = ∃ᶠ[ r ∶ Qᶜ ] q ‵< r ∧ᶠ r ∈L c
    ExUᶠ = ∃ᶠ[ r ∶ Qᶜ ] r ‵< q ∧ᶠ r ∈U c

    -- q < r, q ∈ L ∨ r ∈ U, and q < r ⇒ q ∈ L ∨ r ∈ U.
    Ltᶠ LUᶠ LocAtᶠ : Fmᴴ heyting (∙ ▹ PP ▹ Qᶜ ▹ Qᶜ)
    Ltᶠ    = q ‵< r
    LUᶠ    = q ∈L c ∨ᶠ r ∈U c
    LocAtᶠ = Ltᶠ ⇒ᶠ LUᶠ
  open Pieces using (Fm₁; Lᶠ; Uᶠ; ExLᶠ; ExUᶠ; Ltᶠ; LUᶠ; LocAtᶠ)

Cutₛ : Sub PP
Cutₛ = ⟦ Cutᶠ ⟧ᶠ

------------------------------------------------------------------------
-- Forcing the cut formula is being a cut

private
  module Fields (c : Γ ⇒ PP) where
    -- The environments (c ∘ g , q) and (c ∘ g , q , r).
    ε : Δ ⇒ Γ → Δ ⇒ Qᶜ → Env Δ (∙ ▹ PP ▹ Qᶜ)
    ε g q = (tt , c ∘ g) , q

    ε₂ : Δ ⇒ Γ → Δ ⇒ Qᶜ → Δ ⇒ Qᶜ → Env Δ (∙ ▹ PP ▹ Qᶜ ▹ Qᶜ)
    ε₂ g q r = ε g q , r

    re : ∀ {Δ Δ′} (g : Δ ⇒ Γ) (j : Δ′ ⇒ Δ) (q : Δ ⇒ Qᶜ) → ε g q ∘ᵉ j ≈ᵉ ε (g ∘ j) (q ∘ j)
    re g j q = (tt , assoc) , refl

    -- q ∈ lower c is the atom Lᶠ, definitionally up to ⊩-lower.
    inL : ∀ (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ lower c ⇔ ε g q ⊨ Lᶠ
    inL = ⊩-lower c

    inU : ∀ (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ upper c ⇔ ε g q ⊨ Uᶠ
    inU = ⊩-upper c

    exL : ∀ (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ε g q ⊨ ExLᶠ ⇔
          (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (q ∘ cover d ℚo.< r × ⟨ g ∘ cover d , r ⟩ ⊩ lower c))
    exL g q = mk⇔
      (λ (d ▸ (r , lt , m)) → d , r , lt , from (inL (g ∘ cover d) r) (∋-resp (refl⟩∘⟨ assoc) refl m))
      (λ (d , r , lt , m) → d ▸ (r , lt , ∋-resp (refl⟩∘⟨ sym-assoc) refl (to (inL (g ∘ cover d) r) m)))

    exU : ∀ (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ε g q ⊨ ExUᶠ ⇔
          (Σ[ d ∈ Cover Δ ] Σ[ r ∈ Γ′ d ⇒ Qᶜ ] (r ℚo.< q ∘ cover d × ⟨ g ∘ cover d , r ⟩ ⊩ upper c))
    exU g q = mk⇔
      (λ (d ▸ (r , lt , m)) → d , r , lt , from (inU (g ∘ cover d) r) (∋-resp (refl⟩∘⟨ assoc) refl m))
      (λ (d , r , lt , m) → d ▸ (r , lt , ∋-resp (refl⟩∘⟨ sym-assoc) refl (to (inU (g ∘ cover d) r) m)))

    -- A ⇔ at every stage is an internal ⇔.
    iff : ∀ (φ ψ : Fm₁) {a b} {A : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ Qᶜ → Set a} {B : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ Qᶜ → Set b} →
          (∀ {Δ} (g : Δ ⇒ Γ) q → ε g q ⊨ φ ⇔ A g q) → (∀ {Δ} (g : Δ ⇒ Γ) q → ε g q ⊨ ψ ⇔ B g q) →
          (tt , c) ⊨ ∀ᶠ Qᶜ ((φ ⇒ᶠ ψ) ∧ᶠ (ψ ⇒ᶠ φ)) ⇔ (∀ {Δ} (g : Δ ⇒ Γ) q → A g q ⇔ B g q)
    iff φ ψ {A = A} {B} eφ eψ = mk⇔ fwd bwd
      where
      fwd : (tt , c) ⊨ ∀ᶠ Qᶜ ((φ ⇒ᶠ ψ) ∧ᶠ (ψ ⇒ᶠ φ)) → ∀ {Δ} (g : Δ ⇒ Γ) q → A g q ⇔ B g q
      fwd h g q = let (φψ , ψφ) = h g q in
        mk⇔ (λ a → to (eψ g q) (⊨-⇒-now φ ψ φψ (from (eφ g q) a)))
            (λ b → to (eφ g q) (⊨-⇒-now ψ φ ψφ (from (eψ g q) b)))
      bwd : (∀ {Δ} (g : Δ ⇒ Γ) q → A g q ⇔ B g q) → (tt , c) ⊨ ∀ᶠ Qᶜ ((φ ⇒ᶠ ψ) ∧ᶠ (ψ ⇒ᶠ φ))
      bwd h g q = (λ j x → ⊨-resp ψ (≈ᵉ-sym (re g j q)) (from (eψ _ _) (to (h (g ∘ j) (q ∘ j)) (to (eφ _ _) (⊨-resp φ (re g j q) x)))))
                , (λ j x → ⊨-resp φ (≈ᵉ-sym (re g j q)) (from (eφ _ _) (from (h (g ∘ j) (q ∘ j)) (to (eψ _ _) (⊨-resp ψ (re g j q) x)))))

    inhL : (tt , c) ⊨ ∃ᶠ Qᶜ Lᶠ ⇔ (Σ[ d ∈ Cover Γ ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ cover d , q ⟩ ⊩ lower c)
    inhL = mk⇔ (λ (d ▸ (q , m)) → d , q , from (inL _ _) m) (λ (d , q , m) → d ▸ (q , to (inL _ _) m))

    inhU : (tt , c) ⊨ ∃ᶠ Qᶜ Uᶠ ⇔ (Σ[ d ∈ Cover Γ ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ cover d , q ⟩ ⊩ upper c)
    inhU = mk⇔ (λ (d ▸ (q , m)) → d , q , from (inU _ _) m) (λ (d , q , m) → d ▸ (q , to (inU _ _) m))

    rndL : (tt , c) ⊨ ∀ᶠ Qᶜ ((Lᶠ ⇒ᶠ ExLᶠ) ∧ᶠ (ExLᶠ ⇒ᶠ Lᶠ)) ⇔ _
    rndL = iff Lᶠ ExLᶠ (λ g q → ⇔-sym (inL g q)) exL

    rndU : (tt , c) ⊨ ∀ᶠ Qᶜ ((Uᶠ ⇒ᶠ ExUᶠ) ∧ᶠ (ExUᶠ ⇒ᶠ Uᶠ)) ⇔ _
    rndU = iff Uᶠ ExUᶠ (λ g q → ⇔-sym (inU g q)) exU

    Disjoint : Set _
    Disjoint = ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ lower c → ⟨ g , q ⟩ ⊩ upper c → IsInitial Δ

    disj : (tt , c) ⊨ ∀ᶠ Qᶜ (¬ᶠ (Lᶠ ∧ᶠ Uᶠ)) ⇔ Disjoint
    disj = mk⇔ fwd bwd
      where
      fwd : (tt , c) ⊨ ∀ᶠ Qᶜ (¬ᶠ (Lᶠ ∧ᶠ Uᶠ)) → Disjoint
      fwd h g q l u = ⊨-⇒-now (Lᶠ ∧ᶠ Uᶠ) ⊥ᶠ (h g q) (to (inL g q) l , to (inU g q) u)
      bwd : Disjoint → (tt , c) ⊨ ∀ᶠ Qᶜ (¬ᶠ (Lᶠ ∧ᶠ Uᶠ))
      bwd dj g q j (l , u) = dj (g ∘ j) (q ∘ j) (from (inL _ _) (⊨-resp Lᶠ (re g j q) l))
                                                (from (inU _ _) (⊨-resp Uᶠ (re g j q) u))

    -- q ∈ L ∨ r ∈ U, as IsCut states it
    LocAt : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ Qᶜ → Δ ⇒ Qᶜ → Set _
    LocAt {Δ} g q r = Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ lower c × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ upper c)

    lu : ∀ (g : Δ ⇒ Γ) (q r : Δ ⇒ Qᶜ) → ε₂ g q r ⊨ LUᶠ ⇔ LocAt g q r
    lu g q r = mk⇔
      (λ (b , l , u) → b , from (inL _ _) (∋-resp (refl⟩∘⟨ assoc) refl l)
                         , from (inU _ _) (∋-resp (refl⟩∘⟨ assoc) refl u))
      (λ (b , l , u) → b , ∋-resp (refl⟩∘⟨ sym-assoc) refl (to (inL _ _) l)
                         , ∋-resp (refl⟩∘⟨ sym-assoc) refl (to (inU _ _) u))

    Located : Set _
    Located = ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q ℚo.< r → LocAt g q r

    loc : (tt , c) ⊨ ∀ᶠ Qᶜ (∀ᶠ Qᶜ LocAtᶠ) ⇔ Located
    loc = mk⇔ fwd bwd
      where
      fwd : (tt , c) ⊨ ∀ᶠ Qᶜ (∀ᶠ Qᶜ LocAtᶠ) → Located
      fwd h g {q} {r} lt = to (lu g q r) (⊨-⇒-now Ltᶠ LUᶠ (⊨-∀-now LocAtᶠ (h g q) r) lt)
      bwd : Located → (tt , c) ⊨ ∀ᶠ Qᶜ (∀ᶠ Qᶜ LocAtᶠ)
      bwd lc g q k r j lt = ⊨-resp LUᶠ (((tt , (sym-assoc ○ sym-assoc)) , refl) , refl)
                              (from (lu _ _ _) (lc (g ∘ (k ∘ j)) lt))

cut-⇔ : ∀ (c : Γ ⇒ PP) → c ⊩ Cutₛ ⇔ S.IsCut isRationals (lower c) (upper c)
cut-⇔ c = mk⇔ to′ from′ ⇔-∘ sound Cutᶠ (tt , c)
  where
  open Fields c

  to′ : (tt , c) ⊨ Cutᶠ → S.IsCut isRationals (lower c) (upper c)
  to′ (i₁ , i₂ , r₁ , r₂ , d , l) = record
    { inhabitedL = to inhL i₁
    ; inhabitedU = to inhU i₂
    ; roundedL   = λ {Δ} → to rndL r₁ {Δ}
    ; roundedU   = λ {Δ} → to rndU r₂ {Δ}
    ; disjoint   = λ {Δ} → to disj d {Δ}
    ; located    = λ {Δ} → to loc l {Δ}
    }

  from′ : S.IsCut isRationals (lower c) (upper c) → (tt , c) ⊨ Cutᶠ
  from′ ic = from inhL IC.inhabitedL , from inhU IC.inhabitedU
           , from rndL (λ {Δ} → IC.roundedL {Δ}) , from rndU (λ {Δ} → IC.roundedU {Δ})
           , from disj (λ {Δ} → IC.disjoint {Δ}) , from loc (λ {Δ} → IC.located {Δ})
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
