{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Forcing-level preservation of Heyting formulas along a Heyting functor.
------------------------------------------------------------------------

open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.Cartesian.Bundle using (CartesianCategory)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Object.Terminal using (module Terminal)
open import Categories.Functor using (Functor)
open import Categories.Functor.Cartesian using (CartesianF)
open import Categories.Morphism using (_≅_; module Iso)
import Categories.Morphism.Reasoning as MR

open import Categories.Internal.Subobject.Heyting as HSub using ()
open import Categories.Object.Algebra.Pilot.Heyting.Syntax
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
open import Categories.Internal.Subobject.Heyting as HSub using ()

open Equivalence using (to; from)

open import Categories.Object.Algebra.Pilot.Heyting.HeytingFunctor
import Categories.Object.Algebra.Pilot.Heyting.Functorial.Terms as Terms

module Categories.Object.Algebra.Pilot.Heyting.Functorial.Forcing
  {o ℓ e o′ ℓ′ e′ : Level}
  (C : CoherentCategory o ℓ e)
  (D : CoherentCategory o′ ℓ′ e′)
  (HF : CoherentF C D) where

  private
    module C   = CoherentCategory C
    module D   = CoherentCategory D
    module PC  = BinaryProducts C.products
    module PD  = BinaryProducts D.products
    module TC  = Terminal C.terminal
    module TD  = Terminal D.terminal
    module HF  = CoherentF HF
    module MC  = Core C.regular C.extensive
    module MD  = Core D.regular D.extensive
    module DC  = MR D.U

  open Category D.U using (Obj; _⇒_; _≈_; _∘_; id; assoc; sym-assoc; identityˡ; identityʳ; module HomReasoning)
  open HomReasoning
  open DC

  open Terms C D HF

  ----------------------------------------------------------------------
  -- Quantifier preservation across commuting squares with iso legs

  private
    cancel-to : ∀ {A B Z} (e : _≅_ D.U A B) {g h : Z ⇒ B} →
                _≅_.to e ∘ g ≈ _≅_.to e ∘ h → g ≈ h
    cancel-to e {g} {h} eq =
      ⟺ identityˡ
      ○ (⟺ (Iso.isoʳ (_≅_.iso e)) ⟩∘⟨refl)
      ○ assoc
      ○ (refl⟩∘⟨ eq)
      ○ sym-assoc
      ○ (Iso.isoʳ (_≅_.iso e) ⟩∘⟨refl)
      ○ identityˡ

  ----------------------------------------------------------------------
  -- Forcing preservation for all Heyting formulas (directly on _⊩_,
  -- avoiding pullback-along-pow-iso subobject reindexing in the IH)

  open HFm using () renaming (rel to relₕ)

  Lift⊩ : ∀ {s fr} → MC.Ev fr → MD.Ev fr → (S : MC.Struct s) {n : ℕ} → HFm s fr n → Set _
  Lift⊩ evC evD S {n} φ = ∀ {Γ} (a : Γ ⇒ MD.⟦ MD.Xs (HF.F₀ (MC.Carrier S)) n ⟧ᶜ) →
    a MD.⊩ MD.subᴴ (liftStruct S) evD φ
    ⇔ (_≅_.to (ctx-iso (MC.Carrier S) n) ∘ a) MD.⊩ HF.mapSub (MC.subᴴ S evC φ)

  ∧-core : ∀ {W W′} (p : W′ ⇒ HF.F₀ W) {A B : MC.Sub W} {A′ B′ : MD.Sub W′} →
    (∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ A′ ⇔ (p ∘ a) MD.⊩ HF.mapSub A) →
    (∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ B′ ⇔ (p ∘ a) MD.⊩ HF.mapSub B) →
    ∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ (A′ MD.∧ₛ B′) ⇔ (p ∘ a) MD.⊩ HF.mapSub (A MC.∧ₛ B)
  ∧-core p {A} {B} {A′} {B′} ih₁ ih₂ a =
    let FA = HF.mapSub A
        FB = HF.mapSub B
    in mk⇔
      (λ h →
        let (h₁ , h₂) = to (MD.⊩-∧ {φ = A′} {B′}) h
        in MD.⊩-≅ {φ = FA MD.∧ₛ FB} {HF.mapSub (A MC.∧ₛ B)}
             (MD.≅ₛ-sym {x = HF.mapSub (A MC.∧ₛ B)} {FA MD.∧ₛ FB} (HF.mapSub-∧ A B))
             (from (MD.⊩-∧ {φ = FA} {FB}) (to (ih₁ a) h₁ , to (ih₂ a) h₂)))
      (λ h →
        let (h₁ , h₂) = to (MD.⊩-∧ {φ = FA} {FB})
                          (MD.⊩-≅ {φ = HF.mapSub (A MC.∧ₛ B)} {FA MD.∧ₛ FB} (HF.mapSub-∧ A B) h)
        in from (MD.⊩-∧ {φ = A′} {B′}) (from (ih₁ a) h₁ , from (ih₂ a) h₂))


  ⊩-lift-∧ : ∀ {s fr} {evC : MC.Ev fr} {evD : MD.Ev fr} (S : MC.Struct s) {n} (φ ψ : HFm s fr n) → Lift⊩ evC evD S φ → Lift⊩ evC evD S ψ → Lift⊩ evC evD S (φ ∧ₕ ψ)
  ⊩-lift-∧ S {n} φ ψ ih₁ ih₂ = ∧-core (_≅_.to (ctx-iso (MC.Carrier S) n)) ih₁ ih₂

  ∨-core : ∀ {W W′} (p : W′ ⇒ HF.F₀ W) {A B : MC.Sub W} {A′ B′ : MD.Sub W′} →
    (∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ A′ ⇔ (p ∘ a) MD.⊩ HF.mapSub A) →
    (∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ B′ ⇔ (p ∘ a) MD.⊩ HF.mapSub B) →
    ∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ (A′ MD.∨ₛ B′) ⇔ (p ∘ a) MD.⊩ HF.mapSub (A MC.∨ₛ B)
  ∨-core p {A} {B} {A′} {B′} ih₁ ih₂ a =
    let FA = HF.mapSub A
        FB = HF.mapSub B
    in mk⇔
      (λ h →
        let (c , l , r) = to (MD.⊩-∨ {φ = A′} {B′}) h
        in MD.⊩-≅ {φ = FA MD.∨ₛ FB} {HF.mapSub (A MC.∨ₛ B)}
             (MD.≅ₛ-sym {x = HF.mapSub (A MC.∨ₛ B)} {FA MD.∨ₛ FB} (HF.mapSub-∨ A B))
             (from (MD.⊩-∨ {φ = FA} {FB})
               (c , MD.⊩-resp-≈ sym-assoc (to (ih₁ _) l)
                  , MD.⊩-resp-≈ sym-assoc (to (ih₂ _) r))))
      (λ h →
        let (c , l , r) = to (MD.⊩-∨ {φ = FA} {FB})
                            (MD.⊩-≅ {φ = HF.mapSub (A MC.∨ₛ B)} {FA MD.∨ₛ FB} (HF.mapSub-∨ A B) h)
        in from (MD.⊩-∨ {φ = A′} {B′})
             (c , from (ih₁ _) (MD.⊩-resp-≈ assoc l)
                , from (ih₂ _) (MD.⊩-resp-≈ assoc r)))


  ⊩-lift-∨ : ∀ {s fr} {evC : MC.Ev fr} {evD : MD.Ev fr} (S : MC.Struct s) {n} (φ ψ : HFm s fr n) → Lift⊩ evC evD S φ → Lift⊩ evC evD S ψ → Lift⊩ evC evD S (φ ∨ₕ ψ)
  ⊩-lift-∨ S {n} φ ψ ih₁ ih₂ = ∨-core (_≅_.to (ctx-iso (MC.Carrier S) n)) ih₁ ih₂

  ⊩-lift-∃ : ∀ {s fr} {evC : MC.Ev fr} {evD : MD.Ev fr} (S : MC.Struct s) {n} (φ : HFm s fr (suc n)) → Lift⊩ evC evD S φ → Lift⊩ evC evD S (∃ₕ φ)
  ⊩-lift-∃ {evC = evC} {evD = evD} S {n} φ ih₁ a =
    let X  = MC.Carrier S
        e₁ = ctx-iso X (suc n)
        e₂ = ctx-iso X n
        sq = ctx-wk X n
        A  = MC.subᴴ S evC φ
        A′ = MD.subᴴ (liftStruct S) evD φ
        FA = HF.mapSub A
    in mk⇔
      (λ h →
        let (c , b′ , eq , b′φ) = to (MD.⊩-∃ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′}) h
        in MD.⊩-≅ {φ = MD.∃ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA} {HF.mapSub (MC.∃ₛ (MC.wk {X = X} (MC.Xs X n)) A)}
             (MD.≅ₛ-sym {x = HF.mapSub (MC.∃ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {MD.∃ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
               (HF.mapSub-∃ (MC.wk {X = X} (MC.Xs X n)) A))
             (from (MD.⊩-∃ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA})
               (c , _≅_.to e₁ ∘ b′
                  , (pullˡ sq ○ pullʳ eq ○ sym-assoc)
                  , to (ih₁ b′) b′φ)))
      (λ h →
        let (c , b , eq , bφ) = to (MD.⊩-∃ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA})
                                  (MD.⊩-≅ {φ = HF.mapSub (MC.∃ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {MD.∃ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
                                    (HF.mapSub-∃ (MC.wk {X = X} (MC.Xs X n)) A) h)
            b′ = _≅_.from e₁ ∘ b
            to-b′ : _≅_.to e₁ ∘ b′ ≈ b
            to-b′ = pullˡ (Iso.isoˡ (_≅_.iso e₁)) ○ identityˡ
            f′-eq = cancel-to e₂ (pullˡ (⟺ sq) ○ pullʳ to-b′ ○ eq ○ assoc)
        in from (MD.⊩-∃ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′})
             (c , b′ , f′-eq , from (ih₁ b′) (MD.⊩-resp-≈ (⟺ to-b′) bφ)))

  ≐-core : ∀ {W X W′} (p : W′ ⇒ HF.F₀ W) (u v : W C.⇒ X) (u′ v′ : W′ ⇒ HF.F₀ X) →
           u′ ≈ HF.F₁ u ∘ p → v′ ≈ HF.F₁ v ∘ p →
           ∀ {Γ} (a : Γ ⇒ W′) →
           a MD.⊩ (PD.⟨ u′ , v′ ⟩ MD.^* MD.Eqₛ (HF.F₀ X))
           ⇔ (p ∘ a) MD.⊩ HF.mapSub (PC.⟨ u , v ⟩ MC.^* MC.Eqₛ X)
  ≐-core {X = X} p u v u′ v′ hu hv a =
    let iso = _≅_.from (HF.×-iso X X)
        st  = PC.⟨ u , v ⟩
        st′ = PD.⟨ u′ , v′ ⟩
        eq : st′ ≈ (iso ∘ HF.F₁ st) ∘ p
        eq = begin
          PD.⟨ u′ , v′ ⟩
            ≈⟨ PD.⟨⟩-cong₂ hu hv ⟩
          PD.⟨ HF.F₁ u ∘ p , HF.F₁ v ∘ p ⟩
            ≈˘⟨ PD.⟨⟩∘ ⟩
          PD.⟨ HF.F₁ u , HF.F₁ v ⟩ ∘ p
            ≈˘⟨ HF.F-resp-⟨⟩ u v ⟩∘⟨refl ⟩
          (iso ∘ HF.F₁ st) ∘ p ∎
    in mk⇔
      (λ h →
        MD.⊩-≅ {φ = HF.F₁ st MD.^* HF.mapSub (MC.Eqₛ X)} {HF.mapSub (st MC.^* MC.Eqₛ X)}
          (MD.≅ₛ-sym {x = HF.mapSub (st MC.^* MC.Eqₛ X)} {HF.F₁ st MD.^* HF.mapSub (MC.Eqₛ X)}
            (HF.mapSub-^* st (MC.Eqₛ X)))
          (from (MD.⊩-^* (HF.F₁ st) {HF.mapSub (MC.Eqₛ X)})
            (MD.⊩-≅ {φ = iso MD.^* MD.Eqₛ (HF.F₀ X)} {HF.mapSub (MC.Eqₛ X)}
              (MD.≅ₛ-sym {x = HF.mapSub (MC.Eqₛ X)} {iso MD.^* MD.Eqₛ (HF.F₀ X)} HF.mapSub-Eq)
              (from (MD.⊩-^* iso {MD.Eqₛ (HF.F₀ X)})
                (MD.⊩-resp-≈ {φ = MD.Eqₛ (HF.F₀ X)} ((eq ⟩∘⟨refl) ○ assoc ○ assoc)
                  (to (MD.⊩-^* st′ {MD.Eqₛ (HF.F₀ X)}) h))))))
      (λ h →
        from (MD.⊩-^* st′ {MD.Eqₛ (HF.F₀ X)})
          (MD.⊩-resp-≈ {φ = MD.Eqₛ (HF.F₀ X)} (sym-assoc ○ sym-assoc ○ (⟺ eq ⟩∘⟨refl))
            (to (MD.⊩-^* iso {MD.Eqₛ (HF.F₀ X)})
              (MD.⊩-≅ {φ = HF.mapSub (MC.Eqₛ X)} {iso MD.^* MD.Eqₛ (HF.F₀ X)} HF.mapSub-Eq
                (to (MD.⊩-^* (HF.F₁ st) {HF.mapSub (MC.Eqₛ X)})
                  (MD.⊩-≅ {φ = HF.mapSub (st MC.^* MC.Eqₛ X)} {HF.F₁ st MD.^* HF.mapSub (MC.Eqₛ X)}
                    (HF.mapSub-^* st (MC.Eqₛ X)) h))))))


  ⊩-lift-≐ : ∀ {s fr} {evC : MC.Ev fr} {evD : MD.Ev fr} (S : MC.Struct s) {n} (s′ t : HTerm s n) → Lift⊩ evC evD S (_≐ₕ_ {fr = fr} s′ t)
  ⊩-lift-≐ S {n} s t =
    ≐-core (_≅_.to (ctx-iso (MC.Carrier S) n))
      MC.⟦ MC.termᶠ S s ⟧ᵗ MC.⟦ MC.termᶠ S t ⟧ᵗ
      MD.⟦ MD.termᶠ (liftStruct S) s ⟧ᵗ MD.⟦ MD.termᶠ (liftStruct S) t ⟧ᵗ
      (term-lift S s) (term-lift S t)

  rel-core : ∀ {W Y W′ Z} (p : W′ ⇒ HF.F₀ W) (q : Z ⇒ HF.F₀ Y) (g : W C.⇒ Y) (g′ : W′ ⇒ Z)
             (R : MC.Sub Y) → q ∘ g′ ≈ HF.F₁ g ∘ p →
             ∀ {Γ} (a : Γ ⇒ W′) →
             a MD.⊩ (g′ MD.^* (q MD.^* HF.mapSub R)) ⇔ (p ∘ a) MD.⊩ HF.mapSub (g MC.^* R)
  rel-core p q g g′ R eq a =
    let FR = HF.mapSub R
    in mk⇔
      (λ h →
        MD.⊩-≅ {φ = HF.F₁ g MD.^* FR} {HF.mapSub (g MC.^* R)}
          (MD.≅ₛ-sym {x = HF.mapSub (g MC.^* R)} {HF.F₁ g MD.^* FR} (HF.mapSub-^* g R))
          (from (MD.⊩-^* (HF.F₁ g) {FR})
            (MD.⊩-resp-≈ {φ = FR} (sym-assoc ○ (eq ⟩∘⟨refl) ○ assoc)
              (to (MD.⊩-^* q {FR}) (to (MD.⊩-^* g′ {q MD.^* FR}) h)))))
      (λ h →
        from (MD.⊩-^* g′ {q MD.^* FR})
          (from (MD.⊩-^* q {FR})
            (MD.⊩-resp-≈ {φ = FR} (sym-assoc ○ (⟺ eq ⟩∘⟨refl) ○ assoc)
              (to (MD.⊩-^* (HF.F₁ g) {FR})
                (MD.⊩-≅ {φ = HF.mapSub (g MC.^* R)} {HF.F₁ g MD.^* FR} (HF.mapSub-^* g R) h)))))



  rel-eq : ∀ {s} (S : MC.Struct s) {n k} (ts : Vec (HTerm s n) k) →
           _≅_.to (pow-iso (MC.Carrier S) k) ∘ MD.⟦ MD.tupleᵗ (MD.termsᶠ (liftStruct S) ts) ⟧ᵗ
             ≈ HF.F₁ MC.⟦ MC.tupleᵗ (MC.termsᶠ S ts) ⟧ᵗ ∘ _≅_.to (ctx-iso (MC.Carrier S) n)
  rel-eq S {n} {k} ts = begin
    q ∘ MD.⟦ MD.tupleᵗ (MD.termsᶠ (liftStruct S) ts) ⟧ᵗ
      ≈⟨ refl⟩∘⟨ MD.tupleᵗ-⟨⟩ (MD.termsᶠ (liftStruct S) ts) MD.idᵉ ⟩
    q ∘ MD.tuple xsD
      ≈⟨ refl⟩∘⟨ (MD.tuple-cong (terms-lift S ts) ○ ⟺ (tuple-∘ (Vec.map HF.F₁ xsC) p)) ⟩
    q ∘ (MD.tuple (Vec.map HF.F₁ xsC) ∘ p)
      ≈⟨ sym-assoc ○ (pow-to-tuple xsC ⟩∘⟨refl) ⟩
    HF.F₁ (MC.tuple xsC) ∘ p
      ≈˘⟨ HF.F-resp-≈ (MC.tupleᵗ-⟨⟩ (MC.termsᶠ S ts) MC.idᵉ) ⟩∘⟨refl ⟩
    HF.F₁ MC.⟦ MC.tupleᵗ (MC.termsᶠ S ts) ⟧ᵗ ∘ p ∎
    where
      X   = MC.Carrier S
      p   = _≅_.to (ctx-iso X n)
      q   = _≅_.to (pow-iso X k)
      xsC = MC.⟨⟩ᵗˢ (MC.termsᶠ S ts) MC.idᵉ
      xsD = MD.⟨⟩ᵗˢ (MD.termsᶠ (liftStruct S) ts) MD.idᵉ

  ⊩-lift-rel : ∀ {s fr} {evC : MC.Ev fr} {evD : MD.Ev fr} (S : MC.Struct s) {n} (r : Rel s) (ts : Vec (HTerm s n) (relArity s r)) → Lift⊩ evC evD S (relₕ {fr = fr} r ts)
  ⊩-lift-rel {s} S {n} r ts =
    rel-core (_≅_.to (ctx-iso (MC.Carrier S) n)) (_≅_.to (pow-iso (MC.Carrier S) (relArity s r)))
      MC.⟦ MC.tupleᵗ (MC.termsᶠ S ts) ⟧ᵗ MD.⟦ MD.tupleᵗ (MD.termsᶠ (liftStruct S) ts) ⟧ᵗ
      (MC.Struct.rel S r) (rel-eq S ts)


  ----------------------------------------------------------------------
  -- The Heyting connectives: ⇒ and ∀ need the extra preservation.

  module Hey {hC : HSub.HeytingSubobjects C.regular C.extensive}
             {hD : HSub.HeytingSubobjects D.regular D.extensive}
             (ext′ : HeytingExt HF hC hD) where
    private
      module HC  = HSub.HeytingSubobjects-Properties C.regular C.extensive hC
      module HD  = HSub.HeytingSubobjects-Properties D.regular D.extensive hD
      module SC  = HSub.HeytingSubobjects hC
      module SD  = HSub.HeytingSubobjects hD
      module ext = HeytingExt ext′

    ⇒-core : ∀ {W W′} (p : W′ ⇒ HF.F₀ W) {A B : MC.Sub W} {A′ B′ : MD.Sub W′} →
      (∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ A′ ⇔ (p ∘ a) MD.⊩ HF.mapSub A) →
      (∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ B′ ⇔ (p ∘ a) MD.⊩ HF.mapSub B) →
      ∀ {Γ} (a : Γ ⇒ W′) → a MD.⊩ (A′ HD.⇨ₛ B′) ⇔ (p ∘ a) MD.⊩ HF.mapSub (A HC.⇨ₛ B)
    ⇒-core p {A} {B} {A′} {B′} ih₁ ih₂ a =
      let FA = HF.mapSub A
          FB = HF.mapSub B
      in mk⇔
        (λ h →
          MD.⊩-≅ {φ = FA HD.⇨ₛ FB} {HF.mapSub (A HC.⇨ₛ B)}
            (MD.≅ₛ-sym {x = HF.mapSub (A HC.⇨ₛ B)} {FA HD.⇨ₛ FB} (ext.mapSub-⇨ A B))
            (from (HD.⊩-⇨ {φ = FA} {FB}) λ k x →
              MD.⊩-resp-≈ sym-assoc
                (to (ih₂ (a ∘ k))
                  (to (HD.⊩-⇨ {φ = A′} {B′}) h k
                    (from (ih₁ (a ∘ k)) (MD.⊩-resp-≈ assoc x))))))
        (λ h →
          from (HD.⊩-⇨ {φ = A′} {B′}) λ k x →
            from (ih₂ (a ∘ k))
              (MD.⊩-resp-≈ assoc
                (to (HD.⊩-⇨ {φ = FA} {FB})
                  (MD.⊩-≅ {φ = HF.mapSub (A HC.⇨ₛ B)} {FA HD.⇨ₛ FB} (ext.mapSub-⇨ A B) h) k
                  (MD.⊩-resp-≈ sym-assoc (to (ih₁ (a ∘ k)) x)))))


    ⊩-lift-⇒ : ∀ {s} (S : MC.Struct s) {n} (φ ψ : HFm s hey n) → Lift⊩ (MC.heyᵉ hC) (MD.heyᵉ hD) S φ → Lift⊩ (MC.heyᵉ hC) (MD.heyᵉ hD) S ψ → Lift⊩ (MC.heyᵉ hC) (MD.heyᵉ hD) S (φ ⇒ₕ ψ)
    ⊩-lift-⇒ S {n} φ ψ ih₁ ih₂ = ⇒-core (_≅_.to (ctx-iso (MC.Carrier S) n)) ih₁ ih₂


    ⊩-lift-∀ : ∀ {s} (S : MC.Struct s) {n} (φ : HFm s hey (suc n)) → Lift⊩ (MC.heyᵉ hC) (MD.heyᵉ hD) S φ → Lift⊩ (MC.heyᵉ hC) (MD.heyᵉ hD) S (∀ₕ φ)
    ⊩-lift-∀ S {n} φ ih₁ a =
      let X  = MC.Carrier S
          e₁ = ctx-iso X (suc n)
          e₂ = ctx-iso X n
          sq = ctx-wk X n
          A  = MC.subᴴ S (MC.heyᵉ hC) φ
          A′ = MD.subᴴ (liftStruct S) (MD.heyᵉ hD) φ
          FA = HF.mapSub A
      in mk⇔
        (λ h →
          MD.⊩-≅ {φ = SD.∀ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA} {HF.mapSub (SC.∀ₛ (MC.wk {X = X} (MC.Xs X n)) A)}
            (MD.≅ₛ-sym {x = HF.mapSub (SC.∀ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {SD.∀ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
              (ext.mapSub-∀ (MC.wk {X = X} (MC.Xs X n)) A))
            (from (HD.⊩-∀ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA}) λ g b eq →
              let b′ = _≅_.from e₁ ∘ b
                  to-b′ : _≅_.to e₁ ∘ b′ ≈ b
                  to-b′ = pullˡ (Iso.isoˡ (_≅_.iso e₁)) ○ identityˡ
                  f′-eq = cancel-to e₂ (pullˡ (⟺ sq) ○ pullʳ to-b′ ○ eq ○ assoc)
              in MD.⊩-resp-≈ to-b′ (to (ih₁ b′)
                   (to (HD.⊩-∀ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′}) h g b′ f′-eq))))
        (λ h →
          from (HD.⊩-∀ (MD.wk (MD.Xs (HF.F₀ X) n)) {A′}) λ g b′ eq →
            from (ih₁ b′)
              (to (HD.⊩-∀ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) {FA})
                (MD.⊩-≅ {φ = HF.mapSub (SC.∀ₛ (MC.wk {X = X} (MC.Xs X n)) A)} {SD.∀ₛ (HF.F₁ (MC.wk {X = X} (MC.Xs X n))) FA}
                  (ext.mapSub-∀ (MC.wk {X = X} (MC.Xs X n)) A) h)
                g (_≅_.to e₁ ∘ b′)
                (pullˡ sq ○ pullʳ eq ○ sym-assoc)))



  ----------------------------------------------------------------------
  -- Forcing preservation for every formula of the fragment

  ⊩-lift : ∀ {s fr} {evC : MC.Ev fr} {evD : MD.Ev fr} → FEv HF evC evD →
           ∀ (S : MC.Struct s) {n} (φ : HFm s fr n) → Lift⊩ evC evD S φ
  ⊩-lift fe S ⊤ₕ a = mk⇔
    (λ _ → MD.⊩-≅ {φ = MD.⊤ₛ} {HF.mapSub MC.⊤ₛ} (MD.≅ₛ-sym {x = HF.mapSub MC.⊤ₛ} {MD.⊤ₛ} HF.mapSub-⊤) MD.⊩-⊤)
    (λ _ → MD.⊩-⊤)
  ⊩-lift fe S ⊥ₕ a = mk⇔
    (λ h → MD.⊩-≅ {φ = MD.⊥ₛ} {HF.mapSub MC.⊥ₛ} (MD.≅ₛ-sym {x = HF.mapSub MC.⊥ₛ} {MD.⊥ₛ} HF.mapSub-⊥)
             (MD.⊩-initial (to MD.⊩-⊥ h)))
    (λ h → from MD.⊩-⊥ (to MD.⊩-⊥ (MD.⊩-≅ {φ = HF.mapSub MC.⊥ₛ} {MD.⊥ₛ} HF.mapSub-⊥ h)))
  ⊩-lift {evC = eC} {evD = eD} fe S (φ ∧ₕ ψ) = ⊩-lift-∧ {evC = eC} {evD = eD} S φ ψ (⊩-lift fe S φ) (⊩-lift fe S ψ)
  ⊩-lift {evC = eC} {evD = eD} fe S (φ ∨ₕ ψ) = ⊩-lift-∨ {evC = eC} {evD = eD} S φ ψ (⊩-lift fe S φ) (⊩-lift fe S ψ)
  ⊩-lift {evC = eC} {evD = eD} fe S (∃ₕ φ) = ⊩-lift-∃ {evC = eC} {evD = eD} S φ (⊩-lift fe S φ)
  ⊩-lift {evC = eC} {evD = eD} fe S (s ≐ₕ t) = ⊩-lift-≐ {evC = eC} {evD = eD} S s t
  ⊩-lift {evC = eC} {evD = eD} fe S (relₕ r ts) = ⊩-lift-rel {evC = eC} {evD = eD} S r ts
  ⊩-lift (heyᶠ ext) S (φ ⇒ₕ ψ) = Hey.⊩-lift-⇒ ext S φ ψ (⊩-lift (heyᶠ ext) S φ) (⊩-lift (heyᶠ ext) S ψ)
  ⊩-lift (heyᶠ ext) S (∀ₕ φ) = Hey.⊩-lift-∀ ext S φ (⊩-lift (heyᶠ ext) S φ)
