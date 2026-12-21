{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Semantics of Heyting theories in any regular, extensive category
-- with Heyting subobjects, by compilation into the internal language
-- Categories.Internal.Formula.
--
-- A structure S interprets each formula φ : HFm sig n as a formula
-- fmᶠ S φ of the internal language, in the context of n copies of the
-- carrier (Xs (Carrier S) n). Its subobject ⟦ φ ⟧ₕ S, its Kripke–Joyal
-- reading S [ env ]⊨ₕ φ, and the soundness theorem relating them are
-- those of Internal.Formula (⟦_⟧ᶠ, _⊨_, sound): nothing is re-proved.
--
-- Arities of operations and relations use finite powers special-cased
-- at 0, 1, 2 (X ^ 0 = ⊤, X ^ 1 = X, X ^ 2 = X × X), so binary operations
-- and relations are X × X ⇒ X and Sub (X × X) definitionally.
--
-- Provides:
--   * Struct, fmᶠ, ⟦_⟧ₕ, _[_]⊨ₕ_, soundₕ, entails⇔Kripke
--   * Model, Model⇒, the category Models T, fromKripke
--   * semantic theory morphisms T₁ ⇛ T₂ and the forgetful functor forget
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Internal.Subobject.Heyting as HSub using ()

module Categories.Object.Algebra.Pilot.Heyting.Semantics
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (heyting : HSub.HeytingSubobjects regular extensive) where

open import Level using (_⊔_)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; subst; subst₂; cong; cong₂)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Functor using (Functor)
import Categories.Morphism.Reasoning as MR

open import Categories.Internal.Logic regular extensive public
open import Categories.Internal.Formula regular extensive public
  using (Ctx; ∙; _▹_; _∋_; here; there; lookup; Tmᶠ; ⟦_⟧ᶜ; wk; top; Env; _∘ᵉ_; ⟦_⟧ᵉ; idᵉ;
         ⟦_⟧ᵗ; _⟨_⟩ᵗ; ⟨⟩ᵗ-∘; env-∘; _≈ᵉ_; ≈ᵉ-refl; ≈ᵉ-sym; ≈ᵉ-trans; ∘ᵉ-cong; ∘ᵉ-assoc;
         ∘ᵉ-identity; ⟦⟧ᵉ-cong; Formula; Fmᴴ; _∈ᶠ_; _≐_; ⊤ᶠ; ⊥ᶠ; _∧ᶠ_; _∨ᶠ_; ∃ᶠ;
         _⇒ᶠ_; ∀ᶠ; ⟦_⟧ᶠ; _⊨_; sound; ⊨-resp; ρ⟪_⟫; ⟪⟫-holds; ⟦idᵉ∘ᵉ⟧ᵉ)
open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
open HFm using () renaming (rel to relₕ)

cartesian : Cartesian
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Internal.Term cartesian public using (Term; ‵_; ‵!; _⊚_; ‵⟨_,_⟩; ⟦_⟧⟨_⟩)

open Category 𝒞 hiding (op)
open HomReasoning
open MR 𝒞
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⟨⟩-cong₂; ⁂∘⁂)
  renaming (_×_ to _×ᶜ_; η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique₂)
open HeytingSubobjects heyting public using (∀ₛ)
open HeytingSubobjects-Properties heyting public using (_⇨ₛ_; ⊩-∀; ⊩-⇨; ∀-cong)

private
  variable
    Γ Δ X Y : Obj

------------------------------------------------------------------------
-- Special-cased finite powers for arities: X ^ 0 = ⊤, X ^ 1 = X, X ^ 2 = X ×ᶜ X

infixr 8 _^_

_^_ : Obj → ℕ → Obj
X ^ zero        = ⊤
X ^ suc zero    = X
X ^ suc (suc n) = X ×ᶜ (X ^ suc n)

tuple : ∀ {n} → Vec (Γ ⇒ X) n → Γ ⇒ (X ^ n)
tuple []           = !
tuple (x ∷ [])     = x
tuple (x ∷ y ∷ xs) = ⟨ x , tuple (y ∷ xs) ⟩

infix 4 _≈ᵥ_
_≈ᵥ_ : ∀ {n} → Vec (Γ ⇒ X) n → Vec (Γ ⇒ X) n → Set e
[]       ≈ᵥ []       = 𝟙
(x ∷ xs) ≈ᵥ (y ∷ ys) = (x ≈ y) × (xs ≈ᵥ ys)

tuple-cong : ∀ {n} {xs ys : Vec (Γ ⇒ X) n} → xs ≈ᵥ ys → tuple xs ≈ tuple ys
tuple-cong {xs = []}        {[]}        _       = Equiv.refl
tuple-cong {xs = _ ∷ []}    {_ ∷ []}    (p , _) = p
tuple-cong {xs = _ ∷ _ ∷ _} {_ ∷ _ ∷ _} (p , q) = ⟨⟩-cong₂ p (tuple-cong q)

tuple-cons : ∀ {n} (x : Γ ⇒ X) (xs : Vec (Γ ⇒ X) (suc n)) →
             tuple (x ∷ xs) ≈ ⟨ x , tuple xs ⟩
tuple-cons _ (_ ∷ _) = Equiv.refl

-- Functorial action on finite powers.
_^₁_ : X ⇒ Y → (n : ℕ) → (X ^ n) ⇒ (Y ^ n)
f ^₁ zero        = id
f ^₁ suc zero    = f
f ^₁ suc (suc n) = f ⁂ (f ^₁ suc n)

^₁-id : ∀ {X} (n : ℕ) → id {X} ^₁ n ≈ id
^₁-id zero          = Equiv.refl
^₁-id (suc zero)    = Equiv.refl
^₁-id (suc (suc n)) = ⟨⟩-cong₂ identityˡ ((^₁-id (suc n) ⟩∘⟨refl) ○ identityˡ) ○ ⟨⟩-η

^₁-∘ : ∀ {X Y Z} (n : ℕ) (f : Y ⇒ Z) (g : X ⇒ Y) →
       (f ∘ g) ^₁ n ≈ (f ^₁ n) ∘ (g ^₁ n)
^₁-∘ zero          _ _ = ⟺ identityˡ
^₁-∘ (suc zero)    _ _ = Equiv.refl
^₁-∘ (suc (suc n)) f g = ⟨⟩-cong₂ Equiv.refl (^₁-∘ (suc n) f g ⟩∘⟨refl) ○ ⟺ ⁂∘⁂

------------------------------------------------------------------------
-- Contexts of n copies of an object, and Vec environments

Xs : Obj → ℕ → Ctx
Xs X zero    = ∙
Xs X (suc n) = Xs X n ▹ X

-- de Bruijn index i (0 = innermost) as a variable of the context.
varᶠ : ∀ {n} → Fin n → Xs X n ∋ X
varᶠ zero    = here
varᶠ (suc i) = there (varᶠ i)

-- A Vec of elements is an environment: the head is the innermost variable.
toEnv : ∀ {n} → Vec (Δ ⇒ X) n → Env Δ (Xs X n)
toEnv []       = tt
toEnv (x ∷ xs) = toEnv xs , x

fromEnv : ∀ n → Env Δ (Xs X n) → Vec (Δ ⇒ X) n
fromEnv zero    _       = []
fromEnv (suc n) (ρ , x) = x ∷ fromEnv n ρ

toEnv-fromEnv : ∀ n (ρ : Env Δ (Xs X n)) → toEnv (fromEnv n ρ) ≡ ρ
toEnv-fromEnv zero    _       = refl
toEnv-fromEnv (suc n) (ρ , x) = cong (_, x) (toEnv-fromEnv n ρ)

------------------------------------------------------------------------
-- Terms for tuples and operation applications

tupleᵗ : ∀ {Γ k} → Vec (Tmᶠ Γ X) k → Tmᶠ Γ (X ^ k)
tupleᵗ []           = ‵! id
tupleᵗ (t ∷ [])     = t
tupleᵗ (t ∷ u ∷ ts) = ‵⟨ t , tupleᵗ (u ∷ ts) ⟩

-- A nullary operation is a global constant, so 0 is interpreted as
-- zero ∘ !, exactly as in the production records.
opᵗ : ∀ {Γ k} → (X ^ k) ⇒ X → Vec (Tmᶠ Γ X) k → Tmᶠ Γ X
opᵗ f []       = ‵! f
opᵗ f (t ∷ ts) = f ⊚ tupleᵗ (t ∷ ts)

-- Their interpretations.
⟨⟩ᵗˢ : ∀ {Γ k} → Vec (Tmᶠ Γ X) k → Env Δ Γ → Vec (Δ ⇒ X) k
⟨⟩ᵗˢ []       ρ = []
⟨⟩ᵗˢ (t ∷ ts) ρ = t ⟨ ρ ⟩ᵗ ∷ ⟨⟩ᵗˢ ts ρ

tupleᵗ-⟨⟩ : ∀ {Γ k} (ts : Vec (Tmᶠ Γ X) k) (ρ : Env Δ Γ) →
            tupleᵗ ts ⟨ ρ ⟩ᵗ ≈ tuple (⟨⟩ᵗˢ ts ρ)
tupleᵗ-⟨⟩ []           ρ = identityˡ
tupleᵗ-⟨⟩ (t ∷ [])     ρ = Equiv.refl
tupleᵗ-⟨⟩ (t ∷ u ∷ ts) ρ = ⟨⟩-cong₂ Equiv.refl (tupleᵗ-⟨⟩ (u ∷ ts) ρ)

opᵗ-⟨⟩ : ∀ {Γ k} (f : (X ^ k) ⇒ X) (ts : Vec (Tmᶠ Γ X) k) (ρ : Env Δ Γ) →
         opᵗ f ts ⟨ ρ ⟩ᵗ ≈ f ∘ tuple (⟨⟩ᵗˢ ts ρ)
opᵗ-⟨⟩ f []       ρ = Equiv.refl
opᵗ-⟨⟩ f (t ∷ ts) ρ = refl⟩∘⟨ tupleᵗ-⟨⟩ (t ∷ ts) ρ

------------------------------------------------------------------------
-- Structures and compilation into the internal language

record Struct (sig : HSignature) : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier : Obj
    op      : (o : Op sig) → (Carrier ^ opArity sig o) ⇒ Carrier
    rel     : (r : Rel sig) → Sub (Carrier ^ relArity sig r)

open Struct public using (Carrier; op)

module _ {sig : HSignature} (S : Struct sig) where
  mutual
    termᶠ : ∀ {n} → HTerm sig n → Tmᶠ (Xs (Carrier S) n) (Carrier S)
    termᶠ (var i)    = ‵ varᶠ i
    termᶠ (app o ts) = opᵗ (op S o) (termsᶠ ts)

    termsᶠ : ∀ {n k} → Vec (HTerm sig n) k → Vec (Tmᶠ (Xs (Carrier S) n) (Carrier S)) k
    termsᶠ []       = []
    termsᶠ (t ∷ ts) = termᶠ t ∷ termsᶠ ts

  fmᶠ : ∀ {n} → HFm sig n → Fmᴴ heyting (Xs (Carrier S) n)
  fmᶠ ⊤ₕ          = ⊤ᶠ
  fmᶠ ⊥ₕ          = ⊥ᶠ
  fmᶠ (φ ∧ₕ ψ)    = fmᶠ φ ∧ᶠ fmᶠ ψ
  fmᶠ (φ ∨ₕ ψ)    = fmᶠ φ ∨ᶠ fmᶠ ψ
  fmᶠ (φ ⇒ₕ ψ)    = fmᶠ φ ⇒ᶠ fmᶠ ψ
  fmᶠ (∃ₕ φ)      = ∃ᶠ (Carrier S) (fmᶠ φ)
  fmᶠ (∀ₕ φ)      = ∀ᶠ (Carrier S) (fmᶠ φ)
  fmᶠ (s ≐ₕ t)    = termᶠ s ≐ termᶠ t
  fmᶠ (relₕ r ts) = tupleᵗ (termsᶠ ts) ∈ᶠ Struct.rel S r

-- The subobject a formula denotes, and its Kripke–Joyal reading at a
-- Vec of generalised elements (head = de Bruijn index 0).
⟦_⟧ₕ : ∀ {sig n} → HFm sig n → (S : Struct sig) → Sub ⟦ Xs (Carrier S) n ⟧ᶜ
⟦ φ ⟧ₕ S = ⟦ fmᶠ S φ ⟧ᶠ

infix 3.5 _[_]⊨ₕ_
_[_]⊨ₕ_ : ∀ {sig n} (S : Struct sig) → Vec (Δ ⇒ Carrier S) n → (φ : HFm sig n) → Set _
S [ env ]⊨ₕ φ = toEnv env ⊨ fmᶠ S φ

-- Soundness is Internal.Formula's.
soundₕ : ∀ {sig n} (S : Struct sig) (φ : HFm sig n) (env : Vec (Δ ⇒ Carrier S) n) →
         ⟦ toEnv env ⟧ᵉ ⊩ ⟦ φ ⟧ₕ S ⇔ (S [ env ]⊨ₕ φ)
soundₕ S φ env = sound (fmᶠ S φ) (toEnv env)

------------------------------------------------------------------------
-- Entailment of subobjects is Kripke–Joyal entailment

module _ {fr} {Γ : Ctx} where
  entails⇒⊨ : (φ ψ : Formula fr Γ) → ⟦ φ ⟧ᶠ ≤ₛ ⟦ ψ ⟧ᶠ →
              ∀ {Δ} (ρ : Env Δ Γ) → ρ ⊨ φ → ρ ⊨ ψ
  entails⇒⊨ φ ψ p ρ h = to (sound ψ ρ) (⊩-≤ p (from (sound φ ρ) h))

  ⊨⇒entails : (φ ψ : Formula fr Γ) → (∀ {Δ} (ρ : Env Δ Γ) → ρ ⊨ φ → ρ ⊨ ψ) →
              ⟦ φ ⟧ᶠ ≤ₛ ⟦ ψ ⟧ᶠ
  ⊨⇒entails φ ψ h = ⊩⇒≤ {φ = ⟦ φ ⟧ᶠ} {⟦ ψ ⟧ᶠ}
    (⊩-resp-≈ (⟦idᵉ∘ᵉ⟧ᵉ Γ (ιₛ ⟦ φ ⟧ᶠ)) (from (sound ψ ρ⟪ φ ⟫) (h ρ⟪ φ ⟫ holds)))
    where
    holds : ρ⟪ φ ⟫ ⊨ φ
    holds = ⊨-resp φ (∘ᵉ-identity ρ⟪ φ ⟫) (⟪⟫-holds φ id)

Kripke : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig n) → Set _
Kripke S φ ψ = ∀ {Δ} (env : Vec (Δ ⇒ Carrier S) _) → S [ env ]⊨ₕ φ → S [ env ]⊨ₕ ψ

entails⇒Kripke : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig n) →
                 ⟦ φ ⟧ₕ S ≤ₛ ⟦ ψ ⟧ₕ S → Kripke S φ ψ
entails⇒Kripke S φ ψ p env = entails⇒⊨ (fmᶠ S φ) (fmᶠ S ψ) p (toEnv env)

Kripke⇒entails : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig n) →
                 Kripke S φ ψ → ⟦ φ ⟧ₕ S ≤ₛ ⟦ ψ ⟧ₕ S
Kripke⇒entails {n = n} S φ ψ h = ⊨⇒entails (fmᶠ S φ) (fmᶠ S ψ) λ ρ p →
  subst (_⊨ fmᶠ S ψ) (toEnv-fromEnv n ρ)
    (h (fromEnv n ρ) (subst (_⊨ fmᶠ S φ) (sym (toEnv-fromEnv n ρ)) p))

------------------------------------------------------------------------
-- Models, homomorphisms, and the category of models

record Model (T : HTheory) : Set (o ⊔ ℓ ⊔ e) where
  field
    struct    : Struct (sig T)
    satisfies : (a : Ax T) → ⟦ ant T a ⟧ₕ struct ≤ₛ ⟦ cons T a ⟧ₕ struct

  open Struct struct public using (Carrier; op)

  satisfiesₖ : (a : Ax T) → Kripke struct (ant T a) (cons T a)
  satisfiesₖ a = entails⇒Kripke struct (ant T a) (cons T a) (satisfies a)

open Model public

fromKripke : ∀ {T} (S : Struct (sig T)) → ((a : Ax T) → Kripke S (ant T a) (cons T a)) → Model T
fromKripke {T} S h = record
  { struct    = S
  ; satisfies = λ a → Kripke⇒entails S (ant T a) (cons T a) (h a)
  }

record Model⇒ {T : HTheory} (M N : Model T) : Set (ℓ ⊔ e) where
  field
    arr           : Carrier M ⇒ Carrier N
    preserves-op  : ∀ (o : Op (sig T)) →
                    arr ∘ op M o ≈ op N o ∘ (arr ^₁ opArity (sig T) o)
    preserves-rel : ∀ (r : Rel (sig T)) →
                    Struct.rel (struct M) r ≤ₛ (arr ^₁ relArity (sig T) r) ^* Struct.rel (struct N) r

open Model⇒ public

id⇒ : ∀ {T} {M : Model T} → Model⇒ M M
id⇒ {T} {M} = record
  { arr           = id
  ; preserves-op  = λ o → identityˡ ○ ⟺ (refl⟩∘⟨ ^₁-id (opArity (sig T) o) ○ identityʳ)
  ; preserves-rel = λ r →
      let R = Struct.rel (struct M) r
          k = relArity (sig T) r
      in ⊩⇒≤ {φ = R} {(id ^₁ k) ^* R}
           (from (⊩-^* (id ^₁ k) {R})
             (⊩-resp-≈ (⟺ ((^₁-id k ⟩∘⟨refl) ○ identityˡ)) (⊩-ι R)))
  }

_∘⇒_ : ∀ {T} {M N P : Model T} → Model⇒ N P → Model⇒ M N → Model⇒ M P
_∘⇒_ {T} {M} {N} {P} f g = record
  { arr           = arr f ∘ arr g
  ; preserves-op  = λ o →
      pullʳ (preserves-op g o)
      ○ pullˡ (preserves-op f o)
      ○ assoc
      ○ refl⟩∘⟨ ⟺ (^₁-∘ (opArity (sig T) o) (arr f) (arr g))
  ; preserves-rel = λ r →
      let k  = relArity (sig T) r
          Rₘ = Struct.rel (struct M) r
          Rₙ = Struct.rel (struct N) r
          Rₚ = Struct.rel (struct P) r
          fk = arr f ^₁ k
          gk = arr g ^₁ k
      in ⊩⇒≤ {φ = Rₘ} {((arr f ∘ arr g) ^₁ k) ^* Rₚ}
           (from (⊩-^* ((arr f ∘ arr g) ^₁ k) {Rₚ})
             (⊩-resp-≈ (sym-assoc ○ (⟺ (^₁-∘ k (arr f) (arr g)) ⟩∘⟨refl))
               (to (⊩-^* fk {Rₚ})
                 (⊩-≤ (preserves-rel f r)
                   (to (⊩-^* gk {Rₙ}) (⊩-≤ (preserves-rel g r) (⊩-ι Rₘ)))))))
  }

Models : HTheory → Category (o ⊔ ℓ ⊔ e) (ℓ ⊔ e) e
Models T = record
  { Obj       = Model T
  ; _⇒_       = Model⇒
  ; _≈_       = λ f g → arr f ≈ arr g
  ; id        = id⇒
  ; _∘_       = _∘⇒_
  ; assoc     = assoc
  ; sym-assoc = sym-assoc
  ; identityˡ = identityˡ
  ; identityʳ = identityʳ
  ; identity² = identity²
  ; equiv     = record { refl = Equiv.refl ; sym = Equiv.sym ; trans = Equiv.trans }
  ; ∘-resp-≈  = ∘-resp-≈
  }

------------------------------------------------------------------------
-- Pulling structures back along signature morphisms
--
-- Compilation commutes with translation on the nose: the formula of φ
-- in the pulled-back structure *is* the formula of mapFm σ φ.

pullStruct : ∀ {s₁ s₂} → HSignature⇒ s₁ s₂ → Struct s₂ → Struct s₁
pullStruct σ S = record
  { Carrier = Carrier S
  ; op      = λ o → subst (λ k → (Carrier S ^ k) ⇒ Carrier S) (mapOp-arity σ o) (op S (mapOp σ o))
  ; rel     = λ r → subst (λ k → Sub (Carrier S ^ k)) (mapRel-arity σ r) (Struct.rel S (mapRel σ r))
  }

module _ {s₁ s₂} (σ : HSignature⇒ s₁ s₂) (S : Struct s₂) where
  private
    P = pullStruct σ S
    C = Carrier S

    opᵗ-subst : ∀ {Γ k₁ k₂} (p : k₂ ≡ k₁) (m : (C ^ k₂) ⇒ C) (us : Vec (Tmᶠ Γ C) k₁) →
                opᵗ (subst (λ k → (C ^ k) ⇒ C) p m) us ≡ opᵗ m (subst (Vec (Tmᶠ Γ C)) (sym p) us)
    opᵗ-subst refl _ _ = refl

    relᵗ-subst : ∀ {fr Γ k₁ k₂} (p : k₂ ≡ k₁) (R : Sub (C ^ k₂)) (us : Vec (Tmᶠ Γ C) k₁) →
                 _≡_ {A = Formula fr Γ} (tupleᵗ us ∈ᶠ subst (λ k → Sub (C ^ k)) p R)
                                        (tupleᵗ (subst (Vec (Tmᶠ Γ C)) (sym p) us) ∈ᶠ R)
    relᵗ-subst refl _ _ = refl

    termsᶠ-subst : ∀ {n k₁ k₂} (p : k₁ ≡ k₂) (ts : Vec (HTerm s₂ n) k₁) →
                   termsᶠ S (subst (Vec (HTerm s₂ n)) p ts) ≡ subst (Vec _) p (termsᶠ S ts)
    termsᶠ-subst refl _ = refl

  mutual
    termᶠ-pull : ∀ {n} (t : HTerm s₁ n) → termᶠ P t ≡ termᶠ S (mapTerm σ t)
    termᶠ-pull (var i)    = refl
    termᶠ-pull (app o ts) =
      trans (opᵗ-subst p (op S (mapOp σ o)) (termsᶠ P ts))
        (trans (cong (λ us → opᵗ (op S (mapOp σ o)) (subst (Vec _) (sym p) us)) (termsᶠ-pull ts))
               (cong (opᵗ (op S (mapOp σ o))) (sym (termsᶠ-subst (sym p) (mapTerms σ ts)))))
      where p = mapOp-arity σ o

    termsᶠ-pull : ∀ {n k} (ts : Vec (HTerm s₁ n) k) → termsᶠ P ts ≡ termsᶠ S (mapTerms σ ts)
    termsᶠ-pull []       = refl
    termsᶠ-pull (t ∷ ts) = cong₂ _∷_ (termᶠ-pull t) (termsᶠ-pull ts)

  fmᶠ-pull : ∀ {n} (φ : HFm s₁ n) → fmᶠ P φ ≡ fmᶠ S (mapFm σ φ)
  fmᶠ-pull ⊤ₕ          = refl
  fmᶠ-pull ⊥ₕ          = refl
  fmᶠ-pull (φ ∧ₕ ψ)    = cong₂ _∧ᶠ_ (fmᶠ-pull φ) (fmᶠ-pull ψ)
  fmᶠ-pull (φ ∨ₕ ψ)    = cong₂ _∨ᶠ_ (fmᶠ-pull φ) (fmᶠ-pull ψ)
  fmᶠ-pull (φ ⇒ₕ ψ)    = cong₂ _⇒ᶠ_ (fmᶠ-pull φ) (fmᶠ-pull ψ)
  fmᶠ-pull (∃ₕ φ)      = cong (∃ᶠ C) (fmᶠ-pull φ)
  fmᶠ-pull (∀ₕ φ)      = cong (∀ᶠ C) (fmᶠ-pull φ)
  fmᶠ-pull (s ≐ₕ t)    = cong₂ _≐_ (termᶠ-pull s) (termᶠ-pull t)
  fmᶠ-pull (relₕ r ts) =
    trans (relᵗ-subst q R (termsᶠ P ts))
      (trans (cong (λ us → tupleᵗ (subst (Vec _) (sym q) us) ∈ᶠ R) (termsᶠ-pull ts))
             (cong (λ us → tupleᵗ us ∈ᶠ R) (sym (termsᶠ-subst (sym q) (mapTerms σ ts)))))
    where
    q = mapRel-arity σ r
    R = Struct.rel S (mapRel σ r)

  ⟦⟧ₕ-pull : ∀ {n} (φ : HFm s₁ n) → ⟦ φ ⟧ₕ P ≡ ⟦ mapFm σ φ ⟧ₕ S
  ⟦⟧ₕ-pull φ = cong ⟦_⟧ᶠ (fmᶠ-pull φ)

------------------------------------------------------------------------
-- Semantic theory morphisms and the forgetful functor
--
-- A morphism T₁ ⇛ T₂ translates the signature so that every model of T₂
-- (in this category) satisfies the translated axioms of T₁. This is the
-- semantic notion: no proof calculus is fixed, so derived axioms (not
-- just axioms of T₂ restated) are allowed, proved in the internal logic.

infix 4 _⇛_
record _⇛_ (T₁ T₂ : HTheory) : Set (o ⊔ ℓ ⊔ e) where
  field
    sig⇒  : HSignature⇒ (sig T₁) (sig T₂)
    valid : (M : Model T₂) (a : Ax T₁) →
            ⟦ mapFm sig⇒ (ant T₁ a) ⟧ₕ (struct M) ≤ₛ ⟦ mapFm sig⇒ (cons T₁ a) ⟧ₕ (struct M)

open _⇛_ public

-- Build a theory morphism from Kripke–Joyal proofs of the translated axioms.
mk⇛ : ∀ {T₁ T₂} (σ : HSignature⇒ (sig T₁) (sig T₂)) →
      ((M : Model T₂) (a : Ax T₁) →
        Kripke (struct M) (mapFm σ (ant T₁ a)) (mapFm σ (cons T₁ a))) →
      T₁ ⇛ T₂
mk⇛ {T₁} σ h = record
  { sig⇒  = σ
  ; valid = λ M a → Kripke⇒entails (struct M) (mapFm σ (ant T₁ a)) (mapFm σ (cons T₁ a)) (h M a)
  }

forget : ∀ {T₁ T₂} → T₁ ⇛ T₂ → Functor (Models T₂) (Models T₁)
forget {T₁} {T₂} φ = record
  { F₀ = λ M → record
      { struct    = pullStruct (sig⇒ φ) (struct M)
      ; satisfies = λ a → subst₂ _≤ₛ_
          (sym (⟦⟧ₕ-pull (sig⇒ φ) (struct M) (ant T₁ a)))
          (sym (⟦⟧ₕ-pull (sig⇒ φ) (struct M) (cons T₁ a)))
          (valid φ M a)
      }
  ; F₁ = λ f → record
      { arr           = arr f
      ; preserves-op  = λ o → op-resp (mapOp-arity (sig⇒ φ) o) (arr f) (preserves-op f (mapOp (sig⇒ φ) o))
      ; preserves-rel = λ r → rel-resp (mapRel-arity (sig⇒ φ) r) (arr f) (preserves-rel f (mapRel (sig⇒ φ) r))
      }
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ p → p
  }
  where
  op-resp : ∀ {X Y k₁ k₂} (p : k₂ ≡ k₁) (f : X ⇒ Y) {m : (X ^ k₂) ⇒ X} {m′ : (Y ^ k₂) ⇒ Y} →
            f ∘ m ≈ m′ ∘ (f ^₁ k₂) →
            f ∘ subst (λ k → (X ^ k) ⇒ X) p m ≈ subst (λ k → (Y ^ k) ⇒ Y) p m′ ∘ (f ^₁ k₁)
  op-resp refl _ h = h

  rel-resp : ∀ {X Y k₁ k₂} (p : k₂ ≡ k₁) (f : X ⇒ Y) {R : Sub (X ^ k₂)} {R′ : Sub (Y ^ k₂)} →
             R ≤ₛ (f ^₁ k₂) ^* R′ →
             subst (λ k → Sub (X ^ k)) p R ≤ₛ (f ^₁ k₁) ^* subst (λ k → Sub (Y ^ k)) p R′
  rel-resp refl _ h = h
