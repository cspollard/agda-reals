{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Categorical and Kripke–Joyal semantics of Heyting theories in any
-- regular, extensive category with Heyting subobjects.
--
-- Finite powers X ^ n are special-cased at arities 0, 1, 2:
--   X ^ 0 = ⊤,  X ^ 1 = X,  X ^ 2 = X × X,  X ^ (3 + n) = X × X ^ (2 + n)
-- so unary/binary operations and binary relations match X ⇒ X,
-- X × X ⇒ X, and Sub (X × X) definitionally.
--
-- Provides:
--   * Struct, evalₑ, eval, subobject semantics ⟦_⟧ₕ
--   * Kripke–Joyal forcing _⊨ₕ_ and soundness theorem soundₕ
--   * Model, Model⇒, category Models T, and forgetful functor forget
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

open import Level using (Level; _⊔_) renaming (zero to 0ℓ)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Functor using (Functor)
import Categories.Morphism.Reasoning as MR

open import Categories.Internal.Logic regular extensive public
open import Categories.Object.Algebra.Pilot.Heyting.Syntax hiding (rel)
open HFm using () renaming (rel to relₕ)

cartesian : Cartesian
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open Category 𝒞 hiding (op)
open HomReasoning
open MR 𝒞
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; project₁; project₂; ⟨⟩-cong₂; ⟨⟩∘; ⁂∘⟨⟩; ⁂∘⁂; g-η)
  renaming (_×_ to _×ᶜ_; η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique; !-unique₂)
open BinaryCover using (e₁; e₂)
open HeytingSubobjects heyting public using (∀ₛ)
open HeytingSubobjects-Properties heyting public using (_⇨ₛ_; ⊩-∀; ⊩-⇨; ∀-cong; ^*-⇨)

private
  variable
    Γ Δ X Y : Obj

------------------------------------------------------------------------
-- Special-cased finite powers: X ^ 0 = ⊤, X ^ 1 = X, X ^ 2 = X ×ᶜ X

infixr 8 _^_

_^_ : Obj → ℕ → Obj
X ^ zero        = ⊤
X ^ suc zero    = X
X ^ suc (suc n) = X ×ᶜ (X ^ suc n)

tuple : ∀ {Γ X n} → Vec (Γ ⇒ X) n → Γ ⇒ (X ^ n)
tuple []           = !
tuple (x ∷ [])     = x
tuple (x ∷ y ∷ xs) = ⟨ x , tuple (y ∷ xs) ⟩

proj : ∀ {X n} → Fin n → (X ^ n) ⇒ X
proj {n = suc zero}    zero    = id
proj {n = suc (suc _)} zero    = π₁
proj {n = suc (suc _)} (suc i) = proj i ∘ π₂

infixl 9 _∘ᵥ_
_∘ᵥ_ : ∀ {Δ Γ X n} → Vec (Γ ⇒ X) n → Δ ⇒ Γ → Vec (Δ ⇒ X) n
[]       ∘ᵥ _ = []
(x ∷ xs) ∘ᵥ g = (x ∘ g) ∷ (xs ∘ᵥ g)

projs : ∀ {X} (n : ℕ) → Vec ((X ^ n) ⇒ X) n
projs zero          = []
projs (suc zero)    = id ∷ []
projs (suc (suc n)) = π₁ ∷ (projs (suc n) ∘ᵥ π₂)

infix 4 _≈ᵥ_
_≈ᵥ_ : ∀ {Γ X n} → Vec (Γ ⇒ X) n → Vec (Γ ⇒ X) n → Set e
[]       ≈ᵥ []       = 𝟙
(x ∷ xs) ≈ᵥ (y ∷ ys) = (x ≈ y) × (xs ≈ᵥ ys)

≈ᵥ-refl : ∀ {Γ X n} {xs : Vec (Γ ⇒ X) n} → xs ≈ᵥ xs
≈ᵥ-refl {xs = []}     = tt
≈ᵥ-refl {xs = _ ∷ _}  = Equiv.refl , ≈ᵥ-refl

≈ᵥ-sym : ∀ {Γ X n} {xs ys : Vec (Γ ⇒ X) n} → xs ≈ᵥ ys → ys ≈ᵥ xs
≈ᵥ-sym {xs = []}     {[]}     _       = tt
≈ᵥ-sym {xs = _ ∷ _}  {_ ∷ _}  (p , q) = Equiv.sym p , ≈ᵥ-sym q

≈ᵥ-trans : ∀ {Γ X n} {xs ys zs : Vec (Γ ⇒ X) n} → xs ≈ᵥ ys → ys ≈ᵥ zs → xs ≈ᵥ zs
≈ᵥ-trans {xs = []}    {[]}    {[]}    _       _         = tt
≈ᵥ-trans {xs = _ ∷ _} {_ ∷ _} {_ ∷ _} (p , q) (p′ , q′) = Equiv.trans p p′ , ≈ᵥ-trans q q′

lookup-≈ᵥ : ∀ {Γ X n} {xs ys : Vec (Γ ⇒ X) n} → xs ≈ᵥ ys → (i : Fin n) →
            lookup xs i ≈ lookup ys i
lookup-≈ᵥ {xs = _ ∷ _} {_ ∷ _} (p , _) zero    = p
lookup-≈ᵥ {xs = _ ∷ _} {_ ∷ _} (_ , q) (suc i) = lookup-≈ᵥ q i

lookup-∘ᵥ : ∀ {Δ Γ X n} (xs : Vec (Γ ⇒ X) n) (g : Δ ⇒ Γ) (i : Fin n) →
            lookup (xs ∘ᵥ g) i ≈ lookup xs i ∘ g
lookup-∘ᵥ (_ ∷ _)  g zero    = Equiv.refl
lookup-∘ᵥ (_ ∷ xs) g (suc i) = lookup-∘ᵥ xs g i

∘ᵥ-assoc : ∀ {Δ′ Δ Γ X n} (xs : Vec (Γ ⇒ X) n) (g : Δ ⇒ Γ) (h : Δ′ ⇒ Δ) →
           (xs ∘ᵥ g) ∘ᵥ h ≈ᵥ xs ∘ᵥ (g ∘ h)
∘ᵥ-assoc []       _ _ = tt
∘ᵥ-assoc (_ ∷ xs) g h = assoc , ∘ᵥ-assoc xs g h

∘ᵥ-congʳ : ∀ {Δ Γ X n} (xs : Vec (Γ ⇒ X) n) {g h : Δ ⇒ Γ} → g ≈ h →
           xs ∘ᵥ g ≈ᵥ xs ∘ᵥ h
∘ᵥ-congʳ []       _   = tt
∘ᵥ-congʳ (_ ∷ xs) eq  = (refl⟩∘⟨ eq) , ∘ᵥ-congʳ xs eq

∘ᵥ-congˡ : ∀ {Δ Γ X n} {xs ys : Vec (Γ ⇒ X) n} (g : Δ ⇒ Γ) → xs ≈ᵥ ys →
           xs ∘ᵥ g ≈ᵥ ys ∘ᵥ g
∘ᵥ-congˡ {xs = []}    {[]}    _ _       = tt
∘ᵥ-congˡ {xs = _ ∷ _} {_ ∷ _} g (p , q) = (p ⟩∘⟨refl) , ∘ᵥ-congˡ g q

tuple-cong : ∀ {Γ X n} {xs ys : Vec (Γ ⇒ X) n} → xs ≈ᵥ ys → tuple xs ≈ tuple ys
tuple-cong {xs = []}        {[]}        _       = Equiv.refl
tuple-cong {xs = _ ∷ []}    {_ ∷ []}    (p , _) = p
tuple-cong {xs = _ ∷ _ ∷ _} {_ ∷ _ ∷ _} (p , q) = ⟨⟩-cong₂ p (tuple-cong q)

tuple-∘ : ∀ {Δ Γ X n} (env : Vec (Γ ⇒ X) n) (g : Δ ⇒ Γ) →
          tuple env ∘ g ≈ tuple (env ∘ᵥ g)
tuple-∘ []           _ = !-unique₂
tuple-∘ (_ ∷ [])     _ = Equiv.refl
tuple-∘ (_ ∷ y ∷ xs) g = ⟨⟩∘ ○ ⟨⟩-cong₂ Equiv.refl (tuple-∘ (y ∷ xs) g)

projs-tuple : ∀ {Γ X n} (env : Vec (Γ ⇒ X) n) → (projs n ∘ᵥ tuple env) ≈ᵥ env
projs-tuple []           = tt
projs-tuple (_ ∷ [])     = identityˡ , tt
projs-tuple (_ ∷ y ∷ xs) =
  project₁
  , ≈ᵥ-trans (∘ᵥ-assoc (projs _) π₂ _)
      (≈ᵥ-trans (∘ᵥ-congʳ (projs _) project₂) (projs-tuple (y ∷ xs)))

tuple-cons : ∀ {Γ X n} (x : Γ ⇒ X) (xs : Vec (Γ ⇒ X) (suc n)) →
             tuple (x ∷ xs) ≈ ⟨ x , tuple xs ⟩
tuple-cons _ (_ ∷ _) = Equiv.refl

tuple-projs : ∀ {X} (n : ℕ) → tuple (projs {X} n) ≈ id
tuple-projs zero          = !-unique₂
tuple-projs (suc zero)    = Equiv.refl
tuple-projs (suc (suc n)) =
  tuple-cons π₁ (projs (suc n) ∘ᵥ π₂)
  ○ ⟨⟩-cong₂ Equiv.refl
      (⟺ (tuple-∘ (projs (suc n)) π₂) ○ (tuple-projs (suc n) ⟩∘⟨refl) ○ identityˡ)
  ○ ⟨⟩-η

------------------------------------------------------------------------
-- Context extension / projection for quantifiers (binding index 0)

drop₀ : ∀ {X} (n : ℕ) → (X ^ suc n) ⇒ (X ^ n)
drop₀ zero    = !
drop₀ (suc _) = π₂

head₀ : ∀ {X} (n : ℕ) → (X ^ suc n) ⇒ X
head₀ zero    = id
head₀ (suc _) = π₁

cons₀ : ∀ {Γ X} (n : ℕ) → Γ ⇒ X → Γ ⇒ (X ^ n) → Γ ⇒ (X ^ suc n)
cons₀ zero    b _ = b
cons₀ (suc _) b a = ⟨ b , a ⟩

drop₀-cons₀ : ∀ {Γ X} (n : ℕ) {b : Γ ⇒ X} {a : Γ ⇒ (X ^ n)} →
              drop₀ n ∘ cons₀ n b a ≈ a
drop₀-cons₀ zero    = !-unique₂
drop₀-cons₀ (suc _) = project₂

head₀-cons₀ : ∀ {Γ X} (n : ℕ) {b : Γ ⇒ X} {a : Γ ⇒ (X ^ n)} →
              head₀ n ∘ cons₀ n b a ≈ b
head₀-cons₀ zero    = identityˡ
head₀-cons₀ (suc _) = project₁

cons₀-η : ∀ {Γ X} (n : ℕ) {c : Γ ⇒ (X ^ suc n)} →
          cons₀ n (head₀ n ∘ c) (drop₀ n ∘ c) ≈ c
cons₀-η zero    = identityˡ
cons₀-η (suc _) = g-η

cons₀-cong : ∀ {Γ X} (n : ℕ) {b b′ : Γ ⇒ X} {a a′ : Γ ⇒ (X ^ n)} →
             b ≈ b′ → a ≈ a′ → cons₀ n b a ≈ cons₀ n b′ a′
cons₀-cong zero    p _ = p
cons₀-cong (suc _) p q = ⟨⟩-cong₂ p q

drop₀-tuple : ∀ {Γ X n} (b : Γ ⇒ X) (env : Vec (Γ ⇒ X) n) →
              drop₀ n ∘ tuple (b ∷ env) ≈ tuple env
drop₀-tuple _ []      = !-unique₂
drop₀-tuple _ (_ ∷ _) = project₂

cons₀-split : ∀ {Δ Γ X} (n : ℕ) (env : Vec (Γ ⇒ X) n) (k : Δ ⇒ Γ)
              (b : Δ ⇒ (X ^ suc n)) →
              drop₀ n ∘ b ≈ tuple env ∘ k →
              b ≈ tuple ((head₀ n ∘ b) ∷ (env ∘ᵥ k))
cons₀-split zero    []       k b _  = ⟺ identityˡ
cons₀-split (suc _) (x ∷ xs) k b eq =
  ⟺ g-η ○ ⟨⟩-cong₂ Equiv.refl (eq ○ tuple-∘ (x ∷ xs) k)

------------------------------------------------------------------------
-- Functorial action on finite powers

_^₁_ : ∀ {X Y} → X ⇒ Y → (n : ℕ) → (X ^ n) ⇒ (Y ^ n)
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

^₁-tuple : ∀ {Γ X Y n} (f : X ⇒ Y) (env : Vec (Γ ⇒ X) n) →
           (f ^₁ n) ∘ tuple env ≈ tuple (Vec.map (f ∘_) env)
^₁-tuple f []           = identityˡ
^₁-tuple f (_ ∷ [])     = Equiv.refl
^₁-tuple f (_ ∷ y ∷ xs) = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ Equiv.refl (^₁-tuple f (y ∷ xs))

------------------------------------------------------------------------
-- Structures and term evaluation

record Struct (sig : HSignature) : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier : Obj
    op      : (o : Op sig) → (Carrier ^ opArity sig o) ⇒ Carrier
    rel     : (r : Rel sig) → Sub (Carrier ^ relArity sig r)

open Struct public using (Carrier; op)

mutual
  evalₑ : ∀ {sig} (S : Struct sig) {n Γ} →
          HTerm sig n → Vec (Γ ⇒ Carrier S) n → Γ ⇒ Carrier S
  evalₑ S (var i)    env = lookup env i
  evalₑ S (app o ts) env = op S o ∘ tuple (evalₑs S ts env)

  evalₑs : ∀ {sig} (S : Struct sig) {n k Γ} →
           Vec (HTerm sig n) k → Vec (Γ ⇒ Carrier S) n → Vec (Γ ⇒ Carrier S) k
  evalₑs S []       env = []
  evalₑs S (t ∷ ts) env = evalₑ S t env ∷ evalₑs S ts env

eval : ∀ {sig} (S : Struct sig) {n} → HTerm sig n → (Carrier S ^ n) ⇒ Carrier S
eval S {n} t = evalₑ S t (projs n)

evals : ∀ {sig} (S : Struct sig) {n k} →
        Vec (HTerm sig n) k → Vec ((Carrier S ^ n) ⇒ Carrier S) k
evals S {n} ts = evalₑs S ts (projs n)

mutual
  evalₑ-cong : ∀ {sig} (S : Struct sig) {n Γ} (t : HTerm sig n)
               {env₁ env₂ : Vec (Γ ⇒ Carrier S) n} →
               env₁ ≈ᵥ env₂ → evalₑ S t env₁ ≈ evalₑ S t env₂
  evalₑ-cong S (var i)    h = lookup-≈ᵥ h i
  evalₑ-cong S (app o ts) h = refl⟩∘⟨ tuple-cong (evalₑs-cong S ts h)

  evalₑs-cong : ∀ {sig} (S : Struct sig) {n k Γ} (ts : Vec (HTerm sig n) k)
                {env₁ env₂ : Vec (Γ ⇒ Carrier S) n} →
                env₁ ≈ᵥ env₂ → evalₑs S ts env₁ ≈ᵥ evalₑs S ts env₂
  evalₑs-cong S []       h = tt
  evalₑs-cong S (t ∷ ts) h = evalₑ-cong S t h , evalₑs-cong S ts h

mutual
  evalₑ-nat : ∀ {sig} (S : Struct sig) {n Δ Γ} (t : HTerm sig n)
              (env : Vec (Γ ⇒ Carrier S) n) (g : Δ ⇒ Γ) →
              evalₑ S t env ∘ g ≈ evalₑ S t (env ∘ᵥ g)
  evalₑ-nat S (var i)    env g = ⟺ (lookup-∘ᵥ env g i)
  evalₑ-nat S (app o ts) env g =
    pullʳ (tuple-∘ (evalₑs S ts env) g)
    ○ refl⟩∘⟨ tuple-cong (evalₑs-nat S ts env g)

  evalₑs-nat : ∀ {sig} (S : Struct sig) {n k Δ Γ} (ts : Vec (HTerm sig n) k)
               (env : Vec (Γ ⇒ Carrier S) n) (g : Δ ⇒ Γ) →
               (evalₑs S ts env ∘ᵥ g) ≈ᵥ evalₑs S ts (env ∘ᵥ g)
  evalₑs-nat S []       env g = tt
  evalₑs-nat S (t ∷ ts) env g = evalₑ-nat S t env g , evalₑs-nat S ts env g

eval-tuple : ∀ {sig} (S : Struct sig) {n Γ} (t : HTerm sig n)
             (env : Vec (Γ ⇒ Carrier S) n) →
             eval S t ∘ tuple env ≈ evalₑ S t env
eval-tuple S t env =
  evalₑ-nat S t (projs _) (tuple env)
  ○ evalₑ-cong S t (projs-tuple env)

evals-tuple : ∀ {sig} (S : Struct sig) {n k Γ} (ts : Vec (HTerm sig n) k)
              (env : Vec (Γ ⇒ Carrier S) n) →
              (evals S ts ∘ᵥ tuple env) ≈ᵥ evalₑs S ts env
evals-tuple S ts env =
  ≈ᵥ-trans (evalₑs-nat S ts (projs _) (tuple env))
           (evalₑs-cong S ts (projs-tuple env))

------------------------------------------------------------------------
-- Subobject semantics of Heyting formulas

⟦_⟧ₕ : ∀ {sig n} → HFm sig n → (S : Struct sig) → Sub (Carrier S ^ n)
⟦ ⊤ₕ ⟧ₕ         S = ⊤ₛ
⟦ ⊥ₕ ⟧ₕ         S = ⊥ₛ
⟦ φ ∧ₕ ψ ⟧ₕ     S = ⟦ φ ⟧ₕ S ∧ₛ ⟦ ψ ⟧ₕ S
⟦ φ ∨ₕ ψ ⟧ₕ     S = ⟦ φ ⟧ₕ S ∨ₛ ⟦ ψ ⟧ₕ S
⟦ φ ⇒ₕ ψ ⟧ₕ     S = ⟦ φ ⟧ₕ S ⇨ₛ ⟦ ψ ⟧ₕ S
⟦_⟧ₕ {n = n} (∃ₕ φ) S = ∃ₛ (drop₀ n) (⟦ φ ⟧ₕ S)
⟦_⟧ₕ {n = n} (∀ₕ φ) S = ∀ₛ (drop₀ n) (⟦ φ ⟧ₕ S)
⟦ s ≐ₕ t ⟧ₕ     S = ⟨ eval S s , eval S t ⟩ ^* Eqₛ (Carrier S)
⟦ relₕ r ts ⟧ₕ  S = tuple (evals S ts) ^* Struct.rel S r

------------------------------------------------------------------------
-- Kripke–Joyal forcing and soundness

hlvl : ∀ {sig n} → HFm sig n → Level
hlvl ⊤ₕ         = 0ℓ
hlvl ⊥ₕ         = o ⊔ ℓ ⊔ e
hlvl (φ ∧ₕ ψ)   = hlvl φ ⊔ hlvl ψ
hlvl (φ ∨ₕ ψ)   = o ⊔ ℓ ⊔ e ⊔ hlvl φ ⊔ hlvl ψ
hlvl (φ ⇒ₕ ψ)   = o ⊔ ℓ ⊔ hlvl φ ⊔ hlvl ψ
hlvl (∃ₕ φ)     = o ⊔ ℓ ⊔ e ⊔ hlvl φ
hlvl (∀ₕ φ)     = o ⊔ ℓ ⊔ hlvl φ
hlvl (_ ≐ₕ _)   = e
hlvl (relₕ _ _) = ℓ ⊔ e

infix 3.5 _[_]⊨ₕ_
_[_]⊨ₕ_ : ∀ {sig n Γ} (S : Struct sig) → Vec (Γ ⇒ Carrier S) n → (φ : HFm sig n) → Set (hlvl φ)
S [ env ]⊨ₕ ⊤ₕ           = 𝟙
_[_]⊨ₕ_ {Γ = Γ} S _ ⊥ₕ   = IsInitial Γ
S [ env ]⊨ₕ (φ ∧ₕ ψ)     = (S [ env ]⊨ₕ φ) × (S [ env ]⊨ₕ ψ)
_[_]⊨ₕ_ {Γ = Γ} S env (φ ∨ₕ ψ) =
  Σ[ c ∈ BinaryCover Γ ] ((S [ env ∘ᵥ e₁ c ]⊨ₕ φ) × (S [ env ∘ᵥ e₂ c ]⊨ₕ ψ))
_[_]⊨ₕ_ {Γ = Γ} S env (φ ⇒ₕ ψ) =
  ∀ {Δ} (k : Δ ⇒ Γ) → S [ env ∘ᵥ k ]⊨ₕ φ → S [ env ∘ᵥ k ]⊨ₕ ψ
S [ env ]⊨ₕ (∃ₕ φ) =
  Locally (λ {Δ} k → Σ[ b ∈ Δ ⇒ Carrier S ] (S [ b ∷ (env ∘ᵥ k) ]⊨ₕ φ))
_[_]⊨ₕ_ {Γ = Γ} S env (∀ₕ φ) =
  ∀ {Δ} (k : Δ ⇒ Γ) (b : Δ ⇒ Carrier S) → S [ b ∷ (env ∘ᵥ k) ]⊨ₕ φ
S [ env ]⊨ₕ (s ≐ₕ t)     = evalₑ S s env ≈ evalₑ S t env
S [ env ]⊨ₕ (relₕ r ts)  = tuple (evalₑs S ts env) ⊩ Struct.rel S r

soundₕ : ∀ {sig n Γ} (S : Struct sig) (φ : HFm sig n) (env : Vec (Γ ⇒ Carrier S) n) →
         tuple env ⊩ ⟦ φ ⟧ₕ S ⇔ (S [ env ]⊨ₕ φ)
soundₕ S ⊤ₕ env = mk⇔ (λ _ → tt) (λ _ → ⊩-⊤)
soundₕ S ⊥ₕ env = ⊩-⊥
soundₕ S (φ ∧ₕ ψ) env = mk⇔
  (λ p → let (a , b) = to (⊩-∧ {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S}) p
         in to (soundₕ S φ env) a , to (soundₕ S ψ env) b)
  (λ (a , b) → from (⊩-∧ {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S})
                 (from (soundₕ S φ env) a , from (soundₕ S ψ env) b))
soundₕ S (φ ∨ₕ ψ) env = mk⇔
  (λ p → let (c , l , r) = to (⊩-∨ {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S}) p
         in c , to (soundₕ S φ (env ∘ᵥ e₁ c)) (⊩-resp-≈ (tuple-∘ env (e₁ c)) l)
              , to (soundₕ S ψ (env ∘ᵥ e₂ c)) (⊩-resp-≈ (tuple-∘ env (e₂ c)) r))
  (λ (c , l , r) → from (⊩-∨ {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S})
         (c , ⊩-resp-≈ (⟺ (tuple-∘ env (e₁ c))) (from (soundₕ S φ (env ∘ᵥ e₁ c)) l)
            , ⊩-resp-≈ (⟺ (tuple-∘ env (e₂ c))) (from (soundₕ S ψ (env ∘ᵥ e₂ c)) r)))
soundₕ S (φ ⇒ₕ ψ) env = mk⇔
  (λ p {_} k x → to (soundₕ S ψ (env ∘ᵥ k)) (⊩-resp-≈ (tuple-∘ env k)
     (to (⊩-⇨ {a = tuple env} {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S}) p k
       (⊩-resp-≈ (⟺ (tuple-∘ env k)) (from (soundₕ S φ (env ∘ᵥ k)) x)))))
  (λ h → from (⊩-⇨ {a = tuple env} {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S}) λ {_} k x →
     ⊩-resp-≈ (⟺ (tuple-∘ env k)) (from (soundₕ S ψ (env ∘ᵥ k))
       (h k (to (soundₕ S φ (env ∘ᵥ k)) (⊩-resp-≈ (tuple-∘ env k) x)))))
soundₕ {n = n} {Γ = Γ} S (∃ₕ φ) env = mk⇔
  (λ p → mapᴸ fwd (⊩-∃-elim (drop₀ n) {⟦ φ ⟧ₕ S} p))
  (λ p → ⊩-∃-introᴸ (drop₀ n) {⟦ φ ⟧ₕ S} (mapᴸ bwd p))
  where
  fwd : ∀ {Δ} (k : Δ ⇒ Γ) →
        Σ[ b ∈ Δ ⇒ (Carrier S ^ suc n) ] (drop₀ n ∘ b ≈ tuple env ∘ k × b ⊩ ⟦ φ ⟧ₕ S) →
        Σ[ b ∈ Δ ⇒ Carrier S ] (S [ b ∷ (env ∘ᵥ k) ]⊨ₕ φ)
  fwd k (b , eq , bφ) =
    head₀ n ∘ b
    , to (soundₕ S φ ((head₀ n ∘ b) ∷ (env ∘ᵥ k)))
        (⊩-resp-≈ (cons₀-split n env k b eq) bφ)

  bwd : ∀ {Δ} (k : Δ ⇒ Γ) →
        Σ[ b ∈ Δ ⇒ Carrier S ] (S [ b ∷ (env ∘ᵥ k) ]⊨ₕ φ) →
        Σ[ b ∈ Δ ⇒ (Carrier S ^ suc n) ] (drop₀ n ∘ b ≈ tuple env ∘ k × b ⊩ ⟦ φ ⟧ₕ S)
  bwd k (b , p) =
    tuple (b ∷ (env ∘ᵥ k))
    , (drop₀-tuple b (env ∘ᵥ k) ○ ⟺ (tuple-∘ env k))
    , from (soundₕ S φ (b ∷ (env ∘ᵥ k))) p
soundₕ {n = n} {Γ = Γ} S (∀ₕ φ) env = mk⇔
  (λ p {_} k b → to (soundₕ S φ (b ∷ (env ∘ᵥ k)))
     (to (⊩-∀ {a = tuple env} (drop₀ n) {⟦ φ ⟧ₕ S}) p k
       (tuple (b ∷ (env ∘ᵥ k)))
       (drop₀-tuple b (env ∘ᵥ k) ○ ⟺ (tuple-∘ env k))))
  (λ h → from (⊩-∀ {a = tuple env} (drop₀ n) {⟦ φ ⟧ₕ S}) λ {_} k b eq →
     ⊩-resp-≈ (⟺ (cons₀-split n env k b eq))
       (from (soundₕ S φ ((head₀ n ∘ b) ∷ (env ∘ᵥ k))) (h k (head₀ n ∘ b))))
soundₕ S (s ≐ₕ t) env = mk⇔
  (λ p → to ⊩-Eq (⊩-resp-≈ eq (to (⊩-^* ⟨ eval S s , eval S t ⟩ {Eqₛ _}) p)))
  (λ p → from (⊩-^* ⟨ eval S s , eval S t ⟩ {Eqₛ _}) (⊩-resp-≈ (⟺ eq) (from ⊩-Eq p)))
  where
  eq : ⟨ eval S s , eval S t ⟩ ∘ tuple env ≈ ⟨ evalₑ S s env , evalₑ S t env ⟩
  eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (eval-tuple S s env) (eval-tuple S t env)
soundₕ S (relₕ r ts) env = mk⇔
  (λ p → ⊩-resp-≈ eq (to (⊩-^* (tuple (evals S ts)) {Struct.rel S r}) p))
  (λ p → from (⊩-^* (tuple (evals S ts)) {Struct.rel S r}) (⊩-resp-≈ (⟺ eq) p))
  where
  eq : tuple (evals S ts) ∘ tuple env ≈ tuple (evalₑs S ts env)
  eq = tuple-∘ (evals S ts) (tuple env) ○ tuple-cong (evals-tuple S ts env)

-- Equivalence between subobject entailment and Kripke–Joyal validity.
entails⇒Kripke : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig n) →
                 ⟦ φ ⟧ₕ S ≤ₛ ⟦ ψ ⟧ₕ S →
                 ∀ {Γ} (env : Vec (Γ ⇒ Carrier S) n) → S [ env ]⊨ₕ φ → S [ env ]⊨ₕ ψ
entails⇒Kripke S φ ψ p env h = to (soundₕ S ψ env) (⊩-≤ p (from (soundₕ S φ env) h))

Kripke⇒entails : ∀ {sig n} (S : Struct sig) (φ ψ : HFm sig n) →
                 (∀ {Γ} (env : Vec (Γ ⇒ Carrier S) n) → S [ env ]⊨ₕ φ → S [ env ]⊨ₕ ψ) →
                 ⟦ φ ⟧ₕ S ≤ₛ ⟦ ψ ⟧ₕ S
Kripke⇒entails {n = n} S φ ψ h =
  let ι = ιₛ (⟦ φ ⟧ₕ S)
      env = projs n ∘ᵥ ι
      eq : tuple env ≈ ι
      eq = ⟺ (tuple-∘ (projs n) ι) ○ (tuple-projs n ⟩∘⟨refl) ○ identityˡ
      p : S [ env ]⊨ₕ φ
      p = to (soundₕ S φ env) (⊩-resp-≈ (⟺ eq) (⊩-ι (⟦ φ ⟧ₕ S)))
  in ⊩⇒≤ {φ = ⟦ φ ⟧ₕ S} {⟦ ψ ⟧ₕ S} (⊩-resp-≈ eq (from (soundₕ S ψ env) (h env p)))

------------------------------------------------------------------------
-- Models, homomorphisms, and the category of models

record Model (T : HTheory) : Set (o ⊔ ℓ ⊔ e) where
  field
    struct    : Struct (sig T)
    satisfies : (a : Ax T) → ⟦ ant T a ⟧ₕ struct ≤ₛ ⟦ cons T a ⟧ₕ struct

  open Struct struct public using (Carrier; op)

  satisfiesₖ : (a : Ax T) → ∀ {Γ} (env : Vec (Γ ⇒ Struct.Carrier struct) (ctx T a)) →
               struct [ env ]⊨ₕ ant T a → struct [ env ]⊨ₕ cons T a
  satisfiesₖ a = entails⇒Kripke struct (ant T a) (cons T a) (satisfies a)

  sound-⊢ : ∀ {n} {φ ψ : HFm (sig T) n} → T ⊢ₕ φ ⇒ ψ →
            ⟦ φ ⟧ₕ struct ≤ₛ ⟦ ψ ⟧ₕ struct
  sound-⊢ (ax a) = satisfies a
  sound-⊢ (h-refl {φ = φ}) = ≤ₛ-refl {x = ⟦ φ ⟧ₕ struct}
  sound-⊢ (h-trans {φ = φ} {ψ} {χ} p q) =
    ≤ₛ-trans {i = ⟦ φ ⟧ₕ struct} {⟦ ψ ⟧ₕ struct} {⟦ χ ⟧ₕ struct} (sound-⊢ p) (sound-⊢ q)

open Model public

fromKripke : ∀ {T} (S : Struct (sig T)) →
             ((a : Ax T) → ∀ {Γ} (env : Vec (Γ ⇒ Carrier S) (ctx T a)) →
                S [ env ]⊨ₕ ant T a → S [ env ]⊨ₕ cons T a) →
             Model T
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
      let k = relArity (sig T) r
          Rₘ = Struct.rel (struct M) r
          Rₙ = Struct.rel (struct N) r
          Rₚ = Struct.rel (struct P) r
      in ≤ₛ-trans {i = Rₘ} {(arr g ^₁ k) ^* Rₙ} {((arr f ∘ arr g) ^₁ k) ^* Rₚ}
           (preserves-rel g r)
           (≤ₛ-trans {i = (arr g ^₁ k) ^* Rₙ} {(arr g ^₁ k) ^* ((arr f ^₁ k) ^* Rₚ)} {((arr f ∘ arr g) ^₁ k) ^* Rₚ}
             (^*-mono (arr g ^₁ k) {Rₙ} {(arr f ^₁ k) ^* Rₚ} (preserves-rel f r))
             (≤ₛ-trans {i = (arr g ^₁ k) ^* ((arr f ^₁ k) ^* Rₚ)} {((arr f ^₁ k) ∘ (arr g ^₁ k)) ^* Rₚ} {((arr f ∘ arr g) ^₁ k) ^* Rₚ}
               (≅ₛ⇒≤ₛ (≅ₛ-sym {x = ((arr f ^₁ k) ∘ (arr g ^₁ k)) ^* Rₚ} {(arr g ^₁ k) ^* ((arr f ^₁ k) ^* Rₚ)}
                        (^*-∘ (arr g ^₁ k) (arr f ^₁ k) {Rₚ})))
               (≅ₛ⇒≤ₛ (^*-resp-≈ {S = Rₚ} (⟺ (^₁-∘ k (arr f) (arr g)))))))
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
-- Pullback of structures along signature morphisms and forgetful functor

pullStruct : ∀ {s₁ s₂} → HSignature⇒ s₁ s₂ → Struct s₂ → Struct s₁
pullStruct σ S = record
  { Carrier = Carrier S
  ; op      = λ o → subst (λ k → (Carrier S ^ k) ⇒ Carrier S) (mapOp-arity σ o) (op S (mapOp σ o))
  ; rel     = λ r → subst (λ k → Sub (Carrier S ^ k)) (mapRel-arity σ r) (Struct.rel S (mapRel σ r))
  }

private
  subst-op-tuple : ∀ {Γ X k₁ k₂} (p : k₂ ≡ k₁) (m : (X ^ k₂) ⇒ X) (xs : Vec (Γ ⇒ X) k₁) →
                   subst (λ k → (X ^ k) ⇒ X) p m ∘ tuple xs
                     ≈ m ∘ tuple (subst (Vec (Γ ⇒ X)) (sym p) xs)
  subst-op-tuple refl _ _ = Equiv.refl

  subst-rel-^* : ∀ {Γ X k₁ k₂} (p : k₂ ≡ k₁) (R : Sub (X ^ k₂)) (xs : Vec (Γ ⇒ X) k₁) →
                 tuple xs ^* subst (λ k → Sub (X ^ k)) p R
                   ≅ₛ tuple (subst (Vec (Γ ⇒ X)) (sym p) xs) ^* R
  subst-rel-^* refl _ _ = ≅ₛ-refl

  subst-rel-≤ : ∀ {X Y k₁ k₂} (p : k₂ ≡ k₁) (f : X ⇒ Y)
                {R : Sub (X ^ k₂)} {R′ : Sub (Y ^ k₂)} →
                R ≤ₛ (f ^₁ k₂) ^* R′ →
                subst (λ k → Sub (X ^ k)) p R ≤ₛ (f ^₁ k₁) ^* subst (λ k → Sub (Y ^ k)) p R′
  subst-rel-≤ refl _ h = h

  subst-op-resp : ∀ {X Y k₁ k₂} (p : k₂ ≡ k₁) (f : X ⇒ Y)
                  {m : (X ^ k₂) ⇒ X} {m′ : (Y ^ k₂) ⇒ Y} →
                  f ∘ m ≈ m′ ∘ (f ^₁ k₂) →
                  f ∘ subst (λ k → (X ^ k) ⇒ X) p m ≈ subst (λ k → (Y ^ k) ⇒ Y) p m′ ∘ (f ^₁ k₁)
  subst-op-resp refl _ h = h

  evalₑs-subst : ∀ {sig n k₁ k₂ Γ} (S : Struct sig) (p : k₁ ≡ k₂)
                 (ts : Vec (HTerm sig n) k₁) (env : Vec (Γ ⇒ Carrier S) n) →
                 evalₑs S (subst (Vec (HTerm sig n)) p ts) env
                   ≡ subst (Vec (Γ ⇒ Carrier S)) p (evalₑs S ts env)
  evalₑs-subst _ refl _ _ = refl

mutual
  evalₑ-pull : ∀ {s₁ s₂} (σ : HSignature⇒ s₁ s₂) (S : Struct s₂) {n Γ}
               (t : HTerm s₁ n) (env : Vec (Γ ⇒ Carrier S) n) →
               evalₑ (pullStruct σ S) t env ≈ evalₑ S (mapTerm σ t) env
  evalₑ-pull σ S (var i)    env = Equiv.refl
  evalₑ-pull σ S (app o ts) env =
    subst-op-tuple (mapOp-arity σ o) (op S (mapOp σ o)) (evalₑs (pullStruct σ S) ts env)
    ○ refl⟩∘⟨ tuple-cong (helper (mapOp-arity σ o) (evalₑs-pull σ S ts env))
    ○ subst (λ v → op S (mapOp σ o) ∘ tuple (subst (Vec _) (sym (mapOp-arity σ o)) (evalₑs S (mapTerms σ ts) env))
                   ≈ op S (mapOp σ o) ∘ tuple v)
        (sym (evalₑs-subst S (sym (mapOp-arity σ o)) (mapTerms σ ts) env))
        Equiv.refl
    where
    helper : ∀ {k₁ k₂} (p : k₂ ≡ k₁) {xs ys : Vec _ k₁} → xs ≈ᵥ ys →
             subst (Vec _) (sym p) xs ≈ᵥ subst (Vec _) (sym p) ys
    helper refl h = h

  evalₑs-pull : ∀ {s₁ s₂} (σ : HSignature⇒ s₁ s₂) (S : Struct s₂) {n k Γ}
                (ts : Vec (HTerm s₁ n) k) (env : Vec (Γ ⇒ Carrier S) n) →
                evalₑs (pullStruct σ S) ts env ≈ᵥ evalₑs S (mapTerms σ ts) env
  evalₑs-pull σ S []       env = tt
  evalₑs-pull σ S (t ∷ ts) env = evalₑ-pull σ S t env , evalₑs-pull σ S ts env

∧ₛ-cong : ∀ {S S′ T T′ : Sub X} → S ≅ₛ S′ → T ≅ₛ T′ → (S ∧ₛ T) ≅ₛ (S′ ∧ₛ T′)
∧ₛ-cong {S = S} {S′} {T} {T′} p q = ⊩-ext (mk⇔
  (λ h → let (a , b) = to (⊩-∧ {φ = S} {T}) h
         in from (⊩-∧ {φ = S′} {T′}) (⊩-≅ p a , ⊩-≅ q b))
  (λ h → let (a , b) = to (⊩-∧ {φ = S′} {T′}) h
         in from (⊩-∧ {φ = S} {T}) (⊩-≅ (≅ₛ-sym p) a , ⊩-≅ (≅ₛ-sym q) b)))

∨ₛ-cong : ∀ {S S′ T T′ : Sub X} → S ≅ₛ S′ → T ≅ₛ T′ → (S ∨ₛ T) ≅ₛ (S′ ∨ₛ T′)
∨ₛ-cong {S = S} {S′} {T} {T′} p q = ⊩-ext (mk⇔
  (λ h → let (c , l , r) = to (⊩-∨ {φ = S} {T}) h
         in from (⊩-∨ {φ = S′} {T′}) (c , ⊩-≅ p l , ⊩-≅ q r))
  (λ h → let (c , l , r) = to (⊩-∨ {φ = S′} {T′}) h
         in from (⊩-∨ {φ = S} {T}) (c , ⊩-≅ (≅ₛ-sym p) l , ⊩-≅ (≅ₛ-sym q) r)))

⇨ₛ-cong : ∀ {S S′ T T′ : Sub X} → S ≅ₛ S′ → T ≅ₛ T′ → (S ⇨ₛ T) ≅ₛ (S′ ⇨ₛ T′)
⇨ₛ-cong {S = S} {S′} {T} {T′} p q = ⊩-ext (mk⇔
  (λ h → from (⊩-⇨ {φ = S′} {T′}) λ k x →
     ⊩-≅ q (to (⊩-⇨ {φ = S} {T}) h k (⊩-≅ (≅ₛ-sym p) x)))
  (λ h → from (⊩-⇨ {φ = S} {T}) λ k x →
     ⊩-≅ (≅ₛ-sym q) (to (⊩-⇨ {φ = S′} {T′}) h k (⊩-≅ p x))))

⟦⟧ₕ-pull : ∀ {s₁ s₂} (σ : HSignature⇒ s₁ s₂) (S : Struct s₂) {n} (φ : HFm s₁ n) →
           ⟦ φ ⟧ₕ (pullStruct σ S) ≅ₛ ⟦ mapFm σ φ ⟧ₕ S
⟦⟧ₕ-pull σ S ⊤ₕ         = ≅ₛ-refl
⟦⟧ₕ-pull σ S ⊥ₕ         = ≅ₛ-refl
⟦⟧ₕ-pull σ S (φ ∧ₕ ψ)   = ∧ₛ-cong (⟦⟧ₕ-pull σ S φ) (⟦⟧ₕ-pull σ S ψ)
⟦⟧ₕ-pull σ S (φ ∨ₕ ψ)   = ∨ₛ-cong (⟦⟧ₕ-pull σ S φ) (⟦⟧ₕ-pull σ S ψ)
⟦⟧ₕ-pull σ S (φ ⇒ₕ ψ)   = ⇨ₛ-cong (⟦⟧ₕ-pull σ S φ) (⟦⟧ₕ-pull σ S ψ)
⟦⟧ₕ-pull σ S {n} (∃ₕ φ) = ∃-cong (drop₀ n) (⟦⟧ₕ-pull σ S φ)
⟦⟧ₕ-pull σ S {n} (∀ₕ φ) = ∀-cong (drop₀ n) (⟦⟧ₕ-pull σ S φ)
⟦⟧ₕ-pull σ S (s ≐ₕ t)   =
  ^*-resp-≈ {S = Eqₛ (Carrier S)} (⟨⟩-cong₂ (evalₑ-pull σ S s (projs _)) (evalₑ-pull σ S t (projs _)))
⟦⟧ₕ-pull σ S (relₕ r ts) =
  let R  = Struct.rel S (mapRel σ r)
      v₁ = subst (Vec _) (sym (mapRel-arity σ r)) (evals (pullStruct σ S) ts)
      v₂ = subst (Vec _) (sym (mapRel-arity σ r)) (evals S (mapTerms σ ts))
      v₃ = evals S (subst (Vec _) (sym (mapRel-arity σ r)) (mapTerms σ ts))
  in ≅ₛ-trans {i = tuple (evals (pullStruct σ S) ts) ^* Struct.rel (pullStruct σ S) r} {tuple v₁ ^* R} {tuple v₃ ^* R}
       (subst-rel-^* (mapRel-arity σ r) R (evals (pullStruct σ S) ts))
       (≅ₛ-trans {i = tuple v₁ ^* R} {tuple v₂ ^* R} {tuple v₃ ^* R}
         (^*-resp-≈ {S = R} (tuple-cong (helper (mapRel-arity σ r) (evalₑs-pull σ S ts (projs _)))))
         (subst (λ v → tuple v₂ ^* R ≅ₛ tuple v ^* R)
           (sym (evalₑs-subst S (sym (mapRel-arity σ r)) (mapTerms σ ts) (projs _)))
           (≅ₛ-refl {x = tuple v₂ ^* R})))
  where
  helper : ∀ {k₁ k₂} (p : k₂ ≡ k₁) {xs ys : Vec _ k₁} → xs ≈ᵥ ys →
           subst (Vec _) (sym p) xs ≈ᵥ subst (Vec _) (sym p) ys
  helper refl h = h

forget : ∀ {T₁ T₂} → HTheory⇒ T₁ T₂ → Functor (Models T₂) (Models T₁)
forget {T₁} {T₂} φ = record
  { F₀ = λ M → record
      { struct    = pullStruct (sig⇒ φ) (struct M)
      ; satisfies = λ a →
          let S₁ = pullStruct (sig⇒ φ) (struct M)
              S₂ = struct M
          in ≤ₛ-trans {i = ⟦ ant T₁ a ⟧ₕ S₁} {⟦ mapFm (sig⇒ φ) (ant T₁ a) ⟧ₕ S₂} {⟦ cons T₁ a ⟧ₕ S₁}
               (≅ₛ⇒≤ₛ (⟦⟧ₕ-pull (sig⇒ φ) S₂ (ant T₁ a)))
               (≤ₛ-trans {i = ⟦ mapFm (sig⇒ φ) (ant T₁ a) ⟧ₕ S₂} {⟦ mapFm (sig⇒ φ) (cons T₁ a) ⟧ₕ S₂} {⟦ cons T₁ a ⟧ₕ S₁}
                 (sound-⊢ M (mapAx φ a))
                 (≅ₛ⇒≤ₛ (≅ₛ-sym {x = ⟦ cons T₁ a ⟧ₕ S₁} {⟦ mapFm (sig⇒ φ) (cons T₁ a) ⟧ₕ S₂}
                          (⟦⟧ₕ-pull (sig⇒ φ) S₂ (cons T₁ a)))))
      }
  ; F₁ = λ f → record
      { arr           = arr f
      ; preserves-op  = λ o → subst-op-resp (mapOp-arity φ o) (arr f) (preserves-op f (mapOp φ o))
      ; preserves-rel = λ r → subst-rel-≤ (mapRel-arity φ r) (arr f) (preserves-rel f (mapRel φ r))
      }
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ p → p
  }
