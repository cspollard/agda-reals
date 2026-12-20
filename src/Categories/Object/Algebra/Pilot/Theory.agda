{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Lean syntactic equational-theory framework in an arbitrary cartesian
-- category. Every theory gets naturality, the Yoneda bridge between
-- elementwise and point-free laws, homomorphisms, the category of
-- models, and forgetful functors along theory morphisms once and for
-- all.
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Theory where

open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Object.Terminal using (module Terminal)
open import Categories.Functor using (Functor)
import Categories.Morphism.Reasoning as MR

------------------------------------------------------------------------
-- Syntax: signatures, terms, equational theories, theory morphisms

record Signature : Set₁ where
  field
    Op    : Set
    arity : Op → ℕ

open Signature public

data Term (sig : Signature) (n : ℕ) : Set where
  var : Fin n → Term sig n
  app : (o : Op sig) → (Fin (arity sig o) → Term sig n) → Term sig n

substT : ∀ {sig m n} → (Fin m → Term sig n) → Term sig m → Term sig n
substT σ (var i)    = σ i
substT σ (app o ts) = app o (λ i → substT σ (ts i))

mapTerm : ∀ {s₁ s₂ n} → ((o : Op s₁) → Term s₂ (arity s₁ o)) → Term s₁ n → Term s₂ n
mapTerm f (var i)    = var i
mapTerm f (app o ts) = substT (λ i → mapTerm f (ts i)) (f o)

record EqTheory : Set₁ where
  field
    sig : Signature
    Ax  : Set
    ctx : Ax → ℕ
    lhs : (a : Ax) → Term sig (ctx a)
    rhs : (a : Ax) → Term sig (ctx a)

open EqTheory public

infix 4 _⊢_≈ₜ_

data _⊢_≈ₜ_ (T : EqTheory) : ∀ {n} → Term (sig T) n → Term (sig T) n → Set where
  ax     : (a : Ax T) {m : ℕ} (σ : Fin (ctx T a) → Term (sig T) m) →
           T ⊢ substT σ (lhs T a) ≈ₜ substT σ (rhs T a)
  trefl  : ∀ {n} {t : Term (sig T) n} → T ⊢ t ≈ₜ t
  tsym   : ∀ {n} {s t : Term (sig T) n} → T ⊢ s ≈ₜ t → T ⊢ t ≈ₜ s
  ttrans : ∀ {n} {r s t : Term (sig T) n} → T ⊢ r ≈ₜ s → T ⊢ s ≈ₜ t → T ⊢ r ≈ₜ t
  tcong  : ∀ {n} (o : Op (sig T)) {ss ts : Fin (arity (sig T) o) → Term (sig T) n} →
           (∀ i → T ⊢ ss i ≈ₜ ts i) → T ⊢ app o ss ≈ₜ app o ts

substT-idₜ : ∀ {T n} (t : Term (sig T) n) → T ⊢ substT var t ≈ₜ t
substT-idₜ (var i)    = trefl
substT-idₜ (app o ts) = tcong o (λ i → substT-idₜ (ts i))

ax₀ : ∀ {T} (a : Ax T) → T ⊢ lhs T a ≈ₜ rhs T a
ax₀ {T} a = ttrans (tsym (substT-idₜ (lhs T a))) (ttrans (ax a var) (substT-idₜ (rhs T a)))

substT-resp-≈ₜ : ∀ {T m n} {σ τ : Fin m → Term (sig T) n} →
                 (∀ i → T ⊢ σ i ≈ₜ τ i) → (t : Term (sig T) m) →
                 T ⊢ substT σ t ≈ₜ substT τ t
substT-resp-≈ₜ h (var i)    = h i
substT-resp-≈ₜ h (app o ts) = tcong o (λ i → substT-resp-≈ₜ h (ts i))

substT-compₜ : ∀ {T k m n} (τ : Fin m → Term (sig T) n) (σ : Fin k → Term (sig T) m)
               (t : Term (sig T) k) →
               T ⊢ substT τ (substT σ t) ≈ₜ substT (λ i → substT τ (σ i)) t
substT-compₜ τ σ (var i)    = trefl
substT-compₜ τ σ (app o ts) = tcong o (λ i → substT-compₜ τ σ (ts i))

record Theory⇒ (T₁ T₂ : EqTheory) : Set where
  field
    mapOp : (o : Op (sig T₁)) → Term (sig T₂) (arity (sig T₁) o)
    mapAx : ∀ (a : Ax T₁) → T₂ ⊢ mapTerm mapOp (lhs T₁ a) ≈ₜ mapTerm mapOp (rhs T₁ a)

open Theory⇒ public

-- Helper for inclusions that send each operation to an operation of the
-- same arity and each axiom to an axiom with syntactically identical terms.
opTerm : ∀ {sig} (o : Op sig) → Term sig (arity sig o)
opTerm o = app o var

------------------------------------------------------------------------
-- Semantics in any cartesian category

module InCartesian {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where
  open MR 𝒞
  open Category 𝒞
  open HomReasoning
  open BinaryProducts (Cartesian.products cartesian)
    using (_×_; ⟨_,_⟩; π₁; π₂; _⁂_; project₁; project₂; ⟨⟩-cong₂; ⟨⟩∘; ⁂∘⟨⟩; ⁂∘⁂)
    renaming (η to ⟨⟩-η)
  open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)

  ----------------------------------------------------------------------
  -- Finite powers

  infixr 8 _^_

  _^_ : Obj → ℕ → Obj
  X ^ zero  = ⊤
  X ^ suc n = X × (X ^ n)

  tuple : ∀ {Γ X n} → (Fin n → Γ ⇒ X) → Γ ⇒ X ^ n
  tuple {n = zero}  _   = !
  tuple {n = suc n} env = ⟨ env zero , tuple (λ i → env (suc i)) ⟩

  proj : ∀ {X n} → Fin n → X ^ n ⇒ X
  proj {n = suc n} zero    = π₁
  proj {n = suc n} (suc i) = proj i ∘ π₂

  tuple-cong : ∀ {Γ X n} {env₁ env₂ : Fin n → Γ ⇒ X} →
               (∀ i → env₁ i ≈ env₂ i) → tuple env₁ ≈ tuple env₂
  tuple-cong {n = zero}  _ = Equiv.refl
  tuple-cong {n = suc n} h = ⟨⟩-cong₂ (h zero) (tuple-cong (λ i → h (suc i)))

  proj-tuple : ∀ {Γ X n} (i : Fin n) (env : Fin n → Γ ⇒ X) →
               proj i ∘ tuple env ≈ env i
  proj-tuple zero    env = project₁
  proj-tuple (suc i) env = pullʳ project₂ ○ proj-tuple i (λ j → env (suc j))

  tuple-η : ∀ {Γ} (X : Obj) (n : ℕ) (h : Γ ⇒ X ^ n) → tuple {n = n} (λ i → proj {X} {n} i ∘ h) ≈ h
  tuple-η X zero    h = !-unique h
  tuple-η X (suc n) h =
    ⟨⟩-cong₂ Equiv.refl (tuple-cong {n = n} (λ _ → assoc) ○ tuple-η X n (π₂ ∘ h))
    ○ ⟺ ⟨⟩∘ ○ (⟨⟩-η ⟩∘⟨refl) ○ identityˡ

  tuple-∘ : ∀ {Δ Γ X n} (env : Fin n → Γ ⇒ X) (g : Δ ⇒ Γ) →
            tuple env ∘ g ≈ tuple (λ i → env i ∘ g)
  tuple-∘ {n = zero}  _   g = ⟺ (!-unique (! ∘ g))
  tuple-∘ {n = suc n} env g = ⟨⟩∘ ○ ⟨⟩-cong₂ Equiv.refl (tuple-∘ (λ i → env (suc i)) g)

  _^₁_ : ∀ {X Y} → X ⇒ Y → (n : ℕ) → X ^ n ⇒ Y ^ n
  f ^₁ zero  = id
  f ^₁ suc n = f ⁂ (f ^₁ n)

  ^₁-id : ∀ {X} (n : ℕ) → id {X} ^₁ n ≈ id
  ^₁-id zero    = Equiv.refl
  ^₁-id (suc n) = ⟨⟩-cong₂ identityˡ ((^₁-id n ⟩∘⟨refl) ○ identityˡ) ○ ⟨⟩-η

  ^₁-∘ : ∀ {X Y Z} (n : ℕ) (f : Y ⇒ Z) (g : X ⇒ Y) → (f ∘ g) ^₁ n ≈ (f ^₁ n) ∘ (g ^₁ n)
  ^₁-∘ zero    f g = ⟺ identityˡ
  ^₁-∘ (suc n) f g = ⟨⟩-cong₂ Equiv.refl (^₁-∘ n f g ⟩∘⟨refl) ○ ⟺ ⁂∘⁂

  ^₁-tuple : ∀ {Γ X Y n} (f : X ⇒ Y) (env : Fin n → Γ ⇒ X) →
             (f ^₁ n) ∘ tuple env ≈ tuple (λ i → f ∘ env i)
  ^₁-tuple {n = zero}  f _   = identityˡ
  ^₁-tuple {n = suc n} f env = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ Equiv.refl (^₁-tuple f (λ i → env (suc i)))

  proj-^₁ : ∀ {X Y n} (i : Fin n) (f : X ⇒ Y) → proj i ∘ (f ^₁ n) ≈ f ∘ proj i
  proj-^₁ {n = suc n} zero    f = project₁
  proj-^₁ {n = suc n} (suc i) f = pullʳ project₂ ○ pullˡ (proj-^₁ i f) ○ assoc

  ----------------------------------------------------------------------
  -- Algebras and generic evaluation

  record Alg (sig : Signature) : Set (o ⊔ ℓ) where
    field
      Carrier : Obj
      interp  : (o : Op sig) → Carrier ^ arity sig o ⇒ Carrier

  open Alg public

  evalₑ : ∀ {sig} (a : Alg sig) {n Γ} →
          Term sig n → (Fin n → Γ ⇒ Carrier a) → Γ ⇒ Carrier a
  evalₑ a (var i)    env = env i
  evalₑ a (app o ts) env = interp a o ∘ tuple (λ i → evalₑ a (ts i) env)

  eval : ∀ {sig} (a : Alg sig) {n} → Term sig n → Carrier a ^ n ⇒ Carrier a
  eval a t = evalₑ a t proj

  evalₑ-cong : ∀ {sig} (a : Alg sig) {n Γ} (t : Term sig n)
               {env₁ env₂ : Fin n → Γ ⇒ Carrier a} →
               (∀ i → env₁ i ≈ env₂ i) → evalₑ a t env₁ ≈ evalₑ a t env₂
  evalₑ-cong a (var i)    h = h i
  evalₑ-cong a (app o ts) h = refl⟩∘⟨ tuple-cong (λ i → evalₑ-cong a (ts i) h)

  -- Naturality for free: one proof covers every equational theory.
  evalₑ-nat : ∀ {sig} (a : Alg sig) {n Δ Γ} (t : Term sig n)
              (env : Fin n → Γ ⇒ Carrier a) (g : Δ ⇒ Γ) →
              evalₑ a t env ∘ g ≈ evalₑ a t (λ i → env i ∘ g)
  evalₑ-nat a (var i)    env g = Equiv.refl
  evalₑ-nat a (app o ts) env g =
    pullʳ (tuple-∘ (λ i → evalₑ a (ts i) env) g)
    ○ refl⟩∘⟨ tuple-cong (λ i → evalₑ-nat a (ts i) env g)

  -- Yoneda bridge for free: one proof covers every equational theory.
  eval-tuple : ∀ {sig} (a : Alg sig) {n Γ} (t : Term sig n)
               (env : Fin n → Γ ⇒ Carrier a) →
               eval a t ∘ tuple env ≈ evalₑ a t env
  eval-tuple a t env =
    evalₑ-nat a t proj (tuple env)
    ○ evalₑ-cong a t (λ i → proj-tuple i env)

  evalₑ-substT : ∀ {sig} (a : Alg sig) {m n Γ}
                 (σ : Fin m → Term sig n) (t : Term sig m)
                 (env : Fin n → Γ ⇒ Carrier a) →
                 evalₑ a (substT σ t) env ≈ evalₑ a t (λ i → evalₑ a (σ i) env)
  evalₑ-substT a σ (var i)    env = Equiv.refl
  evalₑ-substT a σ (app o ts) env =
    refl⟩∘⟨ tuple-cong (λ i → evalₑ-substT a σ (ts i) env)

  pullAlg : ∀ {s₁ s₂} → ((o : Op s₁) → Term s₂ (arity s₁ o)) → Alg s₂ → Alg s₁
  pullAlg f a = record
    { Carrier = Carrier a
    ; interp  = λ o → eval a (f o)
    }

  evalₑ-mapTerm : ∀ {s₁ s₂} (f : (o : Op s₁) → Term s₂ (arity s₁ o))
                  (a : Alg s₂) {n Γ} (t : Term s₁ n)
                  (env : Fin n → Γ ⇒ Carrier a) →
                  evalₑ (pullAlg f a) t env ≈ evalₑ a (mapTerm f t) env
  evalₑ-mapTerm f a (var i)    env = Equiv.refl
  evalₑ-mapTerm f a (app o ts) env =
    eval-tuple a (f o) (λ i → evalₑ (pullAlg f a) (ts i) env)
    ○ evalₑ-cong a (f o) (λ i → evalₑ-mapTerm f a (ts i) env)
    ○ ⟺ (evalₑ-substT a (λ i → mapTerm f (ts i)) (f o) env)

  ----------------------------------------------------------------------
  -- Models and the Yoneda equivalence with point-free laws

  record Model (T : EqTheory) : Set (o ⊔ ℓ ⊔ e) where
    field
      alg  : Alg (sig T)
      laws : ∀ (a : Ax T) {Γ} (env : Fin (ctx T a) → Γ ⇒ Carrier alg) →
             evalₑ alg (lhs T a) env ≈ evalₑ alg (rhs T a) env

    open Alg alg public

    toPointFree : ∀ (a : Ax T) → eval alg (lhs T a) ≈ eval alg (rhs T a)
    toPointFree a = laws a proj

    sound : ∀ {n} {s t : Term (sig T) n} → T ⊢ s ≈ₜ t →
            ∀ {Γ} (env : Fin n → Γ ⇒ Carrier alg) →
            evalₑ alg s env ≈ evalₑ alg t env
    sound (ax a σ)       env =
      evalₑ-substT alg σ (lhs T a) env
      ○ laws a (λ i → evalₑ alg (σ i) env)
      ○ ⟺ (evalₑ-substT alg σ (rhs T a) env)
    sound trefl          env = Equiv.refl
    sound (tsym p)       env = ⟺ (sound p env)
    sound (ttrans p q)   env = sound p env ○ sound q env
    sound (tcong o ps)   env = refl⟩∘⟨ tuple-cong (λ i → sound (ps i) env)

  open Model public

  fromPointFree : ∀ {T} (a : Alg (sig T)) →
                  (∀ (ax : Ax T) → eval a (lhs T ax) ≈ eval a (rhs T ax)) →
                  Model T
  fromPointFree {T} a pf = record
    { alg  = a
    ; laws = λ ax env →
        ⟺ (eval-tuple a (lhs T ax) env)
        ○ ∘-resp-≈ˡ (pf ax)
        ○ eval-tuple a (rhs T ax) env
    }

  ----------------------------------------------------------------------
  -- Homomorphisms and category of models for free

  record Model⇒ {T : EqTheory} (M N : Model T) : Set (ℓ ⊔ e) where
    field
      arr       : Carrier M ⇒ Carrier N
      preserves : ∀ (o : Op (sig T)) →
                  arr ∘ interp M o ≈ interp N o ∘ (arr ^₁ arity (sig T) o)

    evalₑ-hom : ∀ {n Γ} (t : Term (sig T) n) (env : Fin n → Γ ⇒ Carrier M) →
                arr ∘ evalₑ (alg M) t env ≈ evalₑ (alg N) t (λ i → arr ∘ env i)
    evalₑ-hom (var i)    env = Equiv.refl
    evalₑ-hom (app o ts) env =
      pullˡ (preserves o)
      ○ pullʳ (^₁-tuple arr (λ i → evalₑ (alg M) (ts i) env))
      ○ refl⟩∘⟨ tuple-cong (λ i → evalₑ-hom (ts i) env)

  open Model⇒ public

  elementHom : ∀ {T} {M N : Model T} (f : Carrier M ⇒ Carrier N) →
               (∀ (o : Op (sig T)) {Γ} (env : Fin (arity (sig T) o) → Γ ⇒ Carrier M) →
                  f ∘ (interp M o ∘ tuple env) ≈ interp N o ∘ tuple (λ i → f ∘ env i)) →
               Model⇒ M N
  elementHom {T} {M} {N} f h = record
    { arr       = f
    ; preserves = λ o →
        let n = arity (sig T) o
        in (refl⟩∘⟨ introʳ (id-η (Carrier M) n))
           ○ h o proj
           ○ refl⟩∘⟨ (⟺ (^₁-tuple {n = n} f proj) ○ elimʳ (id-η (Carrier M) n))
    }
    where
      id-η : ∀ (X : Obj) (n : ℕ) → tuple {n = n} (proj {X} {n}) ≈ id
      id-η X n = tuple-cong {n = n} (λ _ → ⟺ identityʳ) ○ tuple-η X n id

  id⇒ : ∀ {T} {M : Model T} → Model⇒ M M
  id⇒ {T} = record
    { arr       = id
    ; preserves = λ o → identityˡ ○ ⟺ (refl⟩∘⟨ ^₁-id (arity (sig T) o) ○ identityʳ)
    }

  _∘⇒_ : ∀ {T} {M N P : Model T} → Model⇒ N P → Model⇒ M N → Model⇒ M P
  _∘⇒_ {T} f g = record
    { arr       = arr f ∘ arr g
    ; preserves = λ o →
        pullʳ (preserves g o)
        ○ pullˡ (preserves f o)
        ○ assoc
        ○ refl⟩∘⟨ ⟺ (^₁-∘ (arity (sig T) o) (arr f) (arr g))
    }

  Models : EqTheory → Category (o ⊔ ℓ ⊔ e) (ℓ ⊔ e) e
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

  ----------------------------------------------------------------------
  -- Forgetful functor for free along any theory morphism

  forget : ∀ {T₁ T₂} → Theory⇒ T₁ T₂ → Functor (Models T₂) (Models T₁)
  forget {T₁} {T₂} φ = record
    { F₀ = λ M → record
        { alg  = pullAlg (mapOp φ) (alg M)
        ; laws = λ a env →
            evalₑ-mapTerm (mapOp φ) (alg M) (lhs T₁ a) env
            ○ sound M (mapAx φ a) env
            ○ ⟺ (evalₑ-mapTerm (mapOp φ) (alg M) (rhs T₁ a) env)
        }
    ; F₁ = λ {M} {N} f → record
        { arr       = arr f
        ; preserves = λ o →
            evalₑ-hom f (mapOp φ o) proj
            ○ evalₑ-cong (alg N) (mapOp φ o) (λ i → ⟺ (proj-^₁ i (arr f)))
            ○ ⟺ (evalₑ-nat (alg N) (mapOp φ o) proj (arr f ^₁ arity (sig T₁) o))
        }
    ; identity     = Equiv.refl
    ; homomorphism = Equiv.refl
    ; F-resp-≈     = λ p → p
    }
