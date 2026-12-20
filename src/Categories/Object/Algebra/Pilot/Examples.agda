{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Equational chain Monoid → Group → CommutativeRing as EqTheory
-- values, with theory inclusions (inducing forgetful functors for free)
-- and concrete models: the trivial ring on ⊤ and ℤ in Setoids.
------------------------------------------------------------------------

module Categories.Object.Algebra.Pilot.Examples where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; _+_; _*_; -_)
import Data.Integer.Properties as ℤP
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂) renaming (setoid to ≡-setoid)

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Category.Monoidal.Instance.Setoids using (Setoids-Cartesian)
open import Categories.Object.Terminal using (module Terminal)
open import Categories.Functor using (Functor)

open import Categories.Object.Algebra.Pilot.Theory

------------------------------------------------------------------------
-- Small helpers for writing de Bruijn terms concisely

private
  v0 : ∀ {sig n} → Term sig (ℕ.suc n)
  v0 = var zero

  v1 : ∀ {sig n} → Term sig (ℕ.suc (ℕ.suc n))
  v1 = var (suc zero)

  v2 : ∀ {sig n} → Term sig (ℕ.suc (ℕ.suc (ℕ.suc n)))
  v2 = var (suc (suc zero))

  args0 : ∀ {sig n} → Fin 0 → Term sig n
  args0 ()

  args1 : ∀ {sig n} → Term sig n → Fin 1 → Term sig n
  args1 a zero = a

  args2 : ∀ {sig n} → Term sig n → Term sig n → Fin 2 → Term sig n
  args2 a b zero       = a
  args2 a b (suc zero) = b

------------------------------------------------------------------------
-- 1. MonoidT

data MonoidOp : Set where
  m-mul : MonoidOp
  m-one : MonoidOp

MonoidSig : Signature
MonoidSig = record
  { Op    = MonoidOp
  ; arity = λ where
      m-mul → 2
      m-one → 0
  }

private
  _∙ₘ_ : ∀ {n} → Term MonoidSig n → Term MonoidSig n → Term MonoidSig n
  x ∙ₘ y = app m-mul (args2 x y)

  1ₘ : ∀ {n} → Term MonoidSig n
  1ₘ = app m-one args0

data MonoidAx : Set where
  m-assoc     : MonoidAx
  m-identityˡ : MonoidAx
  m-identityʳ : MonoidAx

MonoidT : EqTheory
MonoidT = record
  { sig = MonoidSig
  ; Ax  = MonoidAx
  ; ctx = λ where
      m-assoc     → 3
      m-identityˡ → 1
      m-identityʳ → 1
  ; lhs = λ where
      m-assoc     → (v0 ∙ₘ v1) ∙ₘ v2
      m-identityˡ → 1ₘ ∙ₘ v0
      m-identityʳ → v0 ∙ₘ 1ₘ
  ; rhs = λ where
      m-assoc     → v0 ∙ₘ (v1 ∙ₘ v2)
      m-identityˡ → v0
      m-identityʳ → v0
  }

------------------------------------------------------------------------
-- 2. GroupT

data GroupOp : Set where
  g-mul : GroupOp
  g-one : GroupOp
  g-inv : GroupOp

GroupSig : Signature
GroupSig = record
  { Op    = GroupOp
  ; arity = λ where
      g-mul → 2
      g-one → 0
      g-inv → 1
  }

private
  _∙𝓰_ : ∀ {n} → Term GroupSig n → Term GroupSig n → Term GroupSig n
  x ∙𝓰 y = app g-mul (args2 x y)

  1𝓰 : ∀ {n} → Term GroupSig n
  1𝓰 = app g-one args0

  inv𝓰 : ∀ {n} → Term GroupSig n → Term GroupSig n
  inv𝓰 x = app g-inv (args1 x)

data GroupAx : Set where
  g-assoc     : GroupAx
  g-identityˡ : GroupAx
  g-identityʳ : GroupAx
  g-inverseˡ  : GroupAx
  g-inverseʳ  : GroupAx

GroupT : EqTheory
GroupT = record
  { sig = GroupSig
  ; Ax  = GroupAx
  ; ctx = λ where
      g-assoc     → 3
      g-identityˡ → 1
      g-identityʳ → 1
      g-inverseˡ  → 1
      g-inverseʳ  → 1
  ; lhs = λ where
      g-assoc     → (v0 ∙𝓰 v1) ∙𝓰 v2
      g-identityˡ → 1𝓰 ∙𝓰 v0
      g-identityʳ → v0 ∙𝓰 1𝓰
      g-inverseˡ  → inv𝓰 v0 ∙𝓰 v0
      g-inverseʳ  → v0 ∙𝓰 inv𝓰 v0
  ; rhs = λ where
      g-assoc     → v0 ∙𝓰 (v1 ∙𝓰 v2)
      g-identityˡ → v0
      g-identityʳ → v0
      g-inverseˡ  → 1𝓰
      g-inverseʳ  → 1𝓰
  }

------------------------------------------------------------------------
-- 3. CommRingT

data CommRingOp : Set where
  r-add  : CommRingOp
  r-zero : CommRingOp
  r-neg  : CommRingOp
  r-mul  : CommRingOp
  r-one  : CommRingOp

CommRingSig : Signature
CommRingSig = record
  { Op    = CommRingOp
  ; arity = λ where
      r-add  → 2
      r-zero → 0
      r-neg  → 1
      r-mul  → 2
      r-one  → 0
  }

private
  _+ᵣ_ : ∀ {n} → Term CommRingSig n → Term CommRingSig n → Term CommRingSig n
  x +ᵣ y = app r-add (args2 x y)

  _·ᵣ_ : ∀ {n} → Term CommRingSig n → Term CommRingSig n → Term CommRingSig n
  x ·ᵣ y = app r-mul (args2 x y)

  -ᵣ_ : ∀ {n} → Term CommRingSig n → Term CommRingSig n
  -ᵣ x = app r-neg (args1 x)

  0ᵣ 1ᵣ : ∀ {n} → Term CommRingSig n
  0ᵣ = app r-zero args0
  1ᵣ = app r-one args0

data CommRingAx : Set where
  r-+-assoc     : CommRingAx
  r-+-identityˡ : CommRingAx
  r-+-identityʳ : CommRingAx
  r-inverseˡ    : CommRingAx
  r-inverseʳ    : CommRingAx
  r-+-comm      : CommRingAx
  r-·-assoc     : CommRingAx
  r-·-identityˡ : CommRingAx
  r-·-identityʳ : CommRingAx
  r-·-comm      : CommRingAx
  r-distribˡ    : CommRingAx

CommRingT : EqTheory
CommRingT = record
  { sig = CommRingSig
  ; Ax  = CommRingAx
  ; ctx = λ where
      r-+-assoc     → 3
      r-+-identityˡ → 1
      r-+-identityʳ → 1
      r-inverseˡ    → 1
      r-inverseʳ    → 1
      r-+-comm      → 2
      r-·-assoc     → 3
      r-·-identityˡ → 1
      r-·-identityʳ → 1
      r-·-comm      → 2
      r-distribˡ    → 3
  ; lhs = λ where
      r-+-assoc     → (v0 +ᵣ v1) +ᵣ v2
      r-+-identityˡ → 0ᵣ +ᵣ v0
      r-+-identityʳ → v0 +ᵣ 0ᵣ
      r-inverseˡ    → (-ᵣ v0) +ᵣ v0
      r-inverseʳ    → v0 +ᵣ (-ᵣ v0)
      r-+-comm      → v0 +ᵣ v1
      r-·-assoc     → (v0 ·ᵣ v1) ·ᵣ v2
      r-·-identityˡ → 1ᵣ ·ᵣ v0
      r-·-identityʳ → v0 ·ᵣ 1ᵣ
      r-·-comm      → v0 ·ᵣ v1
      r-distribˡ    → v0 ·ᵣ (v1 +ᵣ v2)
  ; rhs = λ where
      r-+-assoc     → v0 +ᵣ (v1 +ᵣ v2)
      r-+-identityˡ → v0
      r-+-identityʳ → v0
      r-inverseˡ    → 0ᵣ
      r-inverseʳ    → 0ᵣ
      r-+-comm      → v1 +ᵣ v0
      r-·-assoc     → v0 ·ᵣ (v1 ·ᵣ v2)
      r-·-identityˡ → v0
      r-·-identityʳ → v0
      r-·-comm      → v1 ·ᵣ v0
      r-distribˡ    → (v0 ·ᵣ v1) +ᵣ (v0 ·ᵣ v2)
  }

------------------------------------------------------------------------
-- Theory inclusions (inducing forgetful functors for free)

private
  eq0 : ∀ {T n} {f g : Fin 0 → Term (sig T) n} (i : Fin 0) → T ⊢ f i ≈ₜ g i
  eq0 ()

  eq1 : ∀ {T n} {f g : Fin 1 → Term (sig T) n} →
        T ⊢ f zero ≈ₜ g zero → (i : Fin 1) → T ⊢ f i ≈ₜ g i
  eq1 p zero = p

  eq2 : ∀ {T n} {f g : Fin 2 → Term (sig T) n} →
        T ⊢ f zero ≈ₜ g zero → T ⊢ f (suc zero) ≈ₜ g (suc zero) →
        (i : Fin 2) → T ⊢ f i ≈ₜ g i
  eq2 p _ zero       = p
  eq2 _ q (suc zero) = q

Monoid↪Group : Theory⇒ MonoidT GroupT
Monoid↪Group = record
  { mapOp = λ where
      m-mul → v0 ∙𝓰 v1
      m-one → 1𝓰
  ; mapAx = λ where
      m-assoc →
        ttrans (tcong g-mul (eq2 (tcong g-mul (eq2 trefl trefl)) trefl))
          (ttrans (ax₀ g-assoc)
            (tsym (tcong g-mul (eq2 trefl (tcong g-mul (eq2 trefl trefl))))))
      m-identityˡ →
        ttrans (tcong g-mul (eq2 (tcong g-one eq0) trefl)) (ax₀ g-identityˡ)
      m-identityʳ →
        ttrans (tcong g-mul (eq2 trefl (tcong g-one eq0))) (ax₀ g-identityʳ)
  }

Group↪CommRing : Theory⇒ GroupT CommRingT
Group↪CommRing = record
  { mapOp = λ where
      g-mul → v0 +ᵣ v1
      g-one → 0ᵣ
      g-inv → -ᵣ v0
  ; mapAx = λ where
      g-assoc →
        ttrans (tcong r-add (eq2 (tcong r-add (eq2 trefl trefl)) trefl))
          (ttrans (ax₀ r-+-assoc)
            (tsym (tcong r-add (eq2 trefl (tcong r-add (eq2 trefl trefl))))))
      g-identityˡ →
        ttrans (tcong r-add (eq2 (tcong r-zero eq0) trefl)) (ax₀ r-+-identityˡ)
      g-identityʳ →
        ttrans (tcong r-add (eq2 trefl (tcong r-zero eq0))) (ax₀ r-+-identityʳ)
      g-inverseˡ →
        ttrans (tcong r-add (eq2 (tcong r-neg (eq1 trefl)) trefl))
          (ttrans (ax₀ r-inverseˡ) (tsym (tcong r-zero eq0)))
      g-inverseʳ →
        ttrans (tcong r-add (eq2 trefl (tcong r-neg (eq1 trefl))))
          (ttrans (ax₀ r-inverseʳ) (tsym (tcong r-zero eq0)))
  }

Monoid↪CommRing+ : Theory⇒ MonoidT CommRingT
Monoid↪CommRing+ = record
  { mapOp = λ where
      m-mul → v0 +ᵣ v1
      m-one → 0ᵣ
  ; mapAx = λ where
      m-assoc →
        ttrans (tcong r-add (eq2 (tcong r-add (eq2 trefl trefl)) trefl))
          (ttrans (ax₀ r-+-assoc)
            (tsym (tcong r-add (eq2 trefl (tcong r-add (eq2 trefl trefl))))))
      m-identityˡ →
        ttrans (tcong r-add (eq2 (tcong r-zero eq0) trefl)) (ax₀ r-+-identityˡ)
      m-identityʳ →
        ttrans (tcong r-add (eq2 trefl (tcong r-zero eq0))) (ax₀ r-+-identityʳ)
  }

Monoid↪CommRing* : Theory⇒ MonoidT CommRingT
Monoid↪CommRing* = record
  { mapOp = λ where
      m-mul → v0 ·ᵣ v1
      m-one → 1ᵣ
  ; mapAx = λ where
      m-assoc →
        ttrans (tcong r-mul (eq2 (tcong r-mul (eq2 trefl trefl)) trefl))
          (ttrans (ax₀ r-·-assoc)
            (tsym (tcong r-mul (eq2 trefl (tcong r-mul (eq2 trefl trefl))))))
      m-identityˡ →
        ttrans (tcong r-mul (eq2 (tcong r-one eq0) trefl)) (ax₀ r-·-identityˡ)
      m-identityʳ →
        ttrans (tcong r-mul (eq2 trefl (tcong r-one eq0))) (ax₀ r-·-identityʳ)
  }

-- Forgetful functors in any cartesian category come for free:
module Forgetful {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where
  open InCartesian cartesian using (Models; forget)

  Group→Monoid : Functor (Models GroupT) (Models MonoidT)
  Group→Monoid = forget Monoid↪Group

  CommRing→Group : Functor (Models CommRingT) (Models GroupT)
  CommRing→Group = forget Group↪CommRing

  CommRing→AddMonoid : Functor (Models CommRingT) (Models MonoidT)
  CommRing→AddMonoid = forget Monoid↪CommRing+

  CommRing→MulMonoid : Functor (Models CommRingT) (Models MonoidT)
  CommRing→MulMonoid = forget Monoid↪CommRing*

------------------------------------------------------------------------
-- Concrete model 1: the trivial commutative ring on ⊤

trivialRing : ∀ {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) →
              InCartesian.Model cartesian CommRingT
trivialRing {𝒞 = 𝒞} cartesian = record
  { alg = record
    { Carrier = ⊤
    ; interp  = λ _ → !
    }
  ; laws = λ _ _ → !-unique₂
  }
  where open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique₂)

------------------------------------------------------------------------
-- Concrete model 2: ℤ as a Model CommRingT in Setoids 0ℓ 0ℓ

private
  module S = InCartesian (Setoids-Cartesian {0ℓ} {0ℓ})
  open Category (Setoids 0ℓ 0ℓ)

  ℤˢ : Obj
  ℤˢ = ≡-setoid ℤ

  ℤ-add : ℤˢ S.^ 2 ⇒ ℤˢ
  ℤ-add = record
    { to = λ { (x , (y , _)) → x + y }
    ; cong = λ { (p , (q , _)) → cong₂ _+_ p q }
    }

  ℤ-mul : ℤˢ S.^ 2 ⇒ ℤˢ
  ℤ-mul = record
    { to = λ { (x , (y , _)) → x * y }
    ; cong = λ { (p , (q , _)) → cong₂ _*_ p q }
    }

  ℤ-neg : ℤˢ S.^ 1 ⇒ ℤˢ
  ℤ-neg = record
    { to = λ { (x , _) → - x }
    ; cong = λ { (p , _) → cong -_ p }
    }

  ℤ-const : ℤ → ℤˢ S.^ 0 ⇒ ℤˢ
  ℤ-const k = record
    { to = λ _ → k
    ; cong = λ _ → refl
    }

ℤ-alg : S.Alg CommRingSig
ℤ-alg = record
  { Carrier = ℤˢ
  ; interp  = λ where
      r-add  → ℤ-add
      r-zero → ℤ-const 0ℤ
      r-neg  → ℤ-neg
      r-mul  → ℤ-mul
      r-one  → ℤ-const 1ℤ
  }

ℤ-model : S.Model CommRingT
ℤ-model = record
  { alg  = ℤ-alg
  ; laws = λ where
      r-+-assoc     env {γ} → ℤP.+-assoc (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ)
      r-+-identityˡ env {γ} → ℤP.+-identityˡ (env zero ⟨$⟩ γ)
      r-+-identityʳ env {γ} → ℤP.+-identityʳ (env zero ⟨$⟩ γ)
      r-inverseˡ    env {γ} → ℤP.+-inverseˡ (env zero ⟨$⟩ γ)
      r-inverseʳ    env {γ} → ℤP.+-inverseʳ (env zero ⟨$⟩ γ)
      r-+-comm      env {γ} → ℤP.+-comm (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ)
      r-·-assoc     env {γ} → ℤP.*-assoc (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ)
      r-·-identityˡ env {γ} → ℤP.*-identityˡ (env zero ⟨$⟩ γ)
      r-·-identityʳ env {γ} → ℤP.*-identityʳ (env zero ⟨$⟩ γ)
      r-·-comm      env {γ} → ℤP.*-comm (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ)
      r-distribˡ    env {γ} → ℤP.*-distribˡ-+ (env zero ⟨$⟩ γ) (env (suc zero) ⟨$⟩ γ) (env (suc (suc zero)) ⟨$⟩ γ)
  }
