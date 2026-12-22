{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Arithmetic on a parametrised natural numbers object: +, ·, predecessor
-- and truncated subtraction, defined by recursion (Recursion), with
-- their laws at generalised elements. The elements Γ ⇒ N form a stdlib
-- CommutativeSemiring, natural in Γ.
--
-- Only a cartesian category is needed. Every law is proved from the
-- defining equations by rec-unique, through `by-rec`: two functions
-- that satisfy the same recursion equations are equal (Goodstein's
-- uniqueness rule; Lambek–Scott I.9; Román 1989). Laws that need a
-- double induction, such as (x ∸ y) + y ≈ (y ∸ x) + x, are in Order.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.NaturalNumbers.Arithmetic
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞)
  (pnno : ParametrizedNNO 𝒞 cartesian) where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Morphism.Structures using (IsSemiringHomomorphism)
import Algebra.Structures.Biased as Biased
open import Data.Product using (_,_)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.NaturalNumbers.Recursion cartesian pnno public

open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (_×_; ⟨_,_⟩; π₁; π₂; swap; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)

private
  variable
    Γ Δ A X : Obj

------------------------------------------------------------------------
-- The operations, point-free

-- m + 0 = m,  m + (n + 1) = (m + n) + 1
add : N × N ⇒ N
add = rec id (s ∘ π₂)

-- m · 0 = 0,  m · (n + 1) = m · n + m
mul : N × N ⇒ N
mul = rec zero (add ∘ ⟨ π₂ , π₁ ⟩)

-- pred 0 = 0,  pred (n + 1) = n
pred : N ⇒ N
pred = primrec {A = ⊤} zero (π₁ ∘ π₂) ∘ ⟨ ! , id ⟩

-- m ∸ 0 = m,  m ∸ (n + 1) = pred (m ∸ n)
monus : N × N ⇒ N
monus = rec id (pred ∘ π₂)

------------------------------------------------------------------------
-- At generalised elements

infixl 7 _·_
infixl 6 _+_ _∸_

_+_ _·_ _∸_ : (x y : Γ ⇒ N) → Γ ⇒ N
x + y = add ∘ ⟨ x , y ⟩
x · y = mul ∘ ⟨ x , y ⟩
x ∸ y = monus ∘ ⟨ x , y ⟩

one : Γ ⇒ N
one = suc zero

private
  pred-elt : ∀ (x : Γ ⇒ N) → pred ∘ x ≈ primrec {A = ⊤} zero (π₁ ∘ π₂) ∘ ⟨ ! , x ⟩
  pred-elt x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ)

-- The defining equations.
+-zeroʳ : ∀ (x : Γ ⇒ N) → x + zero ≈ x
+-zeroʳ x = rec-zero {f = id} {g = s ∘ π₂} x ○ identityˡ

+-sucʳ : ∀ (x y : Γ ⇒ N) → x + suc y ≈ suc (x + y)
+-sucʳ x y = rec-suc {f = id} {g = s ∘ π₂} x y ○ pullʳ project₂

·-zeroʳ : ∀ (x : Γ ⇒ N) → x · zero ≈ zero
·-zeroʳ x = rec-zero {f = zero} {g = add ∘ ⟨ π₂ , π₁ ⟩} x ○ ∘-zero x

·-sucʳ : ∀ (x y : Γ ⇒ N) → x · suc y ≈ x · y + x
·-sucʳ x y = rec-suc {f = zero} {g = add ∘ ⟨ π₂ , π₁ ⟩} x y
           ○ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ project₁)

pred-zero : pred ∘ zero {Γ} ≈ zero
pred-zero = pred-elt zero ○ primrec-zero {f = zero} {g = π₁ ∘ π₂} ! ○ ∘-zero !

pred-suc : ∀ (x : Γ ⇒ N) → pred ∘ suc x ≈ x
pred-suc x = pred-elt (suc x) ○ primrec-suc {f = zero} {g = π₁ ∘ π₂} ! x
           ○ pullʳ project₂ ○ project₁

∸-zeroʳ : ∀ (x : Γ ⇒ N) → x ∸ zero ≈ x
∸-zeroʳ x = rec-zero {f = id} {g = pred ∘ π₂} x ○ identityˡ

∸-sucʳ : ∀ (x y : Γ ⇒ N) → x ∸ suc y ≈ pred ∘ (x ∸ y)
∸-sucʳ x y = rec-suc {f = id} {g = pred ∘ π₂} x y ○ pullʳ project₂

-- Naturality in the stage.
∘-+ : ∀ (x y : Γ ⇒ N) (g : Δ ⇒ Γ) → (x + y) ∘ g ≈ x ∘ g + y ∘ g
∘-+ x y g = pullʳ ⟨⟩∘

∘-· : ∀ (x y : Γ ⇒ N) (g : Δ ⇒ Γ) → (x · y) ∘ g ≈ x ∘ g · y ∘ g
∘-· x y g = pullʳ ⟨⟩∘

∘-∸ : ∀ (x y : Γ ⇒ N) (g : Δ ⇒ Γ) → (x ∸ y) ∘ g ≈ x ∘ g ∸ y ∘ g
∘-∸ x y g = pullʳ ⟨⟩∘

+-cong : ∀ {x x′ y y′ : Γ ⇒ N} → x ≈ x′ → y ≈ y′ → x + y ≈ x′ + y′
+-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

·-cong : ∀ {x x′ y y′ : Γ ⇒ N} → x ≈ x′ → y ≈ y′ → x · y ≈ x′ · y′
·-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

∸-cong : ∀ {x x′ y y′ : Γ ⇒ N} → x ≈ x′ → y ≈ y′ → x ∸ y ≈ x′ ∸ y′
∸-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

suc-cong : ∀ {x x′ : Γ ⇒ N} → x ≈ x′ → suc x ≈ suc x′
suc-cong p = refl⟩∘⟨ p

pred-cong : ∀ {x x′ : Γ ⇒ N} → x ≈ x′ → pred ∘ x ≈ pred ∘ x′
pred-cong p = refl⟩∘⟨ p

------------------------------------------------------------------------
-- Proof by recursion: two element-level functions that satisfy the
-- same recursion equations (with parameter a) are equal. `natF` says F
-- is natural in the stage, so it is given by the map F π₁ π₂.

by-rec : ∀ (F G : ∀ {Δ} → Δ ⇒ A → Δ ⇒ N → Δ ⇒ X) (f : A ⇒ X) (h : A × X ⇒ X) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → F π₁ π₂ ∘ ⟨ a , n ⟩ ≈ F a n) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → G π₁ π₂ ∘ ⟨ a , n ⟩ ≈ G a n) →
  (∀ {Δ} (a : Δ ⇒ A) → F a zero ≈ f ∘ a) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → F a (suc n) ≈ h ∘ ⟨ a , F a n ⟩) →
  (∀ {Δ} (a : Δ ⇒ A) → G a zero ≈ f ∘ a) →
  (∀ {Δ} (a : Δ ⇒ A) (n : Δ ⇒ N) → G a (suc n) ≈ h ∘ ⟨ a , G a n ⟩) →
  ∀ (a : Γ ⇒ A) (n : Γ ⇒ N) → F a n ≈ G a n
by-rec F G f h natF natG Fz Fs Gz Gs a n =
  ⟺ (natF a n) ○ (FG ⟩∘⟨refl) ○ natG a n
  where
  FG : F π₁ π₂ ≈ G π₁ π₂
  FG = rec-unique {f = f} {g = h}
         (λ b → natF b zero ○ Fz b)
         (λ b m → natF b (suc m) ○ Fs b m ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (natF b m))))
     ○ ⟺ (rec-unique {f = f} {g = h}
         (λ b → natG b zero ○ Gz b)
         (λ b m → natG b (suc m) ○ Gs b m ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (natG b m)))))

private
  -- Bookkeeping for natF and the steps.
  drop : ∀ {Y} {x : A ⇒ Y} {a : Γ ⇒ A} {n : Γ ⇒ X} → (x ∘ π₁) ∘ ⟨ a , n ⟩ ≈ x ∘ a
  drop = pullʳ project₁

  op-nat : ∀ {Y} {op : N × N ⇒ Y} {a n : Γ ⇒ N} → (op ∘ ⟨ π₁ , π₂ ⟩) ∘ ⟨ a , n ⟩ ≈ op ∘ ⟨ a , n ⟩
  op-nat = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ project₂)

  op-swap : ∀ {Y} {op : N × N ⇒ Y} {a n : Γ ⇒ N} → (op ∘ ⟨ π₂ , π₁ ⟩) ∘ ⟨ a , n ⟩ ≈ op ∘ ⟨ n , a ⟩
  op-swap = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ project₁)

  ∘-op : ∀ {Y Z} {op : N × N ⇒ Y} {p q : Z ⇒ N} {g : Γ ⇒ Z} → (op ∘ ⟨ p , q ⟩) ∘ g ≈ op ∘ ⟨ p ∘ g , q ∘ g ⟩
  ∘-op = pullʳ ⟨⟩∘

  step-suc : ∀ {a : Γ ⇒ A} {r : Γ ⇒ N} → (s ∘ π₂) ∘ ⟨ a , r ⟩ ≈ suc r
  step-suc = pullʳ project₂

  step-pred : ∀ {a : Γ ⇒ A} {r : Γ ⇒ N} → (pred ∘ π₂) ∘ ⟨ a , r ⟩ ≈ pred ∘ r
  step-pred = pullʳ project₂

  step-add : ∀ (k : A ⇒ N) {a : Γ ⇒ A} {r : Γ ⇒ N} → (add ∘ ⟨ π₂ , k ∘ π₁ ⟩) ∘ ⟨ a , r ⟩ ≈ r + k ∘ a
  step-add k = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ drop)

------------------------------------------------------------------------
-- Laws of + and ·

+-identityˡ : ∀ (x : Γ ⇒ N) → zero + x ≈ x
+-identityˡ x = by-rec {A = N} (λ a n → zero + n) (λ a n → n) zero (s ∘ π₂)
  (λ a n → ∘-op ○ +-cong (∘-zero _) project₂) (λ a n → project₂)
  (λ a → +-zeroʳ zero ○ ⟺ (∘-zero a)) (λ a n → +-sucʳ zero n ○ ⟺ step-suc)
  (λ a → ⟺ (∘-zero a)) (λ a n → ⟺ step-suc)
  x x

+-sucˡ : ∀ (x y : Γ ⇒ N) → suc x + y ≈ suc (x + y)
+-sucˡ = by-rec {A = N} (λ a n → suc a + n) (λ a n → suc (a + n)) s (s ∘ π₂)
  (λ a n → ∘-op ○ +-cong (∘-suc _ _ ○ (refl⟩∘⟨ project₁)) project₂)
  (λ a n → ∘-suc _ _ ○ (refl⟩∘⟨ op-nat))
  (λ a → +-zeroʳ _) (λ a n → +-sucʳ _ _ ○ ⟺ step-suc)
  (λ a → refl⟩∘⟨ +-zeroʳ a) (λ a n → (refl⟩∘⟨ +-sucʳ a n) ○ ⟺ step-suc)

+-comm : ∀ (x y : Γ ⇒ N) → x + y ≈ y + x
+-comm = by-rec {A = N} (λ a n → a + n) (λ a n → n + a) id (s ∘ π₂)
  (λ a n → op-nat) (λ a n → op-swap)
  (λ a → +-zeroʳ a ○ ⟺ identityˡ) (λ a n → +-sucʳ a n ○ ⟺ step-suc)
  (λ a → +-identityˡ a ○ ⟺ identityˡ) (λ a n → +-sucˡ n a ○ ⟺ step-suc)

+-assoc : ∀ (x y z : Γ ⇒ N) → (x + y) + z ≈ x + (y + z)
+-assoc x y z = ⟺ (+-cong (+-cong project₁ project₂) refl) ○ by-rec {A = N × N}
  (λ b n → (π₁ ∘ b + π₂ ∘ b) + n) (λ b n → π₁ ∘ b + (π₂ ∘ b + n)) add (s ∘ π₂)
  (λ b n → ∘-op ○ +-cong (∘-op ○ +-cong drop drop) project₂)
  (λ b n → ∘-op ○ +-cong drop (∘-op ○ +-cong drop project₂))
  (λ b → +-zeroʳ _ ○ (refl⟩∘⟨ g-η)) (λ b n → +-sucʳ _ _ ○ ⟺ step-suc)
  (λ b → +-cong refl (+-zeroʳ _) ○ (refl⟩∘⟨ g-η))
  (λ b n → +-cong refl (+-sucʳ _ _) ○ +-sucʳ _ _ ○ ⟺ step-suc)
  ⟨ x , y ⟩ z ○ +-cong project₁ (+-cong project₂ refl)

·-zeroˡ : ∀ (x : Γ ⇒ N) → zero · x ≈ zero
·-zeroˡ x = by-rec {A = N} (λ a n → zero · n) (λ a n → zero) zero π₂
  (λ a n → ∘-op ○ ·-cong (∘-zero _) project₂) (λ a n → ∘-zero _)
  (λ a → ·-zeroʳ zero ○ ⟺ (∘-zero a)) (λ a n → ·-sucʳ _ _ ○ +-zeroʳ _ ○ ⟺ project₂)
  (λ a → ⟺ (∘-zero a)) (λ a n → ⟺ project₂)
  x x

·-sucˡ : ∀ (x y : Γ ⇒ N) → suc x · y ≈ x · y + y
·-sucˡ = by-rec {A = N} (λ a n → suc a · n) (λ a n → a · n + n) zero (add ∘ ⟨ π₂ , s ∘ π₁ ⟩)
  (λ a n → ∘-op ○ ·-cong (∘-suc _ _ ○ (refl⟩∘⟨ project₁)) project₂)
  (λ a n → ∘-op ○ +-cong op-nat project₂)
  (λ a → ·-zeroʳ _ ○ ⟺ (∘-zero a)) (λ a n → ·-sucʳ _ _ ○ ⟺ (step-add s))
  (λ a → +-zeroʳ _ ○ ·-zeroʳ a ○ ⟺ (∘-zero a))
  (λ a n → begin
    a · suc n + suc n          ≈⟨ +-cong (·-sucʳ a n) refl ⟩
    (a · n + a) + suc n        ≈⟨ +-sucʳ _ _ ⟩
    suc ((a · n + a) + n)      ≈⟨ refl⟩∘⟨ +-assoc _ _ _ ⟩
    suc (a · n + (a + n))      ≈⟨ refl⟩∘⟨ +-cong refl (+-comm a n) ⟩
    suc (a · n + (n + a))      ≈˘⟨ refl⟩∘⟨ +-assoc _ _ _ ⟩
    suc ((a · n + n) + a)      ≈˘⟨ +-sucʳ _ _ ⟩
    (a · n + n) + suc a        ≈˘⟨ step-add s ⟩
    (add ∘ ⟨ π₂ , s ∘ π₁ ⟩) ∘ ⟨ a , a · n + n ⟩ ∎)

·-comm : ∀ (x y : Γ ⇒ N) → x · y ≈ y · x
·-comm = by-rec {A = N} (λ a n → a · n) (λ a n → n · a) zero (add ∘ ⟨ π₂ , π₁ ⟩)
  (λ a n → op-nat) (λ a n → op-swap)
  (λ a → ·-zeroʳ a ○ ⟺ (∘-zero a)) (λ a n → ·-sucʳ a n ○ ⟺ op-swap)
  (λ a → ·-zeroˡ a ○ ⟺ (∘-zero a)) (λ a n → ·-sucˡ n a ○ ⟺ op-swap)

·-identityˡ : ∀ (x : Γ ⇒ N) → one · x ≈ x
·-identityˡ x = ·-sucˡ zero x ○ +-cong (·-zeroˡ x) refl ○ +-identityˡ x

·-identityʳ : ∀ (x : Γ ⇒ N) → x · one ≈ x
·-identityʳ x = ·-comm x one ○ ·-identityˡ x

·-distribˡ : ∀ (x y z : Γ ⇒ N) → x · (y + z) ≈ x · y + x · z
·-distribˡ x y z = ⟺ (·-cong project₁ (+-cong project₂ refl)) ○ by-rec {A = N × N}
  (λ b n → π₁ ∘ b · (π₂ ∘ b + n)) (λ b n → π₁ ∘ b · π₂ ∘ b + π₁ ∘ b · n)
  mul (add ∘ ⟨ π₂ , π₁ ∘ π₁ ⟩)
  (λ b n → ∘-op ○ ·-cong drop (∘-op ○ +-cong drop project₂))
  (λ b n → ∘-op ○ +-cong (∘-op ○ ·-cong drop drop) (∘-op ○ ·-cong drop project₂))
  (λ b → ·-cong refl (+-zeroʳ _) ○ (refl⟩∘⟨ g-η))
  (λ b n → ·-cong refl (+-sucʳ _ _) ○ ·-sucʳ _ _ ○ ⟺ (step-add π₁))
  (λ b → +-cong refl (·-zeroʳ _) ○ +-zeroʳ _ ○ (refl⟩∘⟨ g-η))
  (λ b n → +-cong refl (·-sucʳ _ _) ○ ⟺ (+-assoc _ _ _) ○ ⟺ (step-add π₁))
  ⟨ x , y ⟩ z ○ +-cong (·-cong project₁ project₂) (·-cong project₁ refl)

·-distribʳ : ∀ (x y z : Γ ⇒ N) → (y + z) · x ≈ y · x + z · x
·-distribʳ x y z = ·-comm _ _ ○ ·-distribˡ x y z ○ +-cong (·-comm x y) (·-comm x z)

·-assoc : ∀ (x y z : Γ ⇒ N) → (x · y) · z ≈ x · (y · z)
·-assoc x y z = ⟺ (·-cong (·-cong project₁ project₂) refl) ○ by-rec {A = N × N}
  (λ b n → (π₁ ∘ b · π₂ ∘ b) · n) (λ b n → π₁ ∘ b · (π₂ ∘ b · n))
  zero (add ∘ ⟨ π₂ , mul ∘ π₁ ⟩)
  (λ b n → ∘-op ○ ·-cong (∘-op ○ ·-cong drop drop) project₂)
  (λ b n → ∘-op ○ ·-cong drop (∘-op ○ ·-cong drop project₂))
  (λ b → ·-zeroʳ _ ○ ⟺ (∘-zero b))
  (λ b n → ·-sucʳ _ _ ○ +-cong refl (refl⟩∘⟨ g-η) ○ ⟺ (step-add mul))
  (λ b → ·-cong refl (·-zeroʳ _) ○ ·-zeroʳ _ ○ ⟺ (∘-zero b))
  (λ b n → ·-cong refl (·-sucʳ _ _) ○ ·-distribˡ _ _ _ ○ +-cong refl (refl⟩∘⟨ g-η)
         ○ ⟺ (step-add mul))
  ⟨ x , y ⟩ z ○ ·-cong project₁ (·-cong project₂ refl)

------------------------------------------------------------------------
-- The semiring of generalised elements

homSemiring : (Γ : Obj) → CommutativeSemiring ℓ e
homSemiring Γ = record
  { Carrier = Γ ⇒ N
  ; _≈_     = _≈_
  ; _+_     = _+_
  ; _*_     = _·_
  ; 0#      = zero
  ; 1#      = one
  ; isCommutativeSemiring = isCommutativeSemiringˡ record
    { +-isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = equiv ; ∙-cong = +-cong }
          ; assoc   = +-assoc }
        ; identity = +-identityˡ , +-zeroʳ }
      ; comm = +-comm }
    ; *-isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = equiv ; ∙-cong = ·-cong }
          ; assoc   = ·-assoc }
        ; identity = ·-identityˡ , ·-identityʳ }
      ; comm = ·-comm }
    ; distribʳ = ·-distribʳ
    ; zeroˡ    = ·-zeroˡ
    }
  }
  where open Biased (_≈_ {Γ} {N}) using (isCommutativeSemiringˡ)

precompose-isSemiringHomomorphism : ∀ (g : Δ ⇒ Γ) →
  IsSemiringHomomorphism (CommutativeSemiring.rawSemiring (homSemiring Γ))
                         (CommutativeSemiring.rawSemiring (homSemiring Δ)) (_∘ g)
precompose-isSemiringHomomorphism g = record
  { isNearSemiringHomomorphism = record
    { +-isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = ∘-resp-≈ˡ }
        ; homo              = λ x y → ∘-+ x y g
        }
      ; ε-homo = ∘-zero g
      }
    ; *-homo = λ x y → ∘-· x y g
    }
  ; 1#-homo = ∘-suc zero g ○ (refl⟩∘⟨ ∘-zero g)
  }

------------------------------------------------------------------------
-- Cancellation

suc-injective : ∀ {x y : Γ ⇒ N} → suc x ≈ suc y → x ≈ y
suc-injective {x = x} {y} eq = ⟺ (pred-suc x) ○ (refl⟩∘⟨ eq) ○ pred-suc y

suc-∸ : ∀ (x y : Γ ⇒ N) → suc x ∸ suc y ≈ x ∸ y
suc-∸ = by-rec {A = N} (λ a n → suc a ∸ suc n) (λ a n → a ∸ n) id (pred ∘ π₂)
  (λ a n → ∘-op ○ ∸-cong (∘-suc _ _ ○ (refl⟩∘⟨ project₁)) (∘-suc _ _ ○ (refl⟩∘⟨ project₂)))
  (λ a n → op-nat)
  (λ a → ∸-sucʳ _ _ ○ (refl⟩∘⟨ ∸-zeroʳ _) ○ pred-suc a ○ ⟺ identityˡ)
  (λ a n → ∸-sucʳ _ _ ○ ⟺ step-pred)
  (λ a → ∸-zeroʳ a ○ ⟺ identityˡ) (λ a n → ∸-sucʳ _ _ ○ ⟺ step-pred)

+-∸ : ∀ (x y : Γ ⇒ N) → (x + y) ∸ y ≈ x
+-∸ = by-rec {A = N} (λ a n → (a + n) ∸ n) (λ a n → a) id π₂
  (λ a n → ∘-op ○ ∸-cong op-nat project₂) (λ a n → project₁)
  (λ a → ∸-zeroʳ _ ○ +-zeroʳ a ○ ⟺ identityˡ)
  (λ a n → ∸-cong (+-sucʳ a n) refl ○ suc-∸ _ _ ○ ⟺ project₂)
  (λ a → ⟺ identityˡ) (λ a n → ⟺ project₂)

+-cancelʳ : ∀ {x y : Γ ⇒ N} {z : Γ ⇒ N} → x + z ≈ y + z → x ≈ y
+-cancelʳ {x = x} {y} {z} eq = ⟺ (+-∸ x z) ○ ∸-cong eq refl ○ +-∸ y z

∸-+-comm : ∀ (x y z : Γ ⇒ N) → x ∸ y ∸ z ≈ x ∸ (y + z)
∸-+-comm x y z = ⟺ (∸-cong (∸-cong project₁ project₂) refl) ○ by-rec {A = N × N}
  (λ b n → (π₁ ∘ b ∸ π₂ ∘ b) ∸ n) (λ b n → π₁ ∘ b ∸ (π₂ ∘ b + n)) monus (pred ∘ π₂)
  (λ b n → ∘-op ○ ∸-cong (∘-op ○ ∸-cong drop drop) project₂)
  (λ b n → ∘-op ○ ∸-cong drop (∘-op ○ +-cong drop project₂))
  (λ b → ∸-zeroʳ _ ○ (refl⟩∘⟨ g-η)) (λ b n → ∸-sucʳ _ _ ○ ⟺ step-pred)
  (λ b → ∸-cong refl (+-zeroʳ _) ○ (refl⟩∘⟨ g-η))
  (λ b n → ∸-cong refl (+-sucʳ _ _) ○ ∸-sucʳ _ _ ○ ⟺ step-pred)
  ⟨ x , y ⟩ z ○ ∸-cong project₁ (+-cong project₂ refl)

