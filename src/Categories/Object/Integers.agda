{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The integers object Z = N + N in a regular extensive category with a
-- PNNO: i₁ n is n and i₂ n is -(n + 1).
--
-- No quotient is taken. Operations go through differences of naturals:
-- toDiff : Z ⇒ N × N picks the representative (n , 0) or (0 , n + 1),
-- fromDiff : N × N ⇒ Z normalises a - b by comparing a and b (a test
-- into 𝟚), and fromDiff ∘ toDiff = id. Two differences have the same
-- normal form iff a + d = c + b (fromDiff-≈), so ring laws on Z follow
-- from semiring laws on N. Z is a commutative ring object (M3), with a
-- decidable strict order.
--
-- Order lemmas: ≤-trans, monotonicity of +, − and · by a non-negative
-- factor (·-mono-≤-nonneg); apartness (#-irrefl, #-sym, #-tight, ...);
-- absolute value and sign (abs-neg, abs-·, sgn-sq).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Integers
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver
import Algebra.Bundles as Alg
import Algebra.Properties.Ring as RingProperties

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ; cancelˡ)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive

import Categories.Object.NaturalNumbers.Order
module ℕ = Categories.Object.NaturalNumbers.Order regular extensive pnno
open ℕ using (cartesian; N; z; s; 𝟚; true; false; if_then_else_; not; trueₛ)

open import Categories.Object.CommutativeRing cartesian

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; swap; _⁂_; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; g-η; swap∘⟨⟩)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open Cocartesian (Extensive.cocartesian extensive) using (i₁; i₂; [_,_]; inject₁; inject₂; ∘[]; []-cong₂; +-η; +-g-η) renaming (_+_ to _⊕_)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- The object and its normal forms

Z : Obj
Z = N ⊕ N

-- The inclusion of N, and n ↦ -(n + 1).
fromℕ : N ⇒ Z
fromℕ = i₁

negsuc : N ⇒ Z
negsuc = i₂

-- The canonical representative as a difference (a , b), meaning a - b.
toDiff : Z ⇒ N ×ᶜ N
toDiff = [ ⟨ id , ℕ.zero ⟩ , ⟨ ℕ.zero , s ⟩ ]

-- The normal form of a - b.
fromDiff : N ×ᶜ N ⇒ Z
fromDiff = if π₂ ℕ.≤? π₁ then i₁ ∘ (π₁ ℕ.∸ π₂) else (i₂ ∘ ℕ.pred ∘ (π₂ ℕ.∸ π₁))

-- The two components of the representative, at generalised elements.
dpos dneg : Γ ⇒ Z → Γ ⇒ N
dpos x = π₁ ∘ toDiff ∘ x
dneg x = π₂ ∘ toDiff ∘ x

------------------------------------------------------------------------
-- Normal forms

infix 6 _⊖_

-- The normal form of a - b, at generalised elements.
_⊖_ : (a b : Γ ⇒ N) → Γ ⇒ Z
a ⊖ b = fromDiff ∘ ⟨ a , b ⟩

private
  module NS (Γ : Obj) = Solver (ℕ.homSemiring Γ)

  ⊖-cong : ∀ {a a′ b b′ : Γ ⇒ N} → a ≈ a′ → b ≈ b′ → a ⊖ b ≈ a′ ⊖ b′
  ⊖-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

  ∘-⊖ : ∀ (a b : Γ ⇒ N) (g : Δ ⇒ Γ) → (a ⊖ b) ∘ g ≈ (a ∘ g) ⊖ (b ∘ g)
  ∘-⊖ a b g = pullʳ ⟨⟩∘

  ⊖-eval : ∀ (a b : Γ ⇒ N) →
           a ⊖ b ≈ if b ℕ.≤? a then i₁ ∘ (a ℕ.∸ b) else (i₂ ∘ ℕ.pred ∘ (b ℕ.∸ a))
  ⊖-eval a b = ℕ.∘-if _ _ _ _
    ○ ℕ.if-cong (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ project₂ project₁))
                (pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong project₁ project₂))
                (pullʳ (pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong project₂ project₁)))

  -- The two diagonal families: d + n - n = d and n - (d + 1 + n) = -(d + 1).
  fd-fam₁ : ∀ (n d : Γ ⇒ N) → (d ℕ.+ n) ⊖ n ≈ i₁ ∘ d
  fd-fam₁ n d = ⊖-eval _ _
    ○ ℕ.if-cong (ℕ.≤?-unfold ○ (refl⟩∘⟨ ℕ.∸-+ˡ-zero n d) ○ ℕ.isZero-zero) refl refl
    ○ ℕ.if-true _ _
    ○ (refl⟩∘⟨ ℕ.+-∸ d n)

  fd-fam₂ : ∀ (n d : Γ ⇒ N) → n ⊖ (ℕ.suc d ℕ.+ n) ≈ i₂ ∘ d
  fd-fam₂ n d = ⊖-eval _ _
    ○ ℕ.if-cong (ℕ.≤?-unfold ○ (refl⟩∘⟨ ℕ.+-∸ (ℕ.suc d) n) ○ ℕ.isZero-suc d) refl refl
    ○ ℕ.if-false _ _
    ○ (refl⟩∘⟨ ((refl⟩∘⟨ ℕ.+-∸ (ℕ.suc d) n) ○ ℕ.pred-suc d))

  dpos-cong : ∀ {x y : Γ ⇒ Z} → x ≈ y → dpos x ≈ dpos y
  dpos-cong p = refl⟩∘⟨ refl⟩∘⟨ p

  dneg-cong : ∀ {x y : Γ ⇒ Z} → x ≈ y → dneg x ≈ dneg y
  dneg-cong p = refl⟩∘⟨ refl⟩∘⟨ p

  dpos-i₁ : ∀ (d : Γ ⇒ N) → dpos (i₁ ∘ d) ≈ d
  dpos-i₁ d = (refl⟩∘⟨ pullˡ inject₁) ○ pullˡ project₁ ○ identityˡ

  dneg-i₁ : ∀ (d : Γ ⇒ N) → dneg (i₁ ∘ d) ≈ ℕ.zero
  dneg-i₁ d = (refl⟩∘⟨ pullˡ inject₁) ○ pullˡ project₂ ○ ℕ.∘-zero d

  dpos-i₂ : ∀ (d : Γ ⇒ N) → dpos (i₂ ∘ d) ≈ ℕ.zero
  dpos-i₂ d = (refl⟩∘⟨ pullˡ inject₂) ○ pullˡ project₁ ○ ℕ.∘-zero d

  dneg-i₂ : ∀ (d : Γ ⇒ N) → dneg (i₂ ∘ d) ≈ ℕ.suc d
  dneg-i₂ d = (refl⟩∘⟨ pullˡ inject₂) ○ pullˡ project₂

fromDiff∘toDiff : fromDiff ∘ toDiff ≈ id
fromDiff∘toDiff = ∘[] ○ []-cong₂ l r ○ +-η
  where
  l : id ⊖ ℕ.zero ≈ i₁
  l = ⊖-cong (⟺ (ℕ.+-zeroʳ id)) refl ○ fd-fam₁ ℕ.zero id ○ identityʳ
  r : ℕ.zero ⊖ s ≈ i₂
  r = ⊖-cong refl (⟺ (ℕ.+-zeroʳ (ℕ.suc id) ○ identityʳ)) ○ fd-fam₂ ℕ.zero id ○ identityʳ

private
  u v : N ×ᶜ N ⇒ N
  u = ℕ.add ∘ ⟨ π₁ ∘ toDiff ∘ fromDiff , π₂ ⟩
  v = ℕ.add ∘ ⟨ π₁ , π₂ ∘ toDiff ∘ fromDiff ⟩

  u-elt : ∀ (a b : Γ ⇒ N) → u ∘ ⟨ a , b ⟩ ≈ dpos (a ⊖ b) ℕ.+ b
  u-elt a b = pullʳ ⟨⟩∘ ○ ℕ.+-cong (assoc ○ (refl⟩∘⟨ assoc)) project₂

  v-elt : ∀ (a b : Γ ⇒ N) → v ∘ ⟨ a , b ⟩ ≈ a ℕ.+ dneg (a ⊖ b)
  v-elt a b = pullʳ ⟨⟩∘ ○ ℕ.+-cong project₁ (assoc ○ (refl⟩∘⟨ assoc))

  uv : u ≈ v
  uv = ℕ.by-diag₀
    (λ n d → u-elt _ _ ○ ℕ.+-cong (dpos-cong (fd-fam₁ n d) ○ dpos-i₁ d) refl
           ○ ⟺ (v-elt _ _ ○ ℕ.+-cong refl (dneg-cong (fd-fam₁ n d) ○ dneg-i₁ d) ○ ℕ.+-zeroʳ _))
    (λ n d → u-elt _ _ ○ ℕ.+-cong (dpos-cong (fd-fam₂ n d) ○ dpos-i₂ d) refl ○ ℕ.+-identityˡ _
           ○ ℕ.+-comm _ _
           ○ ⟺ (v-elt _ _ ○ ℕ.+-cong refl (dneg-cong (fd-fam₂ n d) ○ dneg-i₂ d)))

-- The representative of the normal form is an equal difference.
toDiff∘fromDiff : ∀ (a b : Γ ⇒ N) →
                  dpos (a ⊖ b) ℕ.+ b ≈ a ℕ.+ dneg (a ⊖ b)
toDiff∘fromDiff a b = ⟺ (u-elt a b) ○ (uv ⟩∘⟨refl) ○ v-elt a b

private
  -- Projections out of a parameter and a pair of naturals.
  q₁ : ∀ {Δ A} {k : Δ ⇒ A} {x y : Δ ⇒ N} → (π₁ ∘ π₂) ∘ ⟨ k , ⟨ x , y ⟩ ⟩ ≈ x
  q₁ = pullʳ project₂ ○ project₁
  q₂ : ∀ {Δ A} {k : Δ ⇒ A} {x y : Δ ⇒ N} → (π₂ ∘ π₂) ∘ ⟨ k , ⟨ x , y ⟩ ⟩ ≈ y
  q₂ = pullʳ project₂ ○ project₂

  -- Shifting both sides does not change the normal form.
  shift : ∀ (a b k : Γ ⇒ N) → (a ℕ.+ k) ⊖ (b ℕ.+ k) ≈ a ⊖ b
  shift a b k = ℕ.by-diag {A = N} (λ k x y → (x ℕ.+ k) ⊖ (y ℕ.+ k)) (λ _ x y → x ⊖ y)
    (λ _ _ _ → ∘-⊖ _ _ _ ○ ⊖-cong (ℕ.∘-+ _ _ _ ○ ℕ.+-cong q₁ project₁)
                                  (ℕ.∘-+ _ _ _ ○ ℕ.+-cong q₂ project₁))
    (λ _ _ _ → ∘-⊖ _ _ _ ○ ⊖-cong q₁ q₂)
    (λ k n d → ⊖-cong (ℕ.+-assoc d n k) refl ○ fd-fam₁ (n ℕ.+ k) d ○ ⟺ (fd-fam₁ n d))
    (λ k n d → ⊖-cong refl (ℕ.+-assoc (ℕ.suc d) n k) ○ fd-fam₂ (n ℕ.+ k) d ○ ⟺ (fd-fam₂ n d))
    k a b

  swap-mid : ∀ {Γ} (x y z : Γ ⇒ N) → (x ℕ.+ y) ℕ.+ z ≈ (x ℕ.+ z) ℕ.+ y
  swap-mid {Γ} = solve 3 (λ x y z → (x :+ y) :+ z := (x :+ z) :+ y) refl
    where open NS Γ

  inter : ∀ {Γ} (x y z w : Γ ⇒ N) → (x ℕ.+ y) ℕ.+ (z ℕ.+ w) ≈ (x ℕ.+ z) ℕ.+ (y ℕ.+ w)
  inter {Γ} = solve 4 (λ x y z w → (x :+ y) :+ (z :+ w) := (x :+ z) :+ (y :+ w)) refl
    where open NS Γ

⊖-≈ : ∀ {a b c d : Γ ⇒ N} → a ℕ.+ d ≈ c ℕ.+ b → a ⊖ b ≈ c ⊖ d
⊖-≈ {a = a} {b} {c} {d} h = ⟺ (shift a b d) ○ ⊖-cong h (ℕ.+-comm b d) ○ shift c d b

⊖-≈⁻ : ∀ {a b c d : Γ ⇒ N} → a ⊖ b ≈ c ⊖ d → a ℕ.+ d ≈ c ℕ.+ b
⊖-≈⁻ {a = a} {b} {c} {d} h = ℕ.+-cancelʳ q
  ( swap-mid a d q
  ○ ⟺ (ℕ.+-cong (toDiff∘fromDiff a b) refl)
  ○ swap-mid p b d
  ○ ℕ.+-cong (ℕ.+-cong (dpos-cong h) refl ○ toDiff∘fromDiff c d
              ○ ℕ.+-cong refl (dneg-cong (⟺ h))) refl
  ○ swap-mid c q b )
  where
  p = dpos (a ⊖ b)
  q = dneg (a ⊖ b)

-- The normal form identifies exactly the equal differences.
fromDiff-≈ : ∀ {a b c d : Γ ⇒ N} →
             fromDiff ∘ ⟨ a , b ⟩ ≈ fromDiff ∘ ⟨ c , d ⟩ ⇔ a ℕ.+ d ≈ c ℕ.+ b
fromDiff-≈ = mk⇔ ⊖-≈⁻ ⊖-≈

------------------------------------------------------------------------
-- The ring operations, point-free

addᶻ mulᶻ : Z ×ᶜ Z ⇒ Z
addᶻ = fromDiff ∘ ⟨ dpos π₁ ℕ.+ dpos π₂ , dneg π₁ ℕ.+ dneg π₂ ⟩
mulᶻ = fromDiff ∘ ⟨ dpos π₁ ℕ.· dpos π₂ ℕ.+ dneg π₁ ℕ.· dneg π₂
                  , dpos π₁ ℕ.· dneg π₂ ℕ.+ dneg π₁ ℕ.· dpos π₂ ⟩

negᶻ : Z ⇒ Z
negᶻ = fromDiff ∘ swap ∘ toDiff

zeroᶻ oneᶻ : ⊤ ⇒ Z
zeroᶻ = i₁ ∘ z
oneᶻ  = i₁ ∘ s ∘ z

private
  infixl 7 _·′_
  infixl 6 _+′_

  _+′_ _·′_ : (x y : Γ ⇒ Z) → Γ ⇒ Z
  x +′ y = addᶻ ∘ ⟨ x , y ⟩
  x ·′ y = mulᶻ ∘ ⟨ x , y ⟩

  -′_ : Γ ⇒ Z → Γ ⇒ Z
  -′ x = negᶻ ∘ x

  ∙-cong : ∀ {op : Z ×ᶜ Z ⇒ Z} {x x′ y y′ : Γ ⇒ Z} →
           x ≈ x′ → y ≈ y′ → op ∘ ⟨ x , y ⟩ ≈ op ∘ ⟨ x′ , y′ ⟩
  ∙-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

  at₁ : ∀ {A B} {g : A ⇒ B} {h : Z ⇒ A} {x y : Γ ⇒ Z} → (g ∘ h ∘ π₁) ∘ ⟨ x , y ⟩ ≈ g ∘ h ∘ x
  at₁ = assoc ○ (refl⟩∘⟨ pullʳ project₁)

  at₂ : ∀ {A B} {g : A ⇒ B} {h : Z ⇒ A} {x y : Γ ⇒ Z} → (g ∘ h ∘ π₂) ∘ ⟨ x , y ⟩ ≈ g ∘ h ∘ y
  at₂ = assoc ○ (refl⟩∘⟨ pullʳ project₂)

  -- Every element is the normal form of its representative.
  repr : ∀ (x : Γ ⇒ Z) → x ≈ dpos x ⊖ dneg x
  repr x = ⟺ ((refl⟩∘⟨ g-η) ○ cancelˡ fromDiff∘toDiff)

  add-elt : ∀ (x y : Γ ⇒ Z) → x +′ y ≈ (dpos x ℕ.+ dpos y) ⊖ (dneg x ℕ.+ dneg y)
  add-elt x y = ∘-⊖ _ _ _ ○ ⊖-cong (ℕ.∘-+ _ _ _ ○ ℕ.+-cong at₁ at₂)
                                   (ℕ.∘-+ _ _ _ ○ ℕ.+-cong at₁ at₂)

  mul-elt : ∀ (x y : Γ ⇒ Z) →
            x ·′ y ≈ (dpos x ℕ.· dpos y ℕ.+ dneg x ℕ.· dneg y)
                   ⊖ (dpos x ℕ.· dneg y ℕ.+ dneg x ℕ.· dpos y)
  mul-elt x y = ∘-⊖ _ _ _ ○ ⊖-cong (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-· _ _ _ ○ ℕ.·-cong at₁ at₂)
                                                          (ℕ.∘-· _ _ _ ○ ℕ.·-cong at₁ at₂))
                                   (ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-· _ _ _ ○ ℕ.·-cong at₁ at₂)
                                                          (ℕ.∘-· _ _ _ ○ ℕ.·-cong at₁ at₂))

  neg-elt : ∀ (x : Γ ⇒ Z) → -′ x ≈ dneg x ⊖ dpos x
  neg-elt x = assoc ○ (refl⟩∘⟨ (assoc ○ ⟨⟩∘))

  -- Semiring identities used below.
  respˡ-L : ∀ {Γ} (a b a′ b′ c d : Γ ⇒ N) →
    (a ℕ.· c ℕ.+ b ℕ.· d) ℕ.+ (a′ ℕ.· d ℕ.+ b′ ℕ.· c) ≈ (a ℕ.+ b′) ℕ.· c ℕ.+ (b ℕ.+ a′) ℕ.· d
  respˡ-L {Γ} = solve 6 (λ a b a′ b′ c d →
    (a :* c :+ b :* d) :+ (a′ :* d :+ b′ :* c) := (a :+ b′) :* c :+ (b :+ a′) :* d) refl
    where open NS Γ

  respˡ-R : ∀ {Γ} (a b a′ b′ c d : Γ ⇒ N) →
    (a′ ℕ.+ b) ℕ.· c ℕ.+ (b′ ℕ.+ a) ℕ.· d ≈ (a′ ℕ.· c ℕ.+ b′ ℕ.· d) ℕ.+ (a ℕ.· d ℕ.+ b ℕ.· c)
  respˡ-R {Γ} = solve 6 (λ a b a′ b′ c d →
    (a′ :+ b) :* c :+ (b′ :+ a) :* d := (a′ :* c :+ b′ :* d) :+ (a :* d :+ b :* c)) refl
    where open NS Γ

  respʳ-L : ∀ {Γ} (a b c d c′ d′ : Γ ⇒ N) →
    (a ℕ.· c ℕ.+ b ℕ.· d) ℕ.+ (a ℕ.· d′ ℕ.+ b ℕ.· c′) ≈ a ℕ.· (c ℕ.+ d′) ℕ.+ b ℕ.· (d ℕ.+ c′)
  respʳ-L {Γ} = solve 6 (λ a b c d c′ d′ →
    (a :* c :+ b :* d) :+ (a :* d′ :+ b :* c′) := a :* (c :+ d′) :+ b :* (d :+ c′)) refl
    where open NS Γ

  respʳ-R : ∀ {Γ} (a b c d c′ d′ : Γ ⇒ N) →
    a ℕ.· (c′ ℕ.+ d) ℕ.+ b ℕ.· (d′ ℕ.+ c) ≈ (a ℕ.· c′ ℕ.+ b ℕ.· d′) ℕ.+ (a ℕ.· d ℕ.+ b ℕ.· c)
  respʳ-R {Γ} = solve 6 (λ a b c d c′ d′ →
    a :* (c′ :+ d) :+ b :* (d′ :+ c) := (a :* c′ :+ b :* d′) :+ (a :* d :+ b :* c)) refl
    where open NS Γ

  ·-assoc-lem : ∀ {Γ} (a b c d e f : Γ ⇒ N) →
    (a ℕ.· c ℕ.+ b ℕ.· d) ℕ.· e ℕ.+ (a ℕ.· d ℕ.+ b ℕ.· c) ℕ.· f
      ≈ a ℕ.· (c ℕ.· e ℕ.+ d ℕ.· f) ℕ.+ b ℕ.· (c ℕ.· f ℕ.+ d ℕ.· e)
  ·-assoc-lem {Γ} = solve 6 (λ a b c d e f →
    (a :* c :+ b :* d) :* e :+ (a :* d :+ b :* c) :* f
      := a :* (c :* e :+ d :* f) :+ b :* (c :* f :+ d :* e)) refl
    where open NS Γ

  distrib-lem : ∀ {Γ} (a b c d e f : Γ ⇒ N) →
    a ℕ.· (b ℕ.+ c) ℕ.+ d ℕ.· (e ℕ.+ f) ≈ (a ℕ.· b ℕ.+ d ℕ.· e) ℕ.+ (a ℕ.· c ℕ.+ d ℕ.· f)
  distrib-lem {Γ} = solve 6 (λ a b c d e f →
    a :* (b :+ c) :+ d :* (e :+ f) := (a :* b :+ d :* e) :+ (a :* c :+ d :* f)) refl
    where open NS Γ

  -- Multiplication of differences respects equality of differences.
  ·-respˡ : ∀ {a b a′ b′ : Γ ⇒ N} (c d : Γ ⇒ N) → a ℕ.+ b′ ≈ a′ ℕ.+ b →
            (a ℕ.· c ℕ.+ b ℕ.· d) ⊖ (a ℕ.· d ℕ.+ b ℕ.· c)
              ≈ (a′ ℕ.· c ℕ.+ b′ ℕ.· d) ⊖ (a′ ℕ.· d ℕ.+ b′ ℕ.· c)
  ·-respˡ {a = a} {b} {a′} {b′} c d h = ⊖-≈
    ( respˡ-L a b a′ b′ c d
    ○ ℕ.+-cong (ℕ.·-cong h refl) (ℕ.·-cong (ℕ.+-comm b a′ ○ ⟺ h ○ ℕ.+-comm a b′) refl)
    ○ respˡ-R a b a′ b′ c d )

  ·-respʳ : ∀ (a b : Γ ⇒ N) {c d c′ d′ : Γ ⇒ N} → c ℕ.+ d′ ≈ c′ ℕ.+ d →
            (a ℕ.· c ℕ.+ b ℕ.· d) ⊖ (a ℕ.· d ℕ.+ b ℕ.· c)
              ≈ (a ℕ.· c′ ℕ.+ b ℕ.· d′) ⊖ (a ℕ.· d′ ℕ.+ b ℕ.· c′)
  ·-respʳ a b {c} {d} {c′} {d′} h = ⊖-≈
    ( respʳ-L a b c d c′ d′
    ○ ℕ.+-cong (ℕ.·-cong refl h) (ℕ.·-cong refl (ℕ.+-comm d c′ ○ ⟺ h ○ ℕ.+-comm c d′))
    ○ respʳ-R a b c d c′ d′ )

  +-diff′ : ∀ (a b c d : Γ ⇒ N) → (a ⊖ b) +′ (c ⊖ d) ≈ (a ℕ.+ c) ⊖ (b ℕ.+ d)
  +-diff′ a b c d = add-elt _ _ ○ ⊖-≈
    ( inter _ _ b d
    ○ ℕ.+-cong (toDiff∘fromDiff a b) (toDiff∘fromDiff c d)
    ○ inter a _ c _ )

  ·-diff′ : ∀ (a b c d : Γ ⇒ N) →
            (a ⊖ b) ·′ (c ⊖ d) ≈ (a ℕ.· c ℕ.+ b ℕ.· d) ⊖ (a ℕ.· d ℕ.+ b ℕ.· c)
  ·-diff′ a b c d = mul-elt _ _
    ○ ·-respˡ _ _ (toDiff∘fromDiff a b)
    ○ ·-respʳ a b (toDiff∘fromDiff c d)

  -‿diff′ : ∀ (a b : Γ ⇒ N) → -′ (a ⊖ b) ≈ b ⊖ a
  -‿diff′ a b = neg-elt _ ○ ⊖-≈
    (ℕ.+-comm _ a ○ ⟺ (toDiff∘fromDiff a b) ○ ℕ.+-comm _ b)

  0-diff : zeroᶻ ∘ ! ≈ ℕ.zero {Γ} ⊖ ℕ.zero
  0-diff = assoc ○ ⟺ (fd-fam₁ ℕ.zero ℕ.zero) ○ ⊖-cong (ℕ.+-zeroʳ _) refl

  1-diff : oneᶻ ∘ ! ≈ ℕ.one {Γ} ⊖ ℕ.zero
  1-diff = assoc ○ (refl⟩∘⟨ assoc) ○ ⟺ (fd-fam₁ ℕ.zero ℕ.one) ○ ⊖-cong (ℕ.+-zeroʳ _) refl

  laws : ElementLaws addᶻ mulᶻ zeroᶻ oneᶻ negᶻ
  laws = record
    { +-assoc = λ x y z →
        ∙-cong (∙-cong (repr x) (repr y) ○ +-diff′ _ _ _ _) (repr z) ○ +-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-assoc _ _ _) (ℕ.+-assoc _ _ _)
        ○ ⟺ (∙-cong (repr x) (∙-cong (repr y) (repr z) ○ +-diff′ _ _ _ _) ○ +-diff′ _ _ _ _)
    ; +-identityˡ = λ x →
        ∙-cong 0-diff (repr x) ○ +-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-identityˡ _) (ℕ.+-identityˡ _) ○ ⟺ (repr x)
    ; +-identityʳ = λ x →
        ∙-cong (repr x) 0-diff ○ +-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-zeroʳ _) (ℕ.+-zeroʳ _) ○ ⟺ (repr x)
    ; -‿inverseˡ = λ x →
        ∙-cong (neg-elt x) (repr x) ○ +-diff′ _ _ _ _
        ○ ⊖-≈ (ℕ.+-zeroʳ _ ○ ℕ.+-comm _ _ ○ ⟺ (ℕ.+-identityˡ _)) ○ ⟺ 0-diff
    ; -‿inverseʳ = λ x →
        ∙-cong (repr x) (neg-elt x) ○ +-diff′ _ _ _ _
        ○ ⊖-≈ (ℕ.+-zeroʳ _ ○ ℕ.+-comm _ _ ○ ⟺ (ℕ.+-identityˡ _)) ○ ⟺ 0-diff
    ; ·-assoc = λ x y z →
        ∙-cong (∙-cong (repr x) (repr y) ○ ·-diff′ _ _ _ _) (repr z) ○ ·-diff′ _ _ _ _
        ○ ⊖-cong (·-assoc-lem _ _ _ _ _ _) (·-assoc-lem _ _ _ _ _ _)
        ○ ⟺ (∙-cong (repr x) (∙-cong (repr y) (repr z) ○ ·-diff′ _ _ _ _) ○ ·-diff′ _ _ _ _)
    ; ·-identityˡ = λ x →
        ∙-cong 1-diff (repr x) ○ ·-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-cong (ℕ.·-identityˡ _) (ℕ.·-zeroˡ _) ○ ℕ.+-zeroʳ _)
                 (ℕ.+-cong (ℕ.·-identityˡ _) (ℕ.·-zeroˡ _) ○ ℕ.+-zeroʳ _)
        ○ ⟺ (repr x)
    ; ·-identityʳ = λ x →
        ∙-cong (repr x) 1-diff ○ ·-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-cong (ℕ.·-identityʳ _) (ℕ.·-zeroʳ _) ○ ℕ.+-zeroʳ _)
                 (ℕ.+-cong (ℕ.·-zeroʳ _) (ℕ.·-identityʳ _) ○ ℕ.+-identityˡ _)
        ○ ⟺ (repr x)
    ; +-comm = λ x y →
        ∙-cong (repr x) (repr y) ○ +-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-comm _ _) (ℕ.+-comm _ _)
        ○ ⟺ (∙-cong (repr y) (repr x) ○ +-diff′ _ _ _ _)
    ; ·-comm = λ x y →
        ∙-cong (repr x) (repr y) ○ ·-diff′ _ _ _ _
        ○ ⊖-cong (ℕ.+-cong (ℕ.·-comm _ _) (ℕ.·-comm _ _))
                 (ℕ.+-comm _ _ ○ ℕ.+-cong (ℕ.·-comm _ _) (ℕ.·-comm _ _))
        ○ ⟺ (∙-cong (repr y) (repr x) ○ ·-diff′ _ _ _ _)
    ; distribˡ = λ x y z →
        ∙-cong (repr x) (∙-cong (repr y) (repr z) ○ +-diff′ _ _ _ _) ○ ·-diff′ _ _ _ _
        ○ ⊖-cong (distrib-lem _ _ _ _ _ _) (distrib-lem _ _ _ _ _ _)
        ○ ⟺ (∙-cong (∙-cong (repr x) (repr y) ○ ·-diff′ _ _ _ _)
                    (∙-cong (repr x) (repr z) ○ ·-diff′ _ _ _ _)
             ○ +-diff′ _ _ _ _)
    }

isCommutativeRing : IsCommutativeRing Z
isCommutativeRing = fromElementLaws addᶻ mulᶻ zeroᶻ oneᶻ negᶻ laws

ℤ : CommutativeRing
ℤ = record { Carrier = Z ; isCommutativeRing = isCommutativeRing }

open CommutativeRing ℤ public
  using (_+_; _·_; -_; _-_; 0#; 1#; homRing; ∘-+; ∘-·; ∘--; ∘-0; ∘-1)

------------------------------------------------------------------------
-- Operations on normal forms (the working lemmas)

+-diff : ∀ (a b c d : Γ ⇒ N) →
         fromDiff ∘ ⟨ a , b ⟩ + fromDiff ∘ ⟨ c , d ⟩ ≈ fromDiff ∘ ⟨ a ℕ.+ c , b ℕ.+ d ⟩
+-diff = +-diff′

·-diff : ∀ (a b c d : Γ ⇒ N) →
         fromDiff ∘ ⟨ a , b ⟩ · fromDiff ∘ ⟨ c , d ⟩ ≈
         fromDiff ∘ ⟨ a ℕ.· c ℕ.+ b ℕ.· d , a ℕ.· d ℕ.+ b ℕ.· c ⟩
·-diff = ·-diff′

-‿diff : ∀ (a b : Γ ⇒ N) → - (fromDiff ∘ ⟨ a , b ⟩) ≈ fromDiff ∘ ⟨ b , a ⟩
-‿diff = -‿diff′

------------------------------------------------------------------------
-- N inside Z

private
  ι-diff : ∀ (m : Γ ⇒ N) → fromℕ ∘ m ≈ m ⊖ ℕ.zero
  ι-diff m = ⟺ (fd-fam₁ ℕ.zero m) ○ ⊖-cong (ℕ.+-zeroʳ m) refl

fromℕ-+ : ∀ (m n : Γ ⇒ N) → fromℕ ∘ (m ℕ.+ n) ≈ fromℕ ∘ m + fromℕ ∘ n
fromℕ-+ m n = ι-diff _ ○ ⊖-cong refl (⟺ (ℕ.+-zeroʳ ℕ.zero))
            ○ ⟺ (∙-cong (ι-diff m) (ι-diff n) ○ +-diff′ _ _ _ _)

fromℕ-· : ∀ (m n : Γ ⇒ N) → fromℕ ∘ (m ℕ.· n) ≈ fromℕ ∘ m · fromℕ ∘ n
fromℕ-· m n = ι-diff _
            ○ ⊖-cong (⟺ (ℕ.+-cong refl (ℕ.·-zeroˡ ℕ.zero) ○ ℕ.+-zeroʳ _))
                     (⟺ (ℕ.+-cong (ℕ.·-zeroʳ m) (ℕ.·-zeroˡ n) ○ ℕ.+-zeroʳ _))
            ○ ⟺ (∙-cong (ι-diff m) (ι-diff n) ○ ·-diff′ _ _ _ _)

fromℕ-0 : fromℕ ∘ ℕ.zero ≈ 0# {Γ}
fromℕ-0 = sym-assoc

fromℕ-1 : fromℕ ∘ ℕ.one ≈ 1# {Γ}
fromℕ-1 = ⟺ (assoc ○ (refl⟩∘⟨ assoc))

fromℕ-injective : ∀ {m n : Γ ⇒ N} → fromℕ ∘ m ≈ fromℕ ∘ n → m ≈ n
fromℕ-injective {m = m} {n} h = ⟺ (dpos-i₁ m) ○ dpos-cong h ○ dpos-i₁ n

------------------------------------------------------------------------
-- Order: x < y iff y - x is positive, i.e. of the form fromℕ (n + 1).

pos? nonneg? : Z ⇒ 𝟚
pos?    = [ not ℕ.isZero , false ]
nonneg? = [ true , false ]

<ₛ ≤ₛ′ : Sub (Z ×ᶜ Z)
<ₛ  = (pos? ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩) ^* trueₛ
≤ₛ′ = (nonneg? ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩) ^* trueₛ

infix 4 _<_ _≤_

_<_ _≤_ : (x y : Γ ⇒ Z) → Set _
x < y = ⟨ x , y ⟩ ⊩ <ₛ
x ≤ y = ⟨ x , y ⟩ ⊩ ≤ₛ′

infix 4 _#_

#ₛ : Sub (Z ×ᶜ Z)
#ₛ = <ₛ ∨ₛ (swap ^* <ₛ)

-- Apartness: locally x < y or y < x.
_#_ : (x y : Γ ⇒ Z) → Set _
x # y = ⟨ x , y ⟩ ⊩ #ₛ

------------------------------------------------------------------------
-- The tests on normal forms

pos?-diff : ∀ (a b : Γ ⇒ N) → pos? ∘ (a ⊖ b) ≈ b ℕ.<? a
pos?-diff a b = sym-assoc ○ (uv′ ⟩∘⟨refl) ○ pullʳ swap∘⟨⟩
  where
  -- n < d + n iff d is not zero
  key : ∀ {Γ} (n d : Γ ⇒ N) →
        if ℕ.isZero ∘ d then false else true ≈ ℕ.isZero ∘ (ℕ.suc n ℕ.∸ (d ℕ.+ n))
  key = ℕ.by-cases {A = N}
    (λ _ m → if ℕ.isZero ∘ m then false else true)
    (λ a m → ℕ.isZero ∘ (ℕ.suc a ℕ.∸ (m ℕ.+ a)))
    (λ _ _ → ℕ.∘-if _ _ _ _ ○ ℕ.if-cong (pullʳ project₂) (ℕ.∘-false _) (ℕ.∘-true _))
    (λ _ _ → pullʳ (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong (pullʳ project₁) (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₂ project₁)))
    (λ a → ℕ.if-cong ℕ.isZero-zero refl refl ○ ℕ.if-true _ _
         ○ ⟺ ((refl⟩∘⟨ (ℕ.∸-cong (⟺ (ℕ.+-sucˡ ℕ.zero a ○ (refl⟩∘⟨ ℕ.+-identityˡ a)))
                                  (ℕ.+-identityˡ a)
                        ○ ℕ.+-∸ (ℕ.suc ℕ.zero) a))
              ○ ℕ.isZero-suc ℕ.zero))
    (λ a m → ℕ.if-cong (ℕ.isZero-suc m) refl refl ○ ℕ.if-false _ _
           ○ ⟺ ((refl⟩∘⟨ (ℕ.∸-cong refl (ℕ.+-sucˡ m a) ○ ℕ.suc-∸ a (m ℕ.+ a) ○ ℕ.∸-+ˡ-zero a m))
                ○ ℕ.isZero-zero))

  uv′ : pos? ∘ fromDiff ≈ ℕ.lt? ∘ swap
  uv′ = ℕ.by-diag₀
    (λ n d → assoc ○ (refl⟩∘⟨ fd-fam₁ n d) ○ pullˡ inject₁ ○ ℕ.∘-if _ _ _ _
           ○ ℕ.if-cong refl (ℕ.∘-false d) (ℕ.∘-true d) ○ key n d
           ○ ⟺ (pullʳ swap∘⟨⟩ ○ ℕ.<?-unfold))
    (λ n d → assoc ○ (refl⟩∘⟨ fd-fam₂ n d) ○ pullˡ inject₂ ○ ℕ.∘-false d
           ○ ⟺ (pullʳ swap∘⟨⟩ ○ ℕ.<?-unfold
                ○ (refl⟩∘⟨ (ℕ.∸-cong (⟺ (ℕ.+-sucˡ (ℕ.suc d) n)) refl ○ ℕ.+-∸ (ℕ.suc (ℕ.suc d)) n))
                ○ ℕ.isZero-suc (ℕ.suc d)))

nonneg?-diff : ∀ (a b : Γ ⇒ N) → nonneg? ∘ (a ⊖ b) ≈ b ℕ.≤? a
nonneg?-diff a b = sym-assoc ○ (uv′ ⟩∘⟨refl) ○ pullʳ swap∘⟨⟩
  where
  uv′ : nonneg? ∘ fromDiff ≈ ℕ.le? ∘ swap
  uv′ = ℕ.by-diag₀
    (λ n d → assoc ○ (refl⟩∘⟨ fd-fam₁ n d) ○ pullˡ inject₁ ○ ℕ.∘-true d
           ○ ⟺ (pullʳ swap∘⟨⟩ ○ ℕ.≤?-unfold ○ (refl⟩∘⟨ ℕ.∸-+ˡ-zero n d) ○ ℕ.isZero-zero))
    (λ n d → assoc ○ (refl⟩∘⟨ fd-fam₂ n d) ○ pullˡ inject₂ ○ ℕ.∘-false d
           ○ ⟺ (pullʳ swap∘⟨⟩ ○ ℕ.≤?-unfold ○ (refl⟩∘⟨ ℕ.+-∸ (ℕ.suc d) n) ○ ℕ.isZero-suc d))

private
  <ᴺ-cancelʳ : ∀ {x y : Γ ⇒ N} (z : Γ ⇒ N) → x ℕ.+ z ℕ.< y ℕ.+ z → x ℕ.< y
  <ᴺ-cancelʳ {x = x} {y} z h = from ℕ.<⇔∸≈zero
    (⟺ (ℕ.+-∸-+ (ℕ.suc x) y z) ○ ℕ.∸-cong (ℕ.+-sucˡ x z) refl ○ to ℕ.<⇔∸≈zero h)

  <ᴺ-+ : ∀ {a b c d : Γ ⇒ N} → a ℕ.< b → c ℕ.< d → a ℕ.+ c ℕ.< b ℕ.+ d
  <ᴺ-+ {a = a} {b} {c} {d} p q = ℕ.<-trans (ℕ.+-mono-< c p)
    (ℕ.<-resp-≈ (ℕ.+-comm c b) (ℕ.+-comm d b) (ℕ.+-mono-< b q))

  -- x < x + (m + 1)
  <-+suc : ∀ (x m : Γ ⇒ N) → x ℕ.< x ℕ.+ ℕ.suc m
  <-+suc x m = from ℕ.<⇔suc≤ (from ℕ.≤-correct
    ( ℕ.+-cong refl ( ℕ.∸-cong (ℕ.+-sucʳ x m) refl ○ ℕ.suc-∸ (x ℕ.+ m) x
                    ○ ℕ.∸-cong (ℕ.+-comm x m) refl ○ ℕ.+-∸ m x)
    ○ ℕ.+-sucˡ x m ○ ⟺ (ℕ.+-sucʳ x m)))

  -- b < a gives a = b + (k + 1)
  <-split : ∀ {a b : Γ ⇒ N} → b ℕ.< a → a ≈ b ℕ.+ ℕ.suc (a ℕ.∸ ℕ.suc b)
  <-split {a = a} {b} h = ⟺ (to ℕ.≤-correct (to ℕ.<⇔suc≤ h))
                        ○ ℕ.+-sucˡ b _ ○ ⟺ (ℕ.+-sucʳ b _)

  test∘ : ∀ (t : Z ⇒ 𝟚) {x y : Γ ⇒ Z} {a b c d : Γ ⇒ N} → x ≈ a ⊖ b → y ≈ c ⊖ d →
          (t ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩) ∘ ⟨ x , y ⟩ ≈ t ∘ ((c ℕ.+ b) ⊖ (d ℕ.+ a))
  test∘ t hx hy = pullʳ (pullʳ ⟨⟩∘)
    ○ (refl⟩∘⟨ (∙-cong (project₂ ○ hy) (pullʳ project₁ ○ (refl⟩∘⟨ hx) ○ -‿diff′ _ _)
                ○ +-diff′ _ _ _ _))

-- The order on normal forms.
<-diff : ∀ {x y : Γ ⇒ Z} {a b c d : Γ ⇒ N} → x ≈ a ⊖ b → y ≈ c ⊖ d →
         x < y ⇔ a ℕ.+ d ℕ.< c ℕ.+ b
<-diff {x = x} {y} {a} {b} {c} {d} hx hy = mk⇔
  (λ p → ℕ.<-resp-≈ (ℕ.+-comm d a) refl
           (from ℕ.<?-correct (⟺ eq ○ to ℕ.⊩-true (to (⊩-^* {a = ⟨ x , y ⟩} T {trueₛ}) p))))
  (λ q → from (⊩-^* {a = ⟨ x , y ⟩} T {trueₛ})
           (from ℕ.⊩-true (eq ○ to ℕ.<?-correct (ℕ.<-resp-≈ (ℕ.+-comm a d) refl q))))
  where
  T = pos? ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩
  eq : T ∘ ⟨ x , y ⟩ ≈ (d ℕ.+ a) ℕ.<? (c ℕ.+ b)
  eq = test∘ pos? hx hy ○ pos?-diff _ _

≤-diff : ∀ {x y : Γ ⇒ Z} {a b c d : Γ ⇒ N} → x ≈ a ⊖ b → y ≈ c ⊖ d →
         x ≤ y ⇔ a ℕ.+ d ℕ.≤ c ℕ.+ b
≤-diff {x = x} {y} {a} {b} {c} {d} hx hy = mk⇔
  (λ p → ℕ.≤-resp-≈ (ℕ.+-comm d a) refl
           (from ℕ.≤?-correct (⟺ eq ○ to ℕ.⊩-true (to (⊩-^* {a = ⟨ x , y ⟩} T {trueₛ}) p))))
  (λ q → from (⊩-^* {a = ⟨ x , y ⟩} T {trueₛ})
           (from ℕ.⊩-true (eq ○ to ℕ.≤?-correct (ℕ.≤-resp-≈ (ℕ.+-comm a d) refl q))))
  where
  T = nonneg? ∘ addᶻ ∘ ⟨ π₂ , negᶻ ∘ π₁ ⟩
  eq : T ∘ ⟨ x , y ⟩ ≈ (d ℕ.+ a) ℕ.≤? (c ℕ.+ b)
  eq = test∘ nonneg? hx hy ○ nonneg?-diff _ _

private
  rep∘ : ∀ (x : Γ ⇒ Z) (g : Δ ⇒ Γ) → x ∘ g ≈ (dpos x ∘ g) ⊖ (dneg x ∘ g)
  rep∘ x g = (repr x ⟩∘⟨refl) ○ ∘-⊖ _ _ _

  <-repr : ∀ {x y : Γ ⇒ Z} → x < y ⇔ dpos x ℕ.+ dneg y ℕ.< dpos y ℕ.+ dneg x
  <-repr {x = x} {y} = <-diff (repr x) (repr y)

  ≤-repr : ∀ {x y : Γ ⇒ Z} → x ≤ y ⇔ dpos x ℕ.+ dneg y ℕ.≤ dpos y ℕ.+ dneg x
  ≤-repr {x = x} {y} = ≤-diff (repr x) (repr y)

  -- x < y at a stage g, from the representatives at the original stage.
  <-at : ∀ {x y : Γ ⇒ Z} (g : Δ ⇒ Γ) →
         (dpos x ℕ.+ dneg y) ∘ g ℕ.< (dpos y ℕ.+ dneg x) ∘ g → x ∘ g < y ∘ g
  <-at {x = x} {y} g h =
    from (<-diff (rep∘ x g) (rep∘ y g)) (ℕ.<-resp-≈ (ℕ.∘-+ _ _ _) (ℕ.∘-+ _ _ _) h)

  ≤-at : ∀ {x y : Γ ⇒ Z} (g : Δ ⇒ Γ) →
         (dpos x ℕ.+ dneg y) ∘ g ℕ.≤ (dpos y ℕ.+ dneg x) ∘ g → x ∘ g ≤ y ∘ g
  ≤-at {x = x} {y} g h =
    from (≤-diff (rep∘ x g) (rep∘ y g)) (ℕ.≤-resp-≈ (ℕ.∘-+ _ _ _) (ℕ.∘-+ _ _ _) h)

  pos-diff : ∀ {x : Γ ⇒ Z} {a b : Γ ⇒ N} → x ≈ a ⊖ b → 0# < x ⇔ b ℕ.< a
  pos-diff h = mk⇔
    (λ p → ℕ.<-resp-≈ (ℕ.+-identityˡ _) (ℕ.+-zeroʳ _) (to (<-diff 0-diff h) p))
    (λ q → from (<-diff 0-diff h) (ℕ.<-resp-≈ (⟺ (ℕ.+-identityˡ _)) (⟺ (ℕ.+-zeroʳ _)) q))

  trans-L : ∀ {Γ} (a b c d : Γ ⇒ N) → (a ℕ.+ b) ℕ.+ (c ℕ.+ d) ≈ (a ℕ.+ d) ℕ.+ (c ℕ.+ b)
  trans-L {Γ} = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ d) :+ (c :+ b)) refl
    where open NS Γ

  trans-R : ∀ {Γ} (b c e f : Γ ⇒ N) → (c ℕ.+ e) ℕ.+ (f ℕ.+ b) ≈ (f ℕ.+ e) ℕ.+ (c ℕ.+ b)
  trans-R {Γ} = solve 4 (λ b c e f → (c :+ e) :+ (f :+ b) := (f :+ e) :+ (c :+ b)) refl
    where open NS Γ

  pos-lem : ∀ {Γ} (n m k l : Γ ⇒ N) →
    (n ℕ.+ k) ℕ.· (m ℕ.+ l) ℕ.+ n ℕ.· m ≈ ((n ℕ.+ k) ℕ.· m ℕ.+ n ℕ.· (m ℕ.+ l)) ℕ.+ k ℕ.· l
  pos-lem {Γ} = solve 4 (λ n m k l →
    (n :+ k) :* (m :+ l) :+ n :* m := ((n :+ k) :* m :+ n :* (m :+ l)) :+ k :* l) refl
    where open NS Γ

  cancel-lem : ∀ {Γ} (a b c d n k : Γ ⇒ N) →
    (a ℕ.· (n ℕ.+ k) ℕ.+ b ℕ.· n) ℕ.+ (c ℕ.· n ℕ.+ d ℕ.· (n ℕ.+ k))
      ≈ (a ℕ.+ d) ℕ.· k ℕ.+ ((a ℕ.· n ℕ.+ b ℕ.· n) ℕ.+ (c ℕ.· n ℕ.+ d ℕ.· n))
  cancel-lem {Γ} = solve 6 (λ a b c d n k →
    (a :* (n :+ k) :+ b :* n) :+ (c :* n :+ d :* (n :+ k))
      := (a :+ d) :* k :+ ((a :* n :+ b :* n) :+ (c :* n :+ d :* n))) refl
    where open NS Γ

  #-intro : ∀ {x y : Γ ⇒ Z} (c : BinaryCover Γ) →
            x ∘ e₁ c < y ∘ e₁ c → y ∘ e₂ c < x ∘ e₂ c → x # y
  #-intro {x = x} {y} c l r = from (⊩-∨ {a = ⟨ x , y ⟩} {<ₛ} {swap ^* <ₛ})
    ( c , ⊩-resp-≈ (⟺ ⟨⟩∘) l
        , from (⊩-^* {a = ⟨ x , y ⟩ ∘ e₂ c} swap {<ₛ})
               (⊩-resp-≈ (⟺ ((refl⟩∘⟨ ⟨⟩∘) ○ swap∘⟨⟩)) r) )

  -- Distinct representatives give apart integers.
  #-from-≢ : ∀ (x y : Γ ⇒ Z) →
             (dpos x ℕ.+ dneg y) ℕ.≟ (dpos y ℕ.+ dneg x) ≈ false → x # y
  #-from-≢ x y ne = go (ℕ.compare D E)
    where
    D = dpos x ℕ.+ dneg y
    E = dpos y ℕ.+ dneg x
    go : Σ[ c ∈ BinaryCover _ ] (D ∘ e₁ c ℕ.< E ∘ e₁ c × E ∘ e₂ c ℕ.≤ D ∘ e₂ c) → x # y
    go (c , l , r) = #-intro c (<-at (e₁ c) l)
      (<-at (e₂ c) (ℕ.≤∧≢⇒< r (⟺ (pullʳ ⟨⟩∘) ○ (ne ⟩∘⟨refl) ○ ℕ.∘-false _)))

<-stable : ∀ {x y : Γ ⇒ Z} (g : Δ ⇒ Γ) → x < y → x ∘ g < y ∘ g
<-stable g p = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = <ₛ} g p)

<-irrefl : ∀ {x : Γ ⇒ Z} → x < x → IsInitial Γ
<-irrefl p = ℕ.<-irrefl (to <-repr p)

<-asym : ∀ {x y : Γ ⇒ Z} → x < y → y < x → IsInitial Γ
<-asym p q = ℕ.<-irrefl (ℕ.<-trans (to <-repr p) (to <-repr q))

<-trans : ∀ {x y z : Γ ⇒ Z} → x < y → y < z → x < z
<-trans {x = x} {y} {z} p q = from <-repr (<ᴺ-cancelʳ (dpos y ℕ.+ dneg y)
  (ℕ.<-resp-≈ (trans-L _ _ _ _) (trans-R _ _ _ _) (<ᴺ-+ (to <-repr p) (to <-repr q))))

≤-antisym : ∀ {x y : Γ ⇒ Z} → x ≤ y → y ≤ x → x ≈ y
≤-antisym {x = x} {y} p q =
  repr x ○ ⊖-≈ (ℕ.≤-antisym (to ≤-repr p) (to ≤-repr q)) ○ ⟺ (repr y)

-- Decidability: the stage splits into x < y and y ≤ x.
compare : ∀ (x y : Γ ⇒ Z) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
compare x y = go (ℕ.compare (dpos x ℕ.+ dneg y) (dpos y ℕ.+ dneg x))
  where
  go : Σ[ c ∈ BinaryCover _ ] ((dpos x ℕ.+ dneg y) ∘ e₁ c ℕ.< (dpos y ℕ.+ dneg x) ∘ e₁ c
                             × (dpos y ℕ.+ dneg x) ∘ e₂ c ℕ.≤ (dpos x ℕ.+ dneg y) ∘ e₂ c) →
       Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
  go (c , l , r) = c , <-at (e₁ c) l , ≤-at (e₂ c) r

-- Equality is decidable: the stage splits into x = y and x # y.
≟-split : ∀ (x y : Γ ⇒ Z) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c ≈ y ∘ e₁ c × x ∘ e₂ c # y ∘ e₂ c)
≟-split x y = go (ℕ.≟-split D E)
  where
  D = dpos x ℕ.+ dneg y
  E = dpos y ℕ.+ dneg x
  d∘ : ∀ {Δ} {f : N ×ᶜ N ⇒ N} {w : Γ ⇒ Z} {g : Δ ⇒ Γ} → (f ∘ toDiff ∘ w) ∘ g ≈ f ∘ toDiff ∘ w ∘ g
  d∘ = assoc ○ (refl⟩∘⟨ assoc)
  go : Σ[ c ∈ BinaryCover _ ] (D ∘ e₁ c ≈ E ∘ e₁ c × (D ∘ e₂ c ℕ.≟ E ∘ e₂ c ≈ false)) →
       Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c ≈ y ∘ e₁ c × x ∘ e₂ c # y ∘ e₂ c)
  go (c , eq , ne) =
    c , (rep∘ x (e₁ c) ○ ⊖-≈ (⟺ (ℕ.∘-+ _ _ _) ○ eq ○ ℕ.∘-+ _ _ _) ○ ⟺ (rep∘ y (e₁ c)))
      , #-from-≢ (x ∘ e₂ c) (y ∘ e₂ c)
          ((refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong d∘ d∘))
                             (⟺ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong d∘ d∘))) ○ ne)

0<1 : 0# {⊤} < 1#
0<1 = from (<-diff 0-diff 1-diff)
  (ℕ.<-resp-≈ (⟺ (ℕ.+-zeroʳ _)) (⟺ (ℕ.+-zeroʳ _)) ℕ.n<s)

+-mono-< : ∀ {x y : Γ ⇒ Z} (z : Γ ⇒ Z) → x < y → x + z < y + z
+-mono-< {x = x} {y} z p =
  from (<-diff (∙-cong (repr x) (repr z) ○ +-diff′ _ _ _ _)
               (∙-cong (repr y) (repr z) ○ +-diff′ _ _ _ _))
    (ℕ.<-resp-≈ (inter _ _ _ _) (inter _ _ _ _)
      (ℕ.+-mono-< (dpos z ℕ.+ dneg z) (to <-repr p)))

·-pos : ∀ {x y : Γ ⇒ Z} → 0# < x → 0# < y → 0# < x · y
·-pos {x = x} {y} p q =
  from (pos-diff (∙-cong (repr x) (repr y) ○ ·-diff′ _ _ _ _))
    (ℕ.<-resp-≈ (⟺ small) (⟺ big) (ℕ.<-resp-≈ refl (ℕ.+-cong refl (⟺ kl)) (<-+suc _ _)))
  where
  hx = <-split (to (pos-diff (repr x)) p)
  hy = <-split (to (pos-diff (repr y)) q)
  k = dpos x ℕ.∸ ℕ.suc (dneg x)
  l = dpos y ℕ.∸ ℕ.suc (dneg y)
  small = ℕ.+-cong (ℕ.·-cong hx refl) (ℕ.·-cong refl hy)
  big = ℕ.+-cong (ℕ.·-cong hx hy) refl ○ pos-lem _ _ _ _
  kl : ℕ.suc k ℕ.· ℕ.suc l ≈ ℕ.suc (ℕ.suc k ℕ.· l ℕ.+ k)
  kl = ℕ.·-sucʳ _ _ ○ ℕ.+-sucʳ _ _

-- Cancellation of a positive factor (needed for fractions).
·-cancel-pos : ∀ {x y c : Γ ⇒ Z} → 0# < c → x · c ≈ y · c → x ≈ y
·-cancel-pos {x = x} {y} {c} p h =
  repr x ○ ⊖-≈ (ℕ.·-cancelʳ k (ℕ.+-cancelʳ _
    ( ⟺ (cancel-lem _ _ _ _ _ _)
    ○ ⟺ (ℕ.+-cong (ℕ.+-cong (ℕ.·-cong refl hc) refl) (ℕ.+-cong refl (ℕ.·-cong refl hc)))
    ○ ⊖-≈⁻ (⟺ (∙-cong (repr x) (repr c) ○ ·-diff′ _ _ _ _) ○ h
             ○ ∙-cong (repr y) (repr c) ○ ·-diff′ _ _ _ _)
    ○ ℕ.+-cong (ℕ.+-cong (ℕ.·-cong refl hc) refl) (ℕ.+-cong refl (ℕ.·-cong refl hc))
    ○ cancel-lem _ _ _ _ _ _
    ○ ℕ.+-cong refl (ℕ.+-comm _ _))))
  ○ ⟺ (repr y)
  where
  hc = <-split (to (pos-diff (repr c)) p)
  k = dpos c ℕ.∸ ℕ.suc (dneg c)

fromℕ-suc-pos : ∀ (n : Γ ⇒ N) → 0# < fromℕ ∘ ℕ.suc n
fromℕ-suc-pos n = from (pos-diff (ι-diff (ℕ.suc n)))
  (ℕ.<-resp-≈ refl (ℕ.+-identityˡ _) (<-+suc ℕ.zero n))

------------------------------------------------------------------------
-- More order: mixed transitivity, and multiplying by a positive

<-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ Z} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
<-resp-≈ p q = ⊩-resp-≈ (⟨⟩-cong₂ p q)

≤-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ Z} → x ≈ x′ → y ≈ y′ → x ≤ y → x′ ≤ y′
≤-resp-≈ p q = ⊩-resp-≈ (⟨⟩-cong₂ p q)

≤-stable : ∀ {x y : Γ ⇒ Z} (g : Δ ⇒ Γ) → x ≤ y → x ∘ g ≤ y ∘ g
≤-stable g p = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = ≤ₛ′} g p)

≤-refl : ∀ {x : Γ ⇒ Z} → x ≤ x
≤-refl = from ≤-repr ℕ.≤-refl

<⇒≤ : ∀ {x y : Γ ⇒ Z} → x < y → x ≤ y
<⇒≤ p = from ≤-repr (ℕ.<⇒≤ (to <-repr p))

private
  ≤<ᴺ-+ : ∀ {a b c d : Γ ⇒ N} → a ℕ.≤ b → c ℕ.< d → a ℕ.+ c ℕ.< b ℕ.+ d
  ≤<ᴺ-+ {b = b} {c} {d} p q = ℕ.≤-<-trans (ℕ.+-mono-≤ c p)
    (ℕ.<-resp-≈ (ℕ.+-comm c b) (ℕ.+-comm d b) (ℕ.+-mono-< b q))

  <≤ᴺ-+ : ∀ {a b c d : Γ ⇒ N} → a ℕ.< b → c ℕ.≤ d → a ℕ.+ c ℕ.< b ℕ.+ d
  <≤ᴺ-+ {b = b} {c} {d} p q = ℕ.<-≤-trans (ℕ.+-mono-< c p)
    (ℕ.≤-resp-≈ (ℕ.+-comm c b) (ℕ.+-comm d b) (ℕ.+-mono-≤ b q))

≤-<-trans : ∀ {x y z : Γ ⇒ Z} → x ≤ y → y < z → x < z
≤-<-trans {y = y} p q = from <-repr (<ᴺ-cancelʳ (dpos y ℕ.+ dneg y)
  (ℕ.<-resp-≈ (trans-L _ _ _ _) (trans-R _ _ _ _) (≤<ᴺ-+ (to ≤-repr p) (to <-repr q))))

<-≤-trans : ∀ {x y z : Γ ⇒ Z} → x < y → y ≤ z → x < z
<-≤-trans {y = y} p q = from <-repr (<ᴺ-cancelʳ (dpos y ℕ.+ dneg y)
  (ℕ.<-resp-≈ (trans-L _ _ _ _) (trans-R _ _ _ _) (<≤ᴺ-+ (to <-repr p) (to ≤-repr q))))

private
  module ZR (Γ : Obj) = Alg.CommutativeRing (homRing Γ)
  module ZP (Γ : Obj) = RingProperties (ZR.ring Γ)


  pos-stable : ∀ {c : Γ ⇒ Z} (g : Δ ⇒ Γ) → 0# < c → 0# < c ∘ g
  pos-stable g p = <-resp-≈ (∘-0 g) refl (<-stable g p)

·-mono-< : ∀ {x y c : Γ ⇒ Z} → 0# < c → x < y → x · c < y · c
·-mono-< {x = x} {y} {c} hc p =
  <-resp-≈ (+-identityˡ _) (+-assoc _ _ _ ○ +-cong refl (-‿inverseˡ _) ○ +-identityʳ _)
    (+-mono-< (x · c) (<-resp-≈ refl (distribʳ c y (- x) ○ +-cong refl (⟺ (-‿distribˡ-* x c)))
      (·-pos (<-resp-≈ (-‿inverseʳ x) refl (+-mono-< (- x) p)) hc)))
  where
  open ZR _ using (+-identityˡ; +-identityʳ; +-assoc; +-cong; -‿inverseˡ; -‿inverseʳ; distribʳ)
  open ZP _ using (-‿distribˡ-*)

·-mono-≤ : ∀ {x y c : Γ ⇒ Z} → 0# < c → x ≤ y → x · c ≤ y · c
·-mono-≤ {x = x} {y} {c} hc p = go (compare x y)
  where
  go : Σ[ k ∈ BinaryCover _ ] (x ∘ e₁ k < y ∘ e₁ k × y ∘ e₂ k ≤ x ∘ e₂ k) → x · c ≤ y · c
  go (k , l , r) = glue⟨⟩ {φ = ≤ₛ′} k
    (≤-resp-≈ (⟺ (∘-· _ _ _)) (⟺ (∘-· _ _ _)) (<⇒≤ (·-mono-< (pos-stable (e₁ k) hc) l)))
    (≤-resp-≈ (⟺ (∘-· _ _ _))
              (ZR.*-cong _ (≤-antisym (≤-stable (e₂ k) p) r) refl ○ ⟺ (∘-· _ _ _)) ≤-refl)

·-cancel-< : ∀ {x y c : Γ ⇒ Z} → 0# < c → x · c < y · c → x < y
·-cancel-< {x = x} {y} {c} hc p = go (compare x y)
  where
  go : Σ[ k ∈ BinaryCover _ ] (x ∘ e₁ k < y ∘ e₁ k × y ∘ e₂ k ≤ x ∘ e₂ k) → x < y
  go (k , l , r) = glue⟨⟩ {φ = <ₛ} k l (⊩-initial (<-irrefl (≤-<-trans
    (·-mono-≤ (pos-stable (e₂ k) hc) r)
    (<-resp-≈ (∘-· _ _ _) (∘-· _ _ _) (<-stable (e₂ k) p)))))

-- x ≤ y when y < x holds only at initial stages.
¬<⇒≤ : ∀ {x y : Γ ⇒ Z} → (∀ {Δ} (g : Δ ⇒ Γ) → y ∘ g < x ∘ g → IsInitial Δ) → x ≤ y
¬<⇒≤ {x = x} {y} h = go (compare y x)
  where
  go : Σ[ k ∈ BinaryCover _ ] (y ∘ e₁ k < x ∘ e₁ k × x ∘ e₂ k ≤ y ∘ e₂ k) → x ≤ y
  go (k , l , r) = glue⟨⟩ {φ = ≤ₛ′} k (⊩-initial (h (e₁ k) l)) r

------------------------------------------------------------------------
-- Transitivity of ≤, translation and negation

private
  ≤ᴺ-+ : ∀ {a b c d : Γ ⇒ N} → a ℕ.≤ b → c ℕ.≤ d → a ℕ.+ c ℕ.≤ b ℕ.+ d
  ≤ᴺ-+ {b = b} {c} {d} p q = ℕ.≤-trans (ℕ.+-mono-≤ c p)
    (ℕ.≤-resp-≈ (ℕ.+-comm c b) (ℕ.+-comm d b) (ℕ.+-mono-≤ b q))

≤-trans : ∀ {x y z : Γ ⇒ Z} → x ≤ y → y ≤ z → x ≤ z
≤-trans {y = y} p q = from ≤-repr (ℕ.+-cancelʳ-≤ (dpos y ℕ.+ dneg y)
  (ℕ.≤-resp-≈ (trans-L _ _ _ _) (trans-R _ _ _ _) (≤ᴺ-+ (to ≤-repr p) (to ≤-repr q))))

+-mono-≤ : ∀ {x y : Γ ⇒ Z} (z : Γ ⇒ Z) → x ≤ y → x + z ≤ y + z
+-mono-≤ {x = x} {y} z p =
  from (≤-diff (∙-cong (repr x) (repr z) ○ +-diff′ _ _ _ _)
               (∙-cong (repr y) (repr z) ○ +-diff′ _ _ _ _))
    (ℕ.≤-resp-≈ (inter _ _ _ _) (inter _ _ _ _)
      (ℕ.+-mono-≤ (dpos z ℕ.+ dneg z) (to ≤-repr p)))

neg-< : ∀ {x y : Γ ⇒ Z} → x < y → - y < - x
neg-< {x = x} {y} p = from (<-diff (neg-elt y) (neg-elt x))
  (ℕ.<-resp-≈ (ℕ.+-comm _ _) (ℕ.+-comm _ _) (to <-repr p))

neg-≤ : ∀ {x y : Γ ⇒ Z} → x ≤ y → - y ≤ - x
neg-≤ {x = x} {y} p = from (≤-diff (neg-elt y) (neg-elt x))
  (ℕ.≤-resp-≈ (ℕ.+-comm _ _) (ℕ.+-comm _ _) (to ≤-repr p))

<⇒0<- : ∀ {x y : Γ ⇒ Z} → x < y → 0# < y - x
<⇒0<- {x = x} p = <-resp-≈ (ZR.-‿inverseʳ _ x) refl (+-mono-< (- x) p)

≤⇒0≤- : ∀ {x y : Γ ⇒ Z} → x ≤ y → 0# ≤ y - x
≤⇒0≤- {x = x} p = ≤-resp-≈ (ZR.-‿inverseʳ _ x) refl (+-mono-≤ (- x) p)

------------------------------------------------------------------------
-- Multiplying by a nonnegative

-- Where c ≤ 0 as well, c = 0 and both sides vanish.
·-mono-≤-nonneg : ∀ {x y c : Γ ⇒ Z} → 0# ≤ c → x ≤ y → x · c ≤ y · c
·-mono-≤-nonneg {x = x} {y} {c} hc p = go (compare 0# c)
  where
  go : Σ[ k ∈ BinaryCover _ ] (0# ∘ e₁ k < c ∘ e₁ k × c ∘ e₂ k ≤ 0# ∘ e₂ k) → x · c ≤ y · c
  go (k , l , r) = glue⟨⟩ {φ = ≤ₛ′} k
    (≤-resp-≈ (⟺ (∘-· _ _ _)) (⟺ (∘-· _ _ _))
      (·-mono-≤ (<-resp-≈ (∘-0 _) refl l) (≤-stable (e₁ k) p)))
    (≤-resp-≈ (zero-at x ○ ⟺ (∘-· _ _ _)) (zero-at y ○ ⟺ (∘-· _ _ _)) ≤-refl)
    where
    c0 : c ∘ e₂ k ≈ 0#
    c0 = ≤-antisym r (≤-stable (e₂ k) hc) ○ ∘-0 _
    zero-at : ∀ (w : _ ⇒ Z) → 0# ≈ (w ∘ e₂ k) · (c ∘ e₂ k)
    zero-at w = ⟺ (ZR.*-cong _ refl c0 ○ ZR.zeroʳ _ _)

nonneg-· : ∀ {x y : Γ ⇒ Z} → 0# ≤ x → 0# ≤ y → 0# ≤ x · y
nonneg-· {y = y} hx hy = ≤-resp-≈ (ZR.zeroˡ _ y) refl (·-mono-≤-nonneg hy hx)

------------------------------------------------------------------------
-- Apartness

private
  #-elim : ∀ {x y : Γ ⇒ Z} → x # y →
           Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c < x ∘ e₂ c)
  #-elim {x = x} {y} p =
    let (c , l , r) = to (⊩-∨ {a = ⟨ x , y ⟩} {<ₛ} {swap ^* <ₛ}) p
    in c , ⊩-resp-≈ ⟨⟩∘ l
         , ⊩-resp-≈ ((refl⟩∘⟨ ⟨⟩∘) ○ swap∘⟨⟩)
             (to (⊩-^* {a = ⟨ x , y ⟩ ∘ e₂ c} swap {<ₛ}) r)

#-inl : ∀ {x y : Γ ⇒ Z} → x < y → x # y
#-inl = ⊩-∨₁ {φ = <ₛ} {swap ^* <ₛ}

#-inr : ∀ {x y : Γ ⇒ Z} → y < x → x # y
#-inr {x = x} {y} p = ⊩-∨₂ {φ = <ₛ} {swap ^* <ₛ}
  (from (⊩-^* {a = ⟨ x , y ⟩} swap {<ₛ}) (⊩-resp-≈ (⟺ swap∘⟨⟩) p))

#-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ Z} → x ≈ x′ → y ≈ y′ → x # y → x′ # y′
#-resp-≈ p q = ⊩-resp-≈ (⟨⟩-cong₂ p q)

#-stable : ∀ {x y : Γ ⇒ Z} (g : Δ ⇒ Γ) → x # y → x ∘ g # y ∘ g
#-stable g p = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = #ₛ} g p)

#-irrefl : ∀ {x : Γ ⇒ Z} → x # x → IsInitial Γ
#-irrefl p = let (c , l , r) = #-elim p in initial-glue c (<-irrefl l) (<-irrefl r)

#-sym : ∀ {x y : Γ ⇒ Z} → x # y → y # x
#-sym p = let (c , l , r) = #-elim p in glue⟨⟩ {φ = #ₛ} c (#-inr l) (#-inl r)

-- Tightness: x = y as soon as x # y holds only at initial stages.
#-tight : ∀ {x y : Γ ⇒ Z} → (∀ {Δ} (g : Δ ⇒ Γ) → x ∘ g # y ∘ g → IsInitial Δ) → x ≈ y
#-tight {x = x} {y} h =
  let (c , eq , ap) = ≟-split x y in ℕ.glue-≈ c eq (ℕ.initial-≈ (h (e₂ c) ap))

------------------------------------------------------------------------
-- Absolute value and sign, for normalising fractions.
abs : Z ⇒ N
abs = [ id , s ]

abs-fromℕ : ∀ (n : Γ ⇒ N) → abs ∘ fromℕ ∘ n ≈ n
abs-fromℕ n = pullˡ inject₁ ○ identityˡ

------------------------------------------------------------------------
-- The diagonal families, exported: d + n - n = d and n - (d + 1 + n) = -(d + 1).

⊖-diag₁ : ∀ (n d : Γ ⇒ N) → (d ℕ.+ n) ⊖ n ≈ i₁ ∘ d
⊖-diag₁ = fd-fam₁

⊖-diag₂ : ∀ (n d : Γ ⇒ N) → n ⊖ (ℕ.suc d ℕ.+ n) ≈ i₂ ∘ d
⊖-diag₂ = fd-fam₂

------------------------------------------------------------------------
-- Sign and absolute value

-- negsuc n is -(n + 1).
negsuc-≈ : ∀ (n : Γ ⇒ N) → i₂ ∘ n ≈ - (fromℕ ∘ ℕ.suc n)
negsuc-≈ n = ⟺ (⊖-diag₂ ℕ.zero n) ○ ⊖-cong refl (ℕ.+-zeroʳ (ℕ.suc n))
           ○ ⟺ (-‿diff (ℕ.suc n) ℕ.zero) ○ (refl⟩∘⟨ ⟺ (ι-diff (ℕ.suc n)))

-- The sign, +1 or -1 (+1 at zero).
sgn : Z ⇒ Z
sgn = [ 1# , - 1# ]

sgn-abs : ∀ (x : Γ ⇒ Z) → (sgn ∘ x) · (fromℕ ∘ abs ∘ x) ≈ x
sgn-abs x = (refl⟩∘⟨ ⟨⟩-cong₂ refl sym-assoc) ○ ⟺ (pullʳ ⟨⟩∘) ○ (m ⟩∘⟨refl) ○ identityˡ
  where
  open Alg.CommutativeRing (homRing N) using (*-identityˡ; ring)
  open RingProperties ring using (-‿distribˡ-*)
  c₁ : (mulᶻ ∘ ⟨ sgn , fromℕ ∘ abs ⟩) ∘ i₁ ≈ i₁
  c₁ = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ inject₁ (pullʳ inject₁ ○ identityʳ)) ○ *-identityˡ fromℕ
  c₂ : (mulᶻ ∘ ⟨ sgn , fromℕ ∘ abs ⟩) ∘ i₂ ≈ i₂
  c₂ = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ inject₂ (pullʳ inject₂))
     ○ ⟺ (-‿distribˡ-* 1# (fromℕ ∘ s)) ○ (refl⟩∘⟨ *-identityˡ (fromℕ ∘ s))
     ○ (refl⟩∘⟨ refl⟩∘⟨ ⟺ identityʳ) ○ ⟺ (negsuc-≈ id) ○ identityʳ
  m : mulᶻ ∘ ⟨ sgn , fromℕ ∘ abs ⟩ ≈ id
  m = ⟺ +-g-η ○ []-cong₂ c₁ c₂ ○ +-η

abs-⊖ : ∀ (a b : Γ ⇒ N) → abs ∘ (a ⊖ b) ≈ (a ℕ.∸ b) ℕ.+ (b ℕ.∸ a)
abs-⊖ a b = ℕ.by-diag {A = ⊤}
  (λ _ a b → abs ∘ (a ⊖ b)) (λ _ a b → (a ℕ.∸ b) ℕ.+ (b ℕ.∸ a))
  (λ t x y → assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ q₁ q₂)))))
  (λ t x y → ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong q₁ q₂) (ℕ.∘-∸ _ _ _ ○ ℕ.∸-cong q₂ q₁))
  (λ t n d → (refl⟩∘⟨ ⊖-diag₁ n d) ○ pullˡ inject₁ ○ identityˡ ○ ⟺ (ℕ.+-zeroʳ d)
           ○ ℕ.+-cong (⟺ (ℕ.+-∸ d n)) (⟺ (ℕ.∸-cong refl (ℕ.+-comm d n) ○ ℕ.∸-+-zero n d)))
  (λ t n d → (refl⟩∘⟨ ⊖-diag₂ n d) ○ pullˡ inject₂ ○ ⟺ (ℕ.+-identityˡ _)
           ○ ℕ.+-cong (⟺ (ℕ.∸-cong refl (ℕ.+-comm _ n) ○ ℕ.∸-+-zero n _)) (⟺ (ℕ.+-∸ (ℕ.suc d) n)))
  ! a b

-- |x · k| = |x| · k for a natural k.
abs-·ℕ : ∀ (x : Γ ⇒ Z) (k : Γ ⇒ N) → abs ∘ (x · fromℕ ∘ k) ≈ abs ∘ x ℕ.· k
abs-·ℕ x k = begin
  abs ∘ (x · fromℕ ∘ k)
    ≈⟨ refl⟩∘⟨ ((refl⟩∘⟨ ⟨⟩-cong₂ (repr x) (ι-diff k)) ○ ·-diff _ _ _ _ ○ ⊖-cong h₁ h₂) ⟩
  abs ∘ ((a ℕ.· k) ⊖ (b ℕ.· k))
    ≈⟨ abs-⊖ _ _ ⟩
  (a ℕ.· k ℕ.∸ b ℕ.· k) ℕ.+ (b ℕ.· k ℕ.∸ a ℕ.· k)
    ≈⟨ ℕ.+-cong (ℕ.∸-distribʳ-· a b k) (ℕ.∸-distribʳ-· b a k) ⟨
  (a ℕ.∸ b) ℕ.· k ℕ.+ (b ℕ.∸ a) ℕ.· k
    ≈⟨ ℕ.·-distribʳ k _ _ ⟨
  ((a ℕ.∸ b) ℕ.+ (b ℕ.∸ a)) ℕ.· k
    ≈⟨ ℕ.·-cong (⟺ (abs-⊖ a b) ○ (refl⟩∘⟨ ⟺ (repr x))) refl ⟩
  abs ∘ x ℕ.· k ∎
  where
  a = dpos x
  b = dneg x
  h₁ : a ℕ.· k ℕ.+ b ℕ.· ℕ.zero ≈ a ℕ.· k
  h₁ = ℕ.+-cong refl (ℕ.·-zeroʳ b) ○ ℕ.+-zeroʳ _
  h₂ : a ℕ.· ℕ.zero ℕ.+ b ℕ.· k ≈ b ℕ.· k
  h₂ = ℕ.+-cong (ℕ.·-zeroʳ a) refl ○ ℕ.+-identityˡ _

------------------------------------------------------------------------
-- Nonzero integers: a positive one is fromℕ (k + 1), a negative one
-- negsuc k, and either way |x| is a successor.

pos⇒suc : ∀ {x : Γ ⇒ Z} → 0# < x → x ≈ fromℕ ∘ ℕ.suc (dpos x ℕ.∸ ℕ.suc (dneg x))
pos⇒suc {x = x} p = repr x ○ ⊖-cong (h ○ ℕ.+-comm _ _) refl ○ ⊖-diag₁ (dneg x) _
  where
  h : dpos x ≈ dneg x ℕ.+ ℕ.suc (dpos x ℕ.∸ ℕ.suc (dneg x))
  h = <-split (to (pos-diff (repr x)) p)

neg⇒negsuc : ∀ {x : Γ ⇒ Z} → x < 0# →
             x ≈ i₂ ∘ (dpos (- x) ℕ.∸ ℕ.suc (dneg (- x)))
neg⇒negsuc {x = x} p = ⟺ (ZP.-‿involutive _ x) ○ (refl⟩∘⟨ pos⇒suc q) ○ ⟺ (negsuc-≈ _)
  where
  q : 0# < - x
  q = <-resp-≈ (ZR.-‿inverseʳ _ x) (ZR.+-identityˡ _ (- x)) (+-mono-< (- x) p)

pos⇒abs : ∀ {x : Γ ⇒ Z} → 0# < x → abs ∘ x ≈ ℕ.suc (dpos x ℕ.∸ ℕ.suc (dneg x))
pos⇒abs p = (refl⟩∘⟨ pos⇒suc p) ○ abs-fromℕ _

neg⇒abs : ∀ {x : Γ ⇒ Z} → x < 0# → abs ∘ x ≈ ℕ.suc (dpos (- x) ℕ.∸ ℕ.suc (dneg (- x)))
neg⇒abs p = (refl⟩∘⟨ neg⇒negsuc p) ○ pullˡ inject₂

-- sgn x · x = |x|.
sgn-· : ∀ (x : Γ ⇒ Z) → (sgn ∘ x) · x ≈ fromℕ ∘ abs ∘ x
sgn-· x = (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ identityˡ)) ○ ⟺ (pullʳ ⟨⟩∘) ○ (m ⟩∘⟨refl) ○ assoc
  where
  open Alg.CommutativeRing (homRing N) using (*-identityˡ; ring)
  open RingProperties ring using (-‿distribˡ-*; -‿involutive)
  c₁ : (mulᶻ ∘ ⟨ sgn , id ⟩) ∘ i₁ ≈ (fromℕ ∘ abs) ∘ i₁
  c₁ = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ inject₁ identityˡ) ○ *-identityˡ fromℕ
     ○ ⟺ (pullʳ inject₁ ○ identityʳ)
  c₂ : (mulᶻ ∘ ⟨ sgn , id ⟩) ∘ i₂ ≈ (fromℕ ∘ abs) ∘ i₂
  c₂ = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ inject₂ identityˡ)
     ○ ⟺ (-‿distribˡ-* 1# i₂) ○ (refl⟩∘⟨ *-identityˡ i₂)
     ○ (refl⟩∘⟨ (⟺ identityʳ ○ negsuc-≈ id)) ○ -‿involutive (fromℕ ∘ ℕ.suc id)
     ○ (refl⟩∘⟨ identityʳ) ○ ⟺ (pullʳ inject₂)
  m : mulᶻ ∘ ⟨ sgn , id ⟩ ≈ fromℕ ∘ abs
  m = ⟺ +-g-η ○ []-cong₂ c₁ c₂ ○ +-g-η

-- sgn x · sgn x = 1.
sgn-sq : ∀ (x : Γ ⇒ Z) → (sgn ∘ x) · (sgn ∘ x) ≈ 1#
sgn-sq x = ⟺ (pullʳ ⟨⟩∘) ○ (m ⟩∘⟨refl) ○ ∘-1 x
  where
  open Alg.CommutativeRing (homRing N) using (*-identityˡ; ring)
  open RingProperties ring using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive)
  c₁ : (mulᶻ ∘ ⟨ sgn , sgn ⟩) ∘ i₁ ≈ 1# ∘ i₁
  c₁ = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ inject₁ inject₁) ○ *-identityˡ 1# ○ ⟺ (∘-1 i₁)
  c₂ : (mulᶻ ∘ ⟨ sgn , sgn ⟩) ∘ i₂ ≈ 1# ∘ i₂
  c₂ = pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ inject₂ inject₂)
     ○ ⟺ (-‿distribˡ-* 1# (- 1#)) ○ (refl⟩∘⟨ ⟺ (-‿distribʳ-* 1# 1#))
     ○ -‿involutive (1# · 1#) ○ *-identityˡ 1# ○ ⟺ (∘-1 i₂)
  m : mulᶻ ∘ ⟨ sgn , sgn ⟩ ≈ 1#
  m = ⟺ +-g-η ○ []-cong₂ c₁ c₂ ○ +-g-η

-- |- x| = |x|.
abs-neg : ∀ (x : Γ ⇒ Z) → abs ∘ (- x) ≈ abs ∘ x
abs-neg x = (refl⟩∘⟨ neg-elt x) ○ abs-⊖ _ _ ○ ℕ.+-comm _ _ ○ ⟺ (abs-⊖ _ _) ○ (refl⟩∘⟨ ⟺ (repr x))

-- |x · y| = |x| · |y|: split y into a natural and a negated successor.
abs-· : ∀ (x y : Γ ⇒ Z) → abs ∘ (x · y) ≈ (abs ∘ x) ℕ.· (abs ∘ y)
abs-· {Γ} x y =
  let (c , n , m , hn , hm) = split-+ y
      F = fromℕ ∘ ℕ.suc m
  in ℕ.glue-≈ c (piece (e₁ c) (fromℕ ∘ n) n hn (λ w → refl) (abs-fromℕ n))
                (piece (e₂ c) (- F) (ℕ.suc m) (hm ○ negsuc-≈ m)
                       (λ w → (refl⟩∘⟨ ⟺ (ZP.-‿distribʳ-* _ w F)) ○ abs-neg (w · F))
                       (abs-neg F ○ abs-fromℕ (ℕ.suc m)))
  where
  -- On a piece where y is ±k, both sides are |x| · k.
  piece : ∀ {Δ} (g : Δ ⇒ Γ) (v : Δ ⇒ Z) (k : Δ ⇒ N) → y ∘ g ≈ v →
          (∀ (w : Δ ⇒ Z) → abs ∘ (w · v) ≈ abs ∘ (w · fromℕ ∘ k)) → abs ∘ v ≈ k →
          (abs ∘ (x · y)) ∘ g ≈ ((abs ∘ x) ℕ.· (abs ∘ y)) ∘ g
  piece g v k yv vk av =
    pullʳ (∘-· x y g) ○ (refl⟩∘⟨ ZR.*-cong _ refl yv) ○ vk (x ∘ g) ○ abs-·ℕ (x ∘ g) k
    ○ ⟺ (ℕ.∘-· _ _ g ○ ℕ.·-cong assoc (assoc ○ (refl⟩∘⟨ yv) ○ av))

------------------------------------------------------------------------
-- Archimedean: x < (dpos x + 1) · (k + 1) for every natural k.

private
  arch-lem : ∀ {Γ} (a k b : Γ ⇒ N) →
             a ℕ.+ ((a ℕ.· k ℕ.+ k) ℕ.+ b) ≈ ((a ℕ.· k ℕ.+ a) ℕ.+ k) ℕ.+ b
  arch-lem {Γ} = solve 3 (λ a k b →
    a :+ ((a :* k :+ k) :+ b) := ((a :* k :+ a) :+ k) :+ b) refl
    where open NS Γ

<-scaled : ∀ (x : Γ ⇒ Z) (k : Γ ⇒ N) → x < fromℕ ∘ ℕ.suc (dpos x) · fromℕ ∘ ℕ.suc k
<-scaled x k = <-resp-≈ refl (fromℕ-· _ _)
  (from (<-diff (repr x) (ι-diff _)) (ℕ.<-resp-≈ (⟺ (ℕ.+-zeroʳ a)) eq (<-+suc a m)))
  where
  a = dpos x
  b = dneg x
  m = (a ℕ.· k ℕ.+ k) ℕ.+ b
  eq : a ℕ.+ ℕ.suc m ≈ ℕ.suc a ℕ.· ℕ.suc k ℕ.+ b
  eq = ℕ.+-sucʳ a m ○ (refl⟩∘⟨ arch-lem a k b)
     ○ ⟺ (ℕ.+-cong (ℕ.·-sucˡ a (ℕ.suc k) ○ ℕ.+-cong (ℕ.·-sucʳ a k) refl ○ ℕ.+-sucʳ _ k) refl
          ○ ℕ.+-sucˡ _ b)
