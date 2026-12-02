{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The concrete Z = N + N of Categories.Object.Integers is an integers
-- object: an initial commutative ring object.
--
-- The map into a ring object R sends n ↦ n · 1 and negsuc n ↦ -((n+1) · 1).
-- It is a ring map because every integer is a difference a ⊖ b, which
-- it sends to (a · 1) - (b · 1).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Integers.Universal
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Algebra.Bundles using (AbelianGroup; CommutativeMonoid)
  renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.AbelianGroup as AbelianGroupProperties
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroupProperties
import Algebra.Properties.Ring as RingProperties

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

import Categories.Object.Integers
module ℤ = Categories.Object.Integers regular extensive pnno
module ℕ = ℤ.ℕ
open ℤ using (Z; fromℕ; ℤ; negᶻ; addᶻ; mulᶻ; _⊖_)
open ℕ using (cartesian; N; z; s)

open import Categories.Object.CommutativeRing cartesian
open import Categories.Object.NumberObjects cartesian pnno

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂; g-η; η) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique; !-unique₂)
open Cocartesian (Extensive.cocartesian extensive)
  using (i₁; i₂; [_,_]; inject₁; inject₂; []-cong₂; +-g-η)
open CommutativeRing⇒ using (arr; preserves-neg)

private
  variable
    Γ : Obj

  elim! : ∀ {X} {f : ⊤ ⇒ X} → f ∘ ! ≈ f
  elim! = (refl⟩∘⟨ !-unique id) ○ identityʳ

------------------------------------------------------------------------
-- In ℤ itself, n ↦ n · 1 is the inclusion of N, and negsuc n = -(n + 1).

fromℕᴿ-ℤ : fromℕᴿ ℤ ≈ fromℕ
fromℕᴿ-ℤ = ⟺ (fromℕᴿ-unique {ℤ} fromℕ ℤ.fromℕ-0 λ n →
  (refl⟩∘⟨ suc≈+1 n) ○ ℤ.fromℕ-+ n ℕ.one ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl ℤ.fromℕ-1))
  where
  suc≈+1 : ∀ {Γ} (n : Γ ⇒ N) → ℕ.suc n ≈ n ℕ.+ ℕ.one
  suc≈+1 n = ⟺ (ℕ.+-sucʳ n ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ n))

i₂≈-suc : i₂ ≈ negᶻ ∘ fromℕ ∘ s
i₂≈-suc = begin
  i₂                                         ≈⟨ identityʳ ⟨
  i₂ ∘ id                                    ≈⟨ ℤ.⊖-diag₂ ℕ.zero id ⟨
  ℕ.zero ⊖ (ℕ.suc id ℕ.+ ℕ.zero)             ≈⟨ ℤ.-‿diff _ _ ⟨
  negᶻ ∘ ((ℕ.suc id ℕ.+ ℕ.zero) ⊖ ℕ.zero)    ≈⟨ refl⟩∘⟨ ℤ.⊖-diag₁ ℕ.zero (ℕ.suc id) ⟩
  negᶻ ∘ i₁ ∘ s ∘ id                         ≈⟨ refl⟩∘⟨ refl⟩∘⟨ identityʳ ⟩
  negᶻ ∘ fromℕ ∘ s                           ∎

-- Every integer is a difference of naturals.
split : ∀ (x : Γ ⇒ Z) → x ≈ (π₁ ∘ ℤ.toDiff ∘ x) ⊖ (π₂ ∘ ℤ.toDiff ∘ x)
split x = ⟺ (pullˡ ℤ.fromDiff∘toDiff ○ identityˡ) ○ (refl⟩∘⟨ ⟺ g-η)

------------------------------------------------------------------------
-- The map into an arbitrary ring object

module _ (R : CommutativeRing) where
  open CommutativeRing R
    using (Carrier; add; mul; zero; one; neg; _+_; _·_; _-_; -_; 0#; 1#; homRing; ∘-+; ∘-·)

  private
    F : N ⇒ Carrier
    F = fromℕᴿ R

    +-cong′ : ∀ {a a′ b b′ : Γ ⇒ Carrier} → a ≈ a′ → b ≈ b′ → a + b ≈ a′ + b′
    +-cong′ p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

    ·-cong′ : ∀ {a a′ b b′ : Γ ⇒ Carrier} → a ≈ a′ → b ≈ b′ → a · b ≈ a′ · b′
    ·-cong′ p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

    -- The few ring identities needed, from stdlib's algebraic properties.
    module Alg (Γ : Obj) where
      open CommutativeRingᴬ (homRing Γ) public
        using (+-assoc; +-comm; +-identityˡ; +-identityʳ; -‿inverseʳ; -‿cong;
               distribˡ; distribʳ; *-identityʳ; zeroʳ; +-abelianGroup; ring)
      open AbelianGroupProperties +-abelianGroup public
        using (⁻¹-∙-comm; xyx⁻¹≈y; ⁻¹-anti-homo‿-)
      open CommutativeSemigroupProperties
        (CommutativeMonoid.commutativeSemigroup (AbelianGroup.commutativeMonoid +-abelianGroup))
        public using (interchange)
      open RingProperties ring public using (-‿distribˡ-*; -‿distribʳ-*)

    -- Stage-polymorphic versions of the laws used under binders.
    +-idˡ : ∀ (x : Γ ⇒ Carrier) → 0# + x ≈ x
    +-idˡ {Γ} = +-identityˡ where open Alg Γ
    +-idʳ : ∀ (x : Γ ⇒ Carrier) → x + 0# ≈ x
    +-idʳ {Γ} = +-identityʳ where open Alg Γ
    +-assocᴿ : ∀ (x y w : Γ ⇒ Carrier) → (x + y) + w ≈ x + (y + w)
    +-assocᴿ {Γ} = +-assoc where open Alg Γ
    ·-zeroʳ : ∀ (x : Γ ⇒ Carrier) → x · 0# ≈ 0#
    ·-zeroʳ {Γ} = zeroʳ where open Alg Γ
    ·-distribˡ : ∀ (x y w : Γ ⇒ Carrier) → x · (y + w) ≈ x · y + x · w
    ·-distribˡ {Γ} = distribˡ where open Alg Γ
    ·-idʳ : ∀ (x : Γ ⇒ Carrier) → x · 1# ≈ x
    ·-idʳ {Γ} = *-identityʳ where open Alg Γ

    id₁ : ∀ (x y : Γ ⇒ Carrier) → (x + y) - y ≈ x
    id₁ {Γ} x y = +-assoc x y (- y) ○ +-cong′ refl (-‿inverseʳ y) ○ +-identityʳ x
      where open Alg Γ

    id₂ : ∀ (x y : Γ ⇒ Carrier) → y - (x + y) ≈ - x
    id₂ {Γ} x y = +-cong′ refl (⟺ (⁻¹-∙-comm x y)) ○ ⟺ (+-assoc y (- x) (- y)) ○ xyx⁻¹≈y y (- x)
      where open Alg Γ

    id₃ : ∀ (a b c d : Γ ⇒ Carrier) → (a + c) - (b + d) ≈ (a - b) + (c - d)
    id₃ {Γ} a b c d = ⟺ (interchange a (- b) c (- d) ○ +-cong′ refl (⁻¹-∙-comm b d))
      where open Alg Γ

    id₄ : ∀ (a b c d : Γ ⇒ Carrier) → (a · c + b · d) - (a · d + b · c) ≈ (a - b) · (c - d)
    id₄ {Γ} a b c d = ⟺ (begin
      (a - b) · (c - d)                         ≈⟨ distribˡ (a - b) c (- d) ⟩
      (a - b) · c + (a - b) · (- d)             ≈⟨ +-cong′ (dist c) (⟺ (-‿distribʳ-* (a - b) d) ○ -‿cong (dist d)) ⟩
      (a · c - b · c) + - (a · d - b · d)       ≈⟨ +-cong′ refl (⁻¹-anti-homo‿- (a · d) (b · d)) ⟩
      (a · c - b · c) + (b · d - a · d)         ≈⟨ interchange (a · c) (- (b · c)) (b · d) (- (a · d)) ⟩
      (a · c + b · d) + (- (b · c) + - (a · d)) ≈⟨ +-cong′ refl (⁻¹-∙-comm (b · c) (a · d) ○ -‿cong (+-comm (b · c) (a · d))) ⟩
      (a · c + b · d) - (a · d + b · c)         ∎)
      where
      open Alg Γ
      dist : ∀ y → (a - b) · y ≈ a · y - b · y
      dist y = distribʳ y a (- b) ○ +-cong′ refl (⟺ (-‿distribˡ-* b y))

    -- n ↦ n · 1 is a semiring map.
    step-at : ∀ {Γ} {X : Obj} (a : Γ ⇒ X) (x : Γ ⇒ Carrier) →
              (add ∘ ⟨ π₂ , one ∘ ! ⟩) ∘ ⟨ a , x ⟩ ≈ x + 1#
    step-at a x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ !-unique₂))

    F-+ : ∀ (m n : Γ ⇒ N) → F ∘ (m ℕ.+ n) ≈ F ∘ m + F ∘ n
    F-+ = ℕ.by-rec (λ a n → F ∘ (a ℕ.+ n)) (λ a n → F ∘ a + F ∘ n)
      F (add ∘ ⟨ π₂ , one ∘ ! ⟩)
      (λ a n → pullʳ (ℕ.∘-+ _ _ _ ○ ℕ.+-cong project₁ project₂))
      (λ a n → ∘-+ _ _ _ ○ +-cong′ (pullʳ project₁) (pullʳ project₂))
      (λ a → refl⟩∘⟨ ℕ.+-zeroʳ a)
      (λ a n → (refl⟩∘⟨ ℕ.+-sucʳ a n) ○ fromℕᴿ-suc {R} _ ○ ⟺ (step-at a _))
      (λ a → +-cong′ refl (fromℕᴿ-zero {R}) ○ +-idʳ _)
      (λ a n → +-cong′ refl (fromℕᴿ-suc {R} n) ○ ⟺ (+-assocᴿ _ _ _) ○ ⟺ (step-at a _))

    F-· : ∀ (m n : Γ ⇒ N) → F ∘ (m ℕ.· n) ≈ F ∘ m · F ∘ n
    F-· = ℕ.by-rec (λ a n → F ∘ (a ℕ.· n)) (λ a n → F ∘ a · F ∘ n)
      (zero ∘ !) (add ∘ ⟨ π₂ , F ∘ π₁ ⟩)
      (λ a n → pullʳ (ℕ.∘-· _ _ _ ○ ℕ.·-cong project₁ project₂))
      (λ a n → ∘-· _ _ _ ○ ·-cong′ (pullʳ project₁) (pullʳ project₂))
      (λ a → (refl⟩∘⟨ ℕ.·-zeroʳ a) ○ fromℕᴿ-zero {R} ○ ⟺ (pullʳ !-unique₂))
      (λ a n → (refl⟩∘⟨ ℕ.·-sucʳ a n) ○ F-+ _ _ ○ ⟺ (h-at a _))
      (λ a → ·-cong′ refl (fromℕᴿ-zero {R}) ○ ·-zeroʳ _ ○ ⟺ (pullʳ !-unique₂))
      (λ a n → ·-cong′ refl (fromℕᴿ-suc {R} n)
             ○ ·-distribˡ _ _ _ ○ +-cong′ refl (·-idʳ _) ○ ⟺ (h-at a _))
      where
      h-at : ∀ {Γ} (a : Γ ⇒ N) (x : Γ ⇒ Carrier) → (add ∘ ⟨ π₂ , F ∘ π₁ ⟩) ∘ ⟨ a , x ⟩ ≈ x + F ∘ a
      h-at a x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ project₁))

  toRing : Z ⇒ Carrier
  toRing = [ F , neg ∘ F ∘ s ]

  -- A difference of naturals goes to the difference of their images.
  toRing-⊖ : ∀ (a b : Γ ⇒ N) → toRing ∘ (a ⊖ b) ≈ F ∘ a - F ∘ b
  toRing-⊖ a b = ⟺ assoc ○ (uv ⟩∘⟨refl) ○ v-at a b
    where
    v : N ×ᶜ N ⇒ Carrier
    v = add ∘ ⟨ F ∘ π₁ , neg ∘ F ∘ π₂ ⟩

    v-at : ∀ {Γ} (x y : Γ ⇒ N) → v ∘ ⟨ x , y ⟩ ≈ F ∘ x - F ∘ y
    v-at x y = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ (pullʳ project₂)))

    uv : toRing ∘ ℤ.fromDiff ≈ v
    uv = ℕ.by-diag₀
      (λ n d → assoc ○ (refl⟩∘⟨ ℤ.⊖-diag₁ n d) ○ pullˡ inject₁
             ○ ⟺ (v-at _ _ ○ +-cong′ (F-+ d n) refl ○ id₁ _ _))
      (λ n d → assoc ○ (refl⟩∘⟨ ℤ.⊖-diag₂ n d) ○ pullˡ inject₂ ○ assoc ○ (refl⟩∘⟨ assoc)
             ○ ⟺ (v-at _ _ ○ +-cong′ refl (refl⟩∘⟨ F-+ (ℕ.suc d) n) ○ id₂ _ _))

  private
    toRing-+ : ∀ (x y : Γ ⇒ Z) → toRing ∘ (x ℤ.+ y) ≈ toRing ∘ x + toRing ∘ y
    toRing-+ x y = begin
      toRing ∘ (x ℤ.+ y)                          ≈⟨ refl⟩∘⟨ refl⟩∘⟨ ⟨⟩-cong₂ (split x) (split y) ⟩
      toRing ∘ ((a ⊖ b) ℤ.+ (c ⊖ d))              ≈⟨ refl⟩∘⟨ ℤ.+-diff a b c d ⟩
      toRing ∘ ((a ℕ.+ c) ⊖ (b ℕ.+ d))            ≈⟨ toRing-⊖ _ _ ⟩
      F ∘ (a ℕ.+ c) - F ∘ (b ℕ.+ d)               ≈⟨ +-cong′ (F-+ a c) (refl⟩∘⟨ F-+ b d) ⟩
      (F ∘ a + F ∘ c) - (F ∘ b + F ∘ d)           ≈⟨ id₃ _ _ _ _ ⟩
      (F ∘ a - F ∘ b) + (F ∘ c - F ∘ d)           ≈⟨ +-cong′ (toRing-⊖ a b) (toRing-⊖ c d) ⟨
      toRing ∘ (a ⊖ b) + toRing ∘ (c ⊖ d)         ≈⟨ +-cong′ (refl⟩∘⟨ split x) (refl⟩∘⟨ split y) ⟨
      toRing ∘ x + toRing ∘ y                     ∎
      where
      a = π₁ ∘ ℤ.toDiff ∘ x
      b = π₂ ∘ ℤ.toDiff ∘ x
      c = π₁ ∘ ℤ.toDiff ∘ y
      d = π₂ ∘ ℤ.toDiff ∘ y

    toRing-· : ∀ (x y : Γ ⇒ Z) → toRing ∘ (x ℤ.· y) ≈ toRing ∘ x · toRing ∘ y
    toRing-· x y = begin
      toRing ∘ (x ℤ.· y)                                  ≈⟨ refl⟩∘⟨ refl⟩∘⟨ ⟨⟩-cong₂ (split x) (split y) ⟩
      toRing ∘ ((a ⊖ b) ℤ.· (c ⊖ d))                      ≈⟨ refl⟩∘⟨ ℤ.·-diff a b c d ⟩
      toRing ∘ ((a ℕ.· c ℕ.+ b ℕ.· d) ⊖ (a ℕ.· d ℕ.+ b ℕ.· c)) ≈⟨ toRing-⊖ _ _ ⟩
      F ∘ (a ℕ.· c ℕ.+ b ℕ.· d) - F ∘ (a ℕ.· d ℕ.+ b ℕ.· c)   ≈⟨ +-cong′ (sp a c b d) (refl⟩∘⟨ sp a d b c) ⟩
      (F ∘ a · F ∘ c + F ∘ b · F ∘ d) - (F ∘ a · F ∘ d + F ∘ b · F ∘ c) ≈⟨ id₄ _ _ _ _ ⟩
      (F ∘ a - F ∘ b) · (F ∘ c - F ∘ d)                   ≈⟨ ·-cong′ (toRing-⊖ a b) (toRing-⊖ c d) ⟨
      toRing ∘ (a ⊖ b) · toRing ∘ (c ⊖ d)                 ≈⟨ ·-cong′ (refl⟩∘⟨ split x) (refl⟩∘⟨ split y) ⟨
      toRing ∘ x · toRing ∘ y                             ∎
      where
      a = π₁ ∘ ℤ.toDiff ∘ x
      b = π₂ ∘ ℤ.toDiff ∘ x
      c = π₁ ∘ ℤ.toDiff ∘ y
      d = π₂ ∘ ℤ.toDiff ∘ y
      sp : ∀ (p q r t : Γ ⇒ N) → F ∘ (p ℕ.· q ℕ.+ r ℕ.· t) ≈ F ∘ p · F ∘ q + F ∘ r · F ∘ t
      sp p q r t = F-+ _ _ ○ +-cong′ (F-· p q) (F-· r t)

    -- F at the global element zero, and at one.
    F-z : F ∘ z ≈ zero
    F-z = (refl⟩∘⟨ ⟺ elim!) ○ fromℕᴿ-zero {R} ○ elim!

    F-sz : F ∘ s ∘ z ≈ one
    F-sz = ⟺ elim! ○ assoc ○ (refl⟩∘⟨ assoc) ○ fromℕᴿ-suc {R} _
         ○ +-cong′ (fromℕᴿ-zero {R}) refl ○ +-idˡ _ ○ elim!

    intro-η : ∀ {X} {f : Z ×ᶜ Z ⇒ X} → f ≈ f ∘ ⟨ π₁ , π₂ ⟩
    intro-η = ⟺ ((refl⟩∘⟨ η) ○ identityʳ)

  toRing⇒ : CommutativeRing⇒ ℤ R
  toRing⇒ = record
    { arr           = toRing
    ; preserves-add = (refl⟩∘⟨ intro-η) ○ toRing-+ π₁ π₂
    ; preserves-mul = (refl⟩∘⟨ intro-η) ○ toRing-· π₁ π₂
    ; preserves-0   = pullˡ inject₁ ○ F-z
    ; preserves-1   = pullˡ inject₁ ○ F-sz
    }

  -- Any ring map out of ℤ agrees with toRing: both send i₁ n to n · 1
  -- (fromℕᴿ-natural, fromℕᴿ-ℤ), and i₂ n = -(i₁ (n+1)).
  toRing-unique : ∀ (f : CommutativeRing⇒ ℤ R) → arr f ≈ toRing
  toRing-unique f = ⟺ +-g-η ○ []-cong₂ e₁ e₂
    where
    e₁ : arr f ∘ i₁ ≈ F
    e₁ = (refl⟩∘⟨ ⟺ fromℕᴿ-ℤ) ○ fromℕᴿ-natural f

    e₂ : arr f ∘ i₂ ≈ neg ∘ F ∘ s
    e₂ = (refl⟩∘⟨ i₂≈-suc) ○ pullˡ (preserves-neg f) ○ assoc ○ (refl⟩∘⟨ pullˡ e₁)

isIntegers : IsIntegers ℤ
isIntegers = record
  { hom    = toRing⇒
  ; unique = λ {R} f g → toRing-unique R f ○ ⟺ (toRing-unique R g)
  }
