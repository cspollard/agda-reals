{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Commutative ring objects in a cartesian category (Johnstone, Elephant
-- A1.1.3; Mac Lane–Moerdijk). Addition is an internal abelian group and
-- multiplication an internal commutative monoid, reusing agda-categories'
-- IsGroup and IsMonoid (over the cartesian monoidal structure).
--
-- By Yoneda, a ring object R is the same as a ring structure on every
-- hom-setoid Γ ⇒ R, natural in Γ. The laws below are therefore stated
-- point-free (as the definition), and then exported for generalised
-- elements x y : Γ ⇒ R, as a stdlib CommutativeRing on each hom-setoid.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)

module Categories.Object.CommutativeRing
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where

open import Level using (_⊔_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Properties.Group as GroupProperties
open import Data.Product.Base using (_,_)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cartesian.Monoidal using (module CartesianMonoidal)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Object.Monoid (CartesianMonoidal.monoidal cartesian) using (IsMonoid)
open import Categories.Object.Group cartesian using (IsGroup)
open import Categories.Internal.Term cartesian using (Term; ‵!; _⊚_; ‵⟨_,_⟩)

open import Categories.Morphism.Reasoning 𝒞

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (_×_; ⟨_,_⟩; π₁; π₂; _⁂_; swap; project₁; project₂; ⟨⟩-cong₂; ⟨⟩∘;
         ⁂∘⟨⟩; ⁂∘⁂; swap∘⟨⟩; assocˡ∘⟨⟩; g-η)
  renaming (η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)

private
  variable
    Γ Δ : Obj

  -- ! is natural.
  !∘ : ∀ (g : Δ ⇒ Γ) → ! ∘ g ≈ !
  !∘ g = ⟺ (!-unique (! ∘ g))

  ⁂-id : ∀ {A B} → id {A} ⁂ id {B} ≈ id
  ⁂-id = ⟨⟩-cong₂ identityˡ identityˡ ○ ⟨⟩-η

------------------------------------------------------------------------
-- The laws of a monoid object, read at generalised elements.

private
  module Elements {M : Obj} (m : IsMonoid M) where
    open IsMonoid m renaming (assoc to μ-assoc; identityˡ to μ-identityˡ; identityʳ to μ-identityʳ)

    infixl 6 _∙_
    _∙_ : (x y : Γ ⇒ M) → Γ ⇒ M
    x ∙ y = μ ∘ ⟨ x , y ⟩

    ε : Γ ⇒ M
    ε = η ∘ !

    ∙-cong : ∀ {x x′ y y′ : Γ ⇒ M} → x ≈ x′ → y ≈ y′ → x ∙ y ≈ x′ ∙ y′
    ∙-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

    ∙-assoc : ∀ (x y z : Γ ⇒ M) → (x ∙ y) ∙ z ≈ x ∙ (y ∙ z)
    ∙-assoc x y z = begin
      μ ∘ ⟨ μ ∘ ⟨ x , y ⟩ , z ⟩                 ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ ⟨
      μ ∘ ⟨ μ ∘ ⟨ x , y ⟩ , id ∘ z ⟩            ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
      μ ∘ (μ ⁂ id) ∘ ⟨ ⟨ x , y ⟩ , z ⟩          ≈⟨ pullˡ μ-assoc ⟩
      (μ ∘ (id ⁂ μ) ∘ assocˡ) ∘ ⟨ ⟨ x , y ⟩ , z ⟩ ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
      μ ∘ (id ⁂ μ) ∘ assocˡ ∘ ⟨ ⟨ x , y ⟩ , z ⟩ ≈⟨ refl⟩∘⟨ refl⟩∘⟨ assocˡ∘⟨⟩ ⟩
      μ ∘ (id ⁂ μ) ∘ ⟨ x , ⟨ y , z ⟩ ⟩          ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟩
      μ ∘ ⟨ id ∘ x , μ ∘ ⟨ y , z ⟩ ⟩            ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl ⟩
      μ ∘ ⟨ x , μ ∘ ⟨ y , z ⟩ ⟩                 ∎
      where open BinaryProducts (Cartesian.products cartesian) using (assocˡ)

    ∙-identityˡ : ∀ (x : Γ ⇒ M) → ε ∙ x ≈ x
    ∙-identityˡ x = begin
      μ ∘ ⟨ η ∘ ! , x ⟩           ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ ⟨
      μ ∘ ⟨ η ∘ ! , id ∘ x ⟩      ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
      μ ∘ (η ⁂ id) ∘ ⟨ ! , x ⟩    ≈⟨ pushˡ μ-identityˡ ⟨
      π₂ ∘ ⟨ ! , x ⟩              ≈⟨ project₂ ⟩
      x                           ∎

    ∙-identityʳ : ∀ (x : Γ ⇒ M) → x ∙ ε ≈ x
    ∙-identityʳ x = begin
      μ ∘ ⟨ x , η ∘ ! ⟩           ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl ⟨
      μ ∘ ⟨ id ∘ x , η ∘ ! ⟩      ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
      μ ∘ (id ⁂ η) ∘ ⟨ x , ! ⟩    ≈⟨ pushˡ μ-identityʳ ⟨
      π₁ ∘ ⟨ x , ! ⟩              ≈⟨ project₁ ⟩
      x                           ∎

    ∙-comm : μ ∘ swap ≈ μ → ∀ (x y : Γ ⇒ M) → x ∙ y ≈ y ∙ x
    ∙-comm comm x y = ⟺ (refl⟩∘⟨ swap∘⟨⟩) ○ pullˡ comm

    ∘-∙ : ∀ (x y : Γ ⇒ M) (g : Δ ⇒ Γ) → (x ∙ y) ∘ g ≈ x ∘ g ∙ y ∘ g
    ∘-∙ x y g = pullʳ ⟨⟩∘

    ∘-ε : ∀ (g : Δ ⇒ Γ) → ε ∘ g ≈ ε
    ∘-ε g = pullʳ (!∘ g)

------------------------------------------------------------------------
-- The structure

record IsCommutativeRing (R : Obj) : Set (ℓ ⊔ e) where
  field
    +-isGroup  : IsGroup R
    ·-isMonoid : IsMonoid R

  open IsGroup +-isGroup public using ()
    renaming (μ to add; η to zero; ι to neg; isMonoid to +-isMonoid;
              assoc to +-assoc; identityˡ to +-identityˡ; identityʳ to +-identityʳ;
              inverseˡ to -‿inverseˡ; inverseʳ to -‿inverseʳ)
  open IsMonoid ·-isMonoid public using ()
    renaming (μ to mul; η to one;
              assoc to ·-assoc; identityˡ to ·-identityˡ; identityʳ to ·-identityʳ)

  field
    +-comm   : add ∘ swap ≈ add
    ·-comm   : mul ∘ swap ≈ mul
    -- x · (y + z) = x · y + x · z, on R × (R × R)
    distribˡ : mul ∘ (id ⁂ add) ≈ add ∘ ⟨ mul ∘ (id ⁂ π₁) , mul ∘ (id ⁂ π₂) ⟩

  ----------------------------------------------------------------------
  -- Generalised elements

  infixl 7 _·_
  infixl 6 _+_ _-_
  infix  8 -_

  _+_ _·_ _-_ : (x y : Γ ⇒ R) → Γ ⇒ R
  x + y = add ∘ ⟨ x , y ⟩
  x · y = mul ∘ ⟨ x , y ⟩
  x - y = x + neg ∘ y

  -_ : Γ ⇒ R → Γ ⇒ R
  - x = neg ∘ x

  0# 1# : Γ ⇒ R
  0# = zero ∘ !
  1# = one ∘ !

  -- The same operations on terms (Categories.Internal.Term): ⟦ s ‵+ t ⟧
  -- is ⟦ s ⟧ + ⟦ t ⟧ definitionally, and so on.
  infixl 7 _‵·_
  infixl 6 _‵+_ _‵-_
  infix  8 ‵-_

  _‵+_ _‵·_ _‵-_ : ∀ {v} {V : Obj → Set v} (s t : Term V R) → Term V R
  s ‵+ t = add ⊚ ‵⟨ s , t ⟩
  s ‵· t = mul ⊚ ‵⟨ s , t ⟩
  s ‵- t = s ‵+ neg ⊚ t

  ‵-_ : ∀ {v} {V : Obj → Set v} → Term V R → Term V R
  ‵- t = neg ⊚ t

  ‵0 ‵1 : ∀ {v} {V : Obj → Set v} → Term V R
  ‵0 = ‵! zero
  ‵1 = ‵! one

  private
    module + = Elements (IsGroup.isMonoid +-isGroup)
    module · = Elements ·-isMonoid

  -inverseˡ : ∀ (x : Γ ⇒ R) → - x + x ≈ 0#
  -inverseˡ x = begin
    add ∘ ⟨ neg ∘ x , x ⟩          ≈⟨ refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ refl identityˡ) ⟨
    add ∘ ⟨ neg , id ⟩ ∘ x         ≈⟨ pushˡ -‿inverseˡ ⟨
    (zero ∘ !) ∘ x                 ≈⟨ pullʳ (!∘ x) ⟩
    zero ∘ !                       ∎

  distribˡₑ : ∀ (x y z : Γ ⇒ R) → x · (y + z) ≈ x · y + x · z
  distribˡₑ x y z = begin
    mul ∘ ⟨ x , add ∘ ⟨ y , z ⟩ ⟩                            ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl ⟨
    mul ∘ ⟨ id ∘ x , add ∘ ⟨ y , z ⟩ ⟩                       ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
    mul ∘ (id ⁂ add) ∘ ⟨ x , ⟨ y , z ⟩ ⟩                     ≈⟨ pullˡ distribˡ ⟩
    (add ∘ ⟨ mul ∘ (id ⁂ π₁) , mul ∘ (id ⁂ π₂) ⟩) ∘ ⟨ x , ⟨ y , z ⟩ ⟩
                                                             ≈⟨ pullʳ ⟨⟩∘ ⟩
    add ∘ ⟨ (mul ∘ (id ⁂ π₁)) ∘ ⟨ x , ⟨ y , z ⟩ ⟩
          , (mul ∘ (id ⁂ π₂)) ∘ ⟨ x , ⟨ y , z ⟩ ⟩ ⟩          ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ project₁))
                                                                                    (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ project₂)) ⟩
    add ∘ ⟨ mul ∘ ⟨ x , y ⟩ , mul ∘ ⟨ x , z ⟩ ⟩              ∎

  -- The ring of generalised elements at stage Γ.
  homRing : (Γ : Obj) → CommutativeRingᴬ ℓ e
  homRing Γ = record
    { Carrier           = Γ ⇒ R
    ; _≈_               = _≈_
    ; _+_               = _+_
    ; _*_               = _·_
    ; -_                = -_
    ; 0#                = 0#
    ; 1#                = 1#
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record
                { isMagma = record { isEquivalence = equiv ; ∙-cong = +.∙-cong }
                ; assoc   = +.∙-assoc
                }
              ; identity = +.∙-identityˡ , +.∙-identityʳ
              }
            ; inverse = -inverseˡ , λ x → +.∙-comm +-comm x (- x) ○ -inverseˡ x
            ; ⁻¹-cong = ∘-resp-≈ʳ
            }
          ; comm = +.∙-comm +-comm
          }
        ; *-cong     = ·.∙-cong
        ; *-assoc    = ·.∙-assoc
        ; *-identity = ·.∙-identityˡ , ·.∙-identityʳ
        ; distrib    = distribˡₑ , λ x y z →
            ·.∙-comm ·-comm (y + z) x ○ distribˡₑ x y z
            ○ +.∙-cong (·.∙-comm ·-comm x y) (·.∙-comm ·-comm x z)
        }
      ; *-comm = ·.∙-comm ·-comm
      }
    }

  -- Precomposition is a ring homomorphism (naturality in Γ).
  ∘-+ : ∀ (x y : Γ ⇒ R) (g : Δ ⇒ Γ) → (x + y) ∘ g ≈ x ∘ g + y ∘ g
  ∘-+ = +.∘-∙

  ∘-· : ∀ (x y : Γ ⇒ R) (g : Δ ⇒ Γ) → (x · y) ∘ g ≈ x ∘ g · y ∘ g
  ∘-· = ·.∘-∙

  ∘-- : ∀ (x : Γ ⇒ R) (g : Δ ⇒ Γ) → (- x) ∘ g ≈ - (x ∘ g)
  ∘-- x g = assoc

  ∘-− : ∀ (x y : Γ ⇒ R) (g : Δ ⇒ Γ) → (x - y) ∘ g ≈ x ∘ g - y ∘ g
  ∘-− x y g = ∘-+ x (- y) g ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (∘-- y g))

  ∘-0 : ∀ (g : Δ ⇒ Γ) → 0# ∘ g ≈ 0#
  ∘-0 = +.∘-ε

  ∘-1 : ∀ (g : Δ ⇒ Γ) → 1# ∘ g ≈ 1#
  ∘-1 = ·.∘-ε

  precompose-isRingHomomorphism : ∀ (g : Δ ⇒ Γ) →
    IsRingHomomorphism (CommutativeRingᴬ.rawRing (homRing Γ))
                       (CommutativeRingᴬ.rawRing (homRing Δ)) (_∘ g)
  precompose-isRingHomomorphism g = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = ∘-resp-≈ˡ }
            ; homo              = λ x y → ∘-+ x y g
            }
          ; ε-homo = ∘-0 g
          }
        ; *-homo = λ x y → ∘-· x y g
        }
      ; 1#-homo = ∘-1 g
      }
    ; -‿homo = λ x → ∘-- x g
    }

------------------------------------------------------------------------
-- Building a ring object from its laws at generalised elements (the
-- converse of the Yoneda reading above): it is enough to check them at
-- the generic elements, i.e. the projections.

module _ {R : Obj} (add mul : R × R ⇒ R) (zero one : ⊤ ⇒ R) (neg : R ⇒ R) where
  private
    infixl 7 _·_
    infixl 6 _+_
    _+_ _·_ : (x y : Γ ⇒ R) → Γ ⇒ R
    x + y = add ∘ ⟨ x , y ⟩
    x · y = mul ∘ ⟨ x , y ⟩

  record ElementLaws : Set (o ⊔ ℓ ⊔ e) where
    field
      +-assoc     : ∀ {Γ} (x y z : Γ ⇒ R) → (x + y) + z ≈ x + (y + z)
      +-identityˡ : ∀ {Γ} (x : Γ ⇒ R) → zero ∘ ! + x ≈ x
      +-identityʳ : ∀ {Γ} (x : Γ ⇒ R) → x + zero ∘ ! ≈ x
      -‿inverseˡ  : ∀ {Γ} (x : Γ ⇒ R) → neg ∘ x + x ≈ zero ∘ !
      -‿inverseʳ  : ∀ {Γ} (x : Γ ⇒ R) → x + neg ∘ x ≈ zero ∘ !
      ·-assoc     : ∀ {Γ} (x y z : Γ ⇒ R) → (x · y) · z ≈ x · (y · z)
      ·-identityˡ : ∀ {Γ} (x : Γ ⇒ R) → one ∘ ! · x ≈ x
      ·-identityʳ : ∀ {Γ} (x : Γ ⇒ R) → x · one ∘ ! ≈ x
      +-comm      : ∀ {Γ} (x y : Γ ⇒ R) → x + y ≈ y + x
      ·-comm      : ∀ {Γ} (x y : Γ ⇒ R) → x · y ≈ y · x
      distribˡ    : ∀ {Γ} (x y z : Γ ⇒ R) → x · (y + z) ≈ x · y + x · z

  fromElementLaws : ElementLaws → IsCommutativeRing R
  fromElementLaws laws = record
    { +-isGroup = record
      { isMonoid = monoid add zero L.+-assoc L.+-identityˡ L.+-identityʳ
      ; ι = neg
      ; inverseˡ = ⟺ (L.-‿inverseˡ id) ○ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)
      ; inverseʳ = ⟺ (L.-‿inverseʳ id) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl identityʳ)
      }
    ; ·-isMonoid = monoid mul one L.·-assoc L.·-identityˡ L.·-identityʳ
    ; +-comm = L.+-comm π₂ π₁ ○ elimʳ ⟨⟩-η
    ; ·-comm = L.·-comm π₂ π₁ ○ elimʳ ⟨⟩-η
    ; distribˡ = begin
        mul ∘ (id ⁂ add)
          ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ identityˡ (refl⟩∘⟨ ⟺ g-η) ⟩
        π₁ · (π₁ ∘ π₂ + π₂ ∘ π₂)
          ≈⟨ L.distribˡ π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ⟩
        π₁ · π₁ ∘ π₂ + π₁ · π₂ ∘ π₂
          ≈˘⟨ refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl) (refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl) ⟩
        add ∘ ⟨ mul ∘ (id ⁂ π₁) , mul ∘ (id ⁂ π₂) ⟩ ∎
    }
    where
    module L = ElementLaws laws

    -- the generic element of (R × R) × R
    gen : ⟨ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ⟩ , π₂ ⟩ ≈ id {(R × R) × R}
    gen = ⟨⟩-cong₂ g-η refl ○ ⟨⟩-η

    monoid : ∀ (μ : R × R ⇒ R) (η : ⊤ ⇒ R) →
      (∀ {Γ} (x y z : Γ ⇒ R) → μ ∘ ⟨ μ ∘ ⟨ x , y ⟩ , z ⟩ ≈ μ ∘ ⟨ x , μ ∘ ⟨ y , z ⟩ ⟩) →
      (∀ {Γ} (x : Γ ⇒ R) → μ ∘ ⟨ η ∘ ! , x ⟩ ≈ x) →
      (∀ {Γ} (x : Γ ⇒ R) → μ ∘ ⟨ x , η ∘ ! ⟩ ≈ x) →
      IsMonoid R
    monoid μ η as idˡ idʳ = record
      { μ = μ
      ; η = η
      ; assoc = begin
          μ ∘ (μ ⁂ id)                                   ≈⟨ introʳ gen ⟩
          (μ ∘ (μ ⁂ id)) ∘ ⟨ ⟨ x , y ⟩ , z ⟩              ≈⟨ pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ) ⟩
          μ ∘ ⟨ μ ∘ ⟨ x , y ⟩ , z ⟩                       ≈⟨ as x y z ⟩
          μ ∘ ⟨ x , μ ∘ ⟨ y , z ⟩ ⟩                       ≈˘⟨ refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ refl) ⟩
          μ ∘ (id ⁂ μ) ∘ ⟨ x , ⟨ y , z ⟩ ⟩                ≈˘⟨ refl⟩∘⟨ refl⟩∘⟨ assocˡ∘⟨⟩ ⟩
          μ ∘ (id ⁂ μ) ∘ _ ∘ ⟨ ⟨ x , y ⟩ , z ⟩            ≈⟨ refl⟩∘⟨ sym-assoc ⟩
          μ ∘ ((id ⁂ μ) ∘ _) ∘ ⟨ ⟨ x , y ⟩ , z ⟩          ≈⟨ sym-assoc ○ elimʳ gen ⟩
          μ ∘ (id ⁂ μ) ∘ _                               ∎
      ; identityˡ = ⟺ (idˡ π₂) ○ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ !-unique π₁) (⟺ identityˡ))
      ; identityʳ = ⟺ (idʳ π₁) ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ identityˡ) (refl⟩∘⟨ !-unique π₂))
      }
      where
      x y z : (R × R) × R ⇒ R
      x = π₁ ∘ π₁
      y = π₂ ∘ π₁
      z = π₂

record CommutativeRing : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier             : Obj
    isCommutativeRing : IsCommutativeRing Carrier

  open IsCommutativeRing isCommutativeRing public

------------------------------------------------------------------------
-- Homomorphisms

record CommutativeRing⇒ (R S : CommutativeRing) : Set (ℓ ⊔ e) where
  private
    module R = CommutativeRing R
    module S = CommutativeRing S
  field
    arr           : R.Carrier ⇒ S.Carrier
    preserves-add : arr ∘ R.add ≈ S.add ∘ (arr ⁂ arr)
    preserves-mul : arr ∘ R.mul ≈ S.mul ∘ (arr ⁂ arr)
    preserves-0   : arr ∘ R.zero ≈ S.zero
    preserves-1   : arr ∘ R.one ≈ S.one

  -- Negation is preserved automatically (inverses are unique).
  preserves-neg : arr ∘ R.neg ≈ S.neg ∘ arr
  preserves-neg = inverseˡ-unique (arr ∘ R.neg) arr (begin
    S.add ∘ ⟨ arr ∘ R.neg , arr ⟩           ≈⟨ refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityʳ) ⟨
    S.add ∘ (arr ⁂ arr) ∘ ⟨ R.neg , id ⟩    ≈⟨ pushˡ preserves-add ⟨
    (arr ∘ R.add) ∘ ⟨ R.neg , id ⟩          ≈⟨ pushʳ R.-‿inverseˡ ⟨
    arr ∘ R.zero ∘ !                        ≈⟨ pullˡ preserves-0 ⟩
    S.zero ∘ !                              ∎)
    where open GroupProperties (CommutativeRingᴬ.+-group (S.homRing R.Carrier))

  -- Postcomposition is a ring homomorphism at every stage.
  postcompose-isRingHomomorphism : ∀ Γ →
    IsRingHomomorphism (CommutativeRingᴬ.rawRing (R.homRing Γ))
                       (CommutativeRingᴬ.rawRing (S.homRing Γ)) (arr ∘_)
  postcompose-isRingHomomorphism Γ = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = ∘-resp-≈ʳ }
            ; homo              = λ x y → pullˡ preserves-add ○ pullʳ ⁂∘⟨⟩
            }
          ; ε-homo = pullˡ preserves-0
          }
        ; *-homo = λ x y → pullˡ preserves-mul ○ pullʳ ⁂∘⟨⟩
        }
      ; 1#-homo = pullˡ preserves-1
      }
    ; -‿homo = λ x → pullˡ preserves-neg ○ assoc
    }

id⇒ : ∀ {R} → CommutativeRing⇒ R R
id⇒ = record
  { arr           = id
  ; preserves-add = identityˡ ○ ⟺ (refl⟩∘⟨ ⁂-id ○ identityʳ)
  ; preserves-mul = identityˡ ○ ⟺ (refl⟩∘⟨ ⁂-id ○ identityʳ)
  ; preserves-0   = identityˡ
  ; preserves-1   = identityˡ
  }

_∘⇒_ : ∀ {R S T} → CommutativeRing⇒ S T → CommutativeRing⇒ R S → CommutativeRing⇒ R T
f ∘⇒ g = record
  { arr           = F.arr ∘ G.arr
  ; preserves-add = pullʳ G.preserves-add ○ pullˡ F.preserves-add ○ assoc ○ (refl⟩∘⟨ ⁂∘⁂)
  ; preserves-mul = pullʳ G.preserves-mul ○ pullˡ F.preserves-mul ○ assoc ○ (refl⟩∘⟨ ⁂∘⁂)
  ; preserves-0   = pullʳ G.preserves-0 ○ F.preserves-0
  ; preserves-1   = pullʳ G.preserves-1 ○ F.preserves-1
  }
  where
  module F = CommutativeRing⇒ f
  module G = CommutativeRing⇒ g

-- A homomorphism from its action on generalised elements.
module _ {R S : CommutativeRing} where
  private
    module R = CommutativeRing R
    module S = CommutativeRing S

  elementHom : ∀ (f : R.Carrier ⇒ S.Carrier) →
               (∀ {Γ} (x y : Γ ⇒ R.Carrier) → f ∘ (x R.+ y) ≈ f ∘ x S.+ f ∘ y) →
               (∀ {Γ} (x y : Γ ⇒ R.Carrier) → f ∘ (x R.· y) ≈ f ∘ x S.· f ∘ y) →
               f ∘ R.zero ≈ S.zero → f ∘ R.one ≈ S.one → CommutativeRing⇒ R S
  elementHom f h+ h· h0 h1 = record
    { arr           = f
    ; preserves-add = (refl⟩∘⟨ intro-η) ○ h+ π₁ π₂
    ; preserves-mul = (refl⟩∘⟨ intro-η) ○ h· π₁ π₂
    ; preserves-0   = h0
    ; preserves-1   = h1
    }
    where
    intro-η : ∀ {X} {g : R.Carrier × R.Carrier ⇒ X} → g ≈ g ∘ ⟨ π₁ , π₂ ⟩
    intro-η = ⟺ identityʳ ○ (refl⟩∘⟨ ⟺ ⟨⟩-η)
