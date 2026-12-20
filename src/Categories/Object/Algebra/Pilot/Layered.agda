{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Layered Yoneda / elementwise-first algebraic hierarchy in a cartesian
-- category. Every operation is a morphism in 𝒞, so naturality in the
-- stage Γ holds automatically; laws are stated once over all stages Γ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)

module Categories.Object.Algebra.Pilot.Layered
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where

open import Level using (_⊔_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Product.Base using (_,_)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cartesian.Monoidal using (module CartesianMonoidal)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Object.Monoid (CartesianMonoidal.monoidal cartesian) using (IsMonoid)
open import Categories.Object.Group cartesian using (IsGroup)
open import Categories.Object.CommutativeRing cartesian using (IsCommutativeRing)

open import Categories.Morphism.Reasoning 𝒞

open Category 𝒞 renaming (assoc to ∘-assoc; identityˡ to ∘-idˡ; identityʳ to ∘-idʳ)
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (_×_; ⟨_,_⟩; π₁; π₂; _⁂_; swap; project₁; project₂; ⟨⟩-cong₂; ⟨⟩∘;
         ⁂∘⟨⟩; ⁂∘⁂; swap∘⟨⟩; assocˡ; assocˡ∘⟨⟩; g-η)
  renaming (η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)

private
  variable
    Γ Δ : Obj

  !∘ : ∀ (g : Δ ⇒ Γ) → ! ∘ g ≈ !
  !∘ g = ⟺ (!-unique (! ∘ g))

  ⁂-id : ∀ {A B} → id {A} ⁂ id {B} ≈ id
  ⁂-id = ⟨⟩-cong₂ ∘-idˡ ∘-idˡ ○ ⟨⟩-η

  gen₃ : ∀ {R} → ⟨ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ⟩ , π₂ ⟩ ≈ id {(R × R) × R}
  gen₃ = ⟨⟩-cong₂ g-η refl ○ ⟨⟩-η

------------------------------------------------------------------------
-- Layered structures: Magma → Semigroup → Monoid → CommutativeMonoid /
-- Group → AbelianGroup → CommutativeRing

record IsMagmaₑ (X : Obj) : Set (ℓ ⊔ e) where
  field
    μ : X × X ⇒ X

  infixl 6 _∙_
  _∙_ : (x y : Γ ⇒ X) → Γ ⇒ X
  x ∙ y = μ ∘ ⟨ x , y ⟩

  ∙-cong : ∀ {x x′ y y′ : Γ ⇒ X} → x ≈ x′ → y ≈ y′ → x ∙ y ≈ x′ ∙ y′
  ∙-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

  ∘-∙ : ∀ (x y : Γ ⇒ X) (g : Δ ⇒ Γ) → (x ∙ y) ∘ g ≈ x ∘ g ∙ y ∘ g
  ∘-∙ x y g = pullʳ ⟨⟩∘

record IsSemigroupₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isMagmaₑ : IsMagmaₑ X

  open IsMagmaₑ isMagmaₑ public

  field
    assoc : ∀ {Γ} (x y z : Γ ⇒ X) → (x ∙ y) ∙ z ≈ x ∙ (y ∙ z)

  μ-assoc : μ ∘ (μ ⁂ id) ≈ μ ∘ (id ⁂ μ) ∘ assocˡ
  μ-assoc = begin
    μ ∘ (μ ⁂ id)                             ≈⟨ introʳ gen₃ ⟩
    (μ ∘ (μ ⁂ id)) ∘ ⟨ ⟨ x , y ⟩ , z ⟩        ≈⟨ pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl ∘-idˡ) ⟩
    (x ∙ y) ∙ z                               ≈⟨ assoc x y z ⟩
    x ∙ (y ∙ z)                               ≈˘⟨ refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ∘-idˡ refl) ⟩
    μ ∘ (id ⁂ μ) ∘ ⟨ x , ⟨ y , z ⟩ ⟩          ≈˘⟨ refl⟩∘⟨ refl⟩∘⟨ assocˡ∘⟨⟩ ⟩
    μ ∘ (id ⁂ μ) ∘ assocˡ ∘ ⟨ ⟨ x , y ⟩ , z ⟩ ≈⟨ refl⟩∘⟨ sym-assoc ⟩
    μ ∘ ((id ⁂ μ) ∘ assocˡ) ∘ ⟨ ⟨ x , y ⟩ , z ⟩ ≈⟨ sym-assoc ○ elimʳ gen₃ ⟩
    μ ∘ (id ⁂ μ) ∘ assocˡ                     ∎
    where
      x y z : (X × X) × X ⇒ X
      x = π₁ ∘ π₁
      y = π₂ ∘ π₁
      z = π₂

record IsMonoidₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isSemigroupₑ : IsSemigroupₑ X

  open IsSemigroupₑ isSemigroupₑ public

  field
    η : ⊤ ⇒ X

  ε : Γ ⇒ X
  ε = η ∘ !

  ∘-ε : ∀ (g : Δ ⇒ Γ) → ε ∘ g ≈ ε
  ∘-ε g = pullʳ (!∘ g)

  field
    identityˡ : ∀ {Γ} (x : Γ ⇒ X) → ε ∙ x ≈ x
    identityʳ : ∀ {Γ} (x : Γ ⇒ X) → x ∙ ε ≈ x

  μ-identityˡ : π₂ ≈ μ ∘ (η ⁂ id)
  μ-identityˡ = ⟺ (identityˡ π₂) ○ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ !-unique π₁) (⟺ ∘-idˡ))

  μ-identityʳ : π₁ ≈ μ ∘ (id ⁂ η)
  μ-identityʳ = ⟺ (identityʳ π₁) ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ ∘-idˡ) (refl⟩∘⟨ !-unique π₂))

  toIsMonoid : IsMonoid X
  toIsMonoid = record
    { μ         = μ
    ; η         = η
    ; assoc     = μ-assoc
    ; identityˡ = μ-identityˡ
    ; identityʳ = μ-identityʳ
    }

fromIsMonoid : ∀ {X} → IsMonoid X → IsMonoidₑ X
fromIsMonoid {X} m = record
  { isSemigroupₑ = record
    { isMagmaₑ = record { μ = μ }
    ; assoc    = λ x y z → begin
        μ ∘ ⟨ μ ∘ ⟨ x , y ⟩ , z ⟩                   ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl ∘-idˡ ⟨
        μ ∘ ⟨ μ ∘ ⟨ x , y ⟩ , id ∘ z ⟩              ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
        μ ∘ (μ ⁂ id) ∘ ⟨ ⟨ x , y ⟩ , z ⟩            ≈⟨ pullˡ μ-assoc ⟩
        (μ ∘ (id ⁂ μ) ∘ assocˡ) ∘ ⟨ ⟨ x , y ⟩ , z ⟩ ≈⟨ ∘-assoc ○ (refl⟩∘⟨ ∘-assoc) ⟩
        μ ∘ (id ⁂ μ) ∘ assocˡ ∘ ⟨ ⟨ x , y ⟩ , z ⟩   ≈⟨ refl⟩∘⟨ refl⟩∘⟨ assocˡ∘⟨⟩ ⟩
        μ ∘ (id ⁂ μ) ∘ ⟨ x , ⟨ y , z ⟩ ⟩            ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟩
        μ ∘ ⟨ id ∘ x , μ ∘ ⟨ y , z ⟩ ⟩              ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ ∘-idˡ refl ⟩
        μ ∘ ⟨ x , μ ∘ ⟨ y , z ⟩ ⟩                   ∎
    }
  ; η         = η
  ; identityˡ = λ x → begin
      μ ∘ ⟨ η ∘ ! , x ⟩        ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl ∘-idˡ ⟨
      μ ∘ ⟨ η ∘ ! , id ∘ x ⟩   ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
      μ ∘ (η ⁂ id) ∘ ⟨ ! , x ⟩ ≈⟨ pushˡ μ-identityˡ ⟨
      π₂ ∘ ⟨ ! , x ⟩           ≈⟨ project₂ ⟩
      x                        ∎
  ; identityʳ = λ x → begin
      μ ∘ ⟨ x , η ∘ ! ⟩        ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ ∘-idˡ refl ⟨
      μ ∘ ⟨ id ∘ x , η ∘ ! ⟩   ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
      μ ∘ (id ⁂ η) ∘ ⟨ x , ! ⟩ ≈⟨ pushˡ μ-identityʳ ⟨
      π₁ ∘ ⟨ x , ! ⟩           ≈⟨ project₁ ⟩
      x                        ∎
  }
  where open IsMonoid m renaming (assoc to μ-assoc; identityˡ to μ-identityˡ; identityʳ to μ-identityʳ)

record IsCommutativeMonoidₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isMonoidₑ : IsMonoidₑ X

  open IsMonoidₑ isMonoidₑ public

  field
    comm : ∀ {Γ} (x y : Γ ⇒ X) → x ∙ y ≈ y ∙ x

  μ-comm : μ ∘ swap ≈ μ
  μ-comm = comm π₂ π₁ ○ elimʳ ⟨⟩-η

record IsGroupₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isMonoidₑ : IsMonoidₑ X

  open IsMonoidₑ isMonoidₑ public

  field
    ι : X ⇒ X

  inv : Γ ⇒ X → Γ ⇒ X
  inv x = ι ∘ x

  ∘-inv : ∀ (x : Γ ⇒ X) (g : Δ ⇒ Γ) → inv x ∘ g ≈ inv (x ∘ g)
  ∘-inv x g = ∘-assoc

  field
    inverseˡ : ∀ {Γ} (x : Γ ⇒ X) → inv x ∙ x ≈ ε
    inverseʳ : ∀ {Γ} (x : Γ ⇒ X) → x ∙ inv x ≈ ε

  toIsGroup : IsGroup X
  toIsGroup = record
    { isMonoid = toIsMonoid
    ; ι        = ι
    ; inverseˡ = ⟺ (inverseˡ id) ○ (refl⟩∘⟨ ⟨⟩-cong₂ ∘-idʳ refl)
    ; inverseʳ = ⟺ (inverseʳ id) ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl ∘-idʳ)
    }

fromIsGroup : ∀ {X} → IsGroup X → IsGroupₑ X
fromIsGroup g = record
  { isMonoidₑ = fromIsMonoid isMonoid
  ; ι         = ι
  ; inverseˡ  = λ x → begin
      μ ∘ ⟨ ι ∘ x , x ⟩    ≈⟨ refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ refl ∘-idˡ) ⟨
      μ ∘ ⟨ ι , id ⟩ ∘ x   ≈⟨ pushˡ invˡ ⟨
      (η ∘ !) ∘ x          ≈⟨ pullʳ (!∘ x) ⟩
      η ∘ !                ∎
  ; inverseʳ  = λ x → begin
      μ ∘ ⟨ x , ι ∘ x ⟩    ≈⟨ refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ ∘-idˡ refl) ⟨
      μ ∘ ⟨ id , ι ⟩ ∘ x   ≈⟨ pushˡ invʳ ⟨
      (η ∘ !) ∘ x          ≈⟨ pullʳ (!∘ x) ⟩
      η ∘ !                ∎
  }
  where open IsGroup g renaming (inverseˡ to invˡ; inverseʳ to invʳ)

record IsAbelianGroupₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isGroupₑ : IsGroupₑ X

  open IsGroupₑ isGroupₑ public

  field
    comm : ∀ {Γ} (x y : Γ ⇒ X) → x ∙ y ≈ y ∙ x

  μ-comm : μ ∘ swap ≈ μ
  μ-comm = comm π₂ π₁ ○ elimʳ ⟨⟩-η

record IsCommutativeRingₑ (R : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    +-isAbelianGroup      : IsAbelianGroupₑ R
    ·-isCommutativeMonoid : IsCommutativeMonoidₑ R

  open IsAbelianGroupₑ +-isAbelianGroup public using ()
    renaming (μ to add; η to zero; ι to neg; ε to 0#;
              isGroupₑ to +-isGroupₑ; isMonoidₑ to +-isMonoidₑ;
              ∙-cong to +-cong; assoc to +-assoc;
              identityˡ to +-identityˡ; identityʳ to +-identityʳ;
              inverseˡ to -‿inverseˡ; inverseʳ to -‿inverseʳ;
              comm to +-comm; μ-comm to add-comm;
              ∘-∙ to ∘-+; ∘-ε to ∘-0; ∘-inv to ∘--;
              toIsGroup to +-isGroup; toIsMonoid to +-isMonoid)
  open IsCommutativeMonoidₑ ·-isCommutativeMonoid public using ()
    renaming (μ to mul; η to one; ε to 1#;
              isMonoidₑ to ·-isMonoidₑ;
              ∙-cong to ·-cong; assoc to ·-assoc;
              identityˡ to ·-identityˡ; identityʳ to ·-identityʳ;
              comm to ·-comm; μ-comm to mul-comm;
              ∘-∙ to ∘-·; ∘-ε to ∘-1;
              toIsMonoid to ·-isMonoid)

  field
    distribˡ : ∀ {Γ} (x y z : Γ ⇒ R) →
               mul ∘ ⟨ x , add ∘ ⟨ y , z ⟩ ⟩ ≈ add ∘ ⟨ mul ∘ ⟨ x , y ⟩ , mul ∘ ⟨ x , z ⟩ ⟩

  infixl 7 _·_
  infixl 6 _+_ _-_
  infix  8 -_

  _+_ _·_ _-_ : (x y : Γ ⇒ R) → Γ ⇒ R
  x + y = add ∘ ⟨ x , y ⟩
  x · y = mul ∘ ⟨ x , y ⟩
  x - y = x + (neg ∘ y)

  -_ : Γ ⇒ R → Γ ⇒ R
  - x = neg ∘ x

  ∘-− : ∀ (x y : Γ ⇒ R) (g : Δ ⇒ Γ) → (x - y) ∘ g ≈ x ∘ g - y ∘ g
  ∘-− x y g = ∘-+ x (- y) g ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (∘-- y g))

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
                { isMagma = record { isEquivalence = equiv ; ∙-cong = +-cong }
                ; assoc   = +-assoc
                }
              ; identity = +-identityˡ , +-identityʳ
              }
            ; inverse = -‿inverseˡ , -‿inverseʳ
            ; ⁻¹-cong = ∘-resp-≈ʳ
            }
          ; comm = +-comm
          }
        ; *-cong     = ·-cong
        ; *-assoc    = ·-assoc
        ; *-identity = ·-identityˡ , ·-identityʳ
        ; distrib    = distribˡ , λ x y z →
            ·-comm (y + z) x ○ distribˡ x y z ○ +-cong (·-comm x y) (·-comm x z)
        }
      ; *-comm = ·-comm
      }
    }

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

  toIsCommutativeRing : IsCommutativeRing R
  toIsCommutativeRing = record
    { +-isGroup  = +-isGroup
    ; ·-isMonoid = ·-isMonoid
    ; +-comm     = add-comm
    ; ·-comm     = mul-comm
    ; distribˡ   = begin
        mul ∘ (id ⁂ add)
          ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ ∘-idˡ (refl⟩∘⟨ ⟺ g-η) ⟩
        π₁ · (π₁ ∘ π₂ + π₂ ∘ π₂)
          ≈⟨ distribˡ π₁ (π₁ ∘ π₂) (π₂ ∘ π₂) ⟩
        π₁ · π₁ ∘ π₂ + π₁ · π₂ ∘ π₂
          ≈˘⟨ refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ ⟨⟩-cong₂ ∘-idˡ refl) (refl⟩∘⟨ ⟨⟩-cong₂ ∘-idˡ refl) ⟩
        add ∘ ⟨ mul ∘ (id ⁂ π₁) , mul ∘ (id ⁂ π₂) ⟩ ∎
    }

fromIsCommutativeRing : ∀ {R} → IsCommutativeRing R → IsCommutativeRingₑ R
fromIsCommutativeRing r = record
  { +-isAbelianGroup = record
    { isGroupₑ = fromIsGroup R.+-isGroup
    ; comm     = λ x y → ⟺ (refl⟩∘⟨ swap∘⟨⟩) ○ pullˡ R.+-comm
    }
  ; ·-isCommutativeMonoid = record
    { isMonoidₑ = fromIsMonoid R.·-isMonoid
    ; comm      = λ x y → ⟺ (refl⟩∘⟨ swap∘⟨⟩) ○ pullˡ R.·-comm
    }
  ; distribˡ = λ x y z → begin
      R.mul ∘ ⟨ x , R.add ∘ ⟨ y , z ⟩ ⟩
        ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ ∘-idˡ refl ⟨
      R.mul ∘ ⟨ id ∘ x , R.add ∘ ⟨ y , z ⟩ ⟩
        ≈⟨ refl⟩∘⟨ ⁂∘⟨⟩ ⟨
      R.mul ∘ (id ⁂ R.add) ∘ ⟨ x , ⟨ y , z ⟩ ⟩
        ≈⟨ pullˡ R.distribˡ ⟩
      (R.add ∘ ⟨ R.mul ∘ (id ⁂ π₁) , R.mul ∘ (id ⁂ π₂) ⟩) ∘ ⟨ x , ⟨ y , z ⟩ ⟩
        ≈⟨ pullʳ ⟨⟩∘ ⟩
      R.add ∘ ⟨ (R.mul ∘ (id ⁂ π₁)) ∘ ⟨ x , ⟨ y , z ⟩ ⟩
              , (R.mul ∘ (id ⁂ π₂)) ∘ ⟨ x , ⟨ y , z ⟩ ⟩ ⟩
        ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ∘-idˡ project₁))
                            (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ ∘-idˡ project₂)) ⟩
      R.add ∘ ⟨ R.mul ∘ ⟨ x , y ⟩ , R.mul ∘ ⟨ x , z ⟩ ⟩ ∎
  }
  where module R = IsCommutativeRing r

------------------------------------------------------------------------
-- Bundled objects and homomorphisms (repeated per layer without a
-- generic theory framework)

record Monoidₑ : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier   : Obj
    isMonoidₑ : IsMonoidₑ Carrier
  open IsMonoidₑ isMonoidₑ public

record Groupₑ : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier  : Obj
    isGroupₑ : IsGroupₑ Carrier
  open IsGroupₑ isGroupₑ public

record CommRingₑ : Set (o ⊔ ℓ ⊔ e) where
  field
    Carrier            : Obj
    isCommutativeRingₑ : IsCommutativeRingₑ Carrier
  open IsCommutativeRingₑ isCommutativeRingₑ public

record Monoidₑ⇒ (M N : Monoidₑ) : Set (ℓ ⊔ e) where
  private
    module M = Monoidₑ M
    module N = Monoidₑ N
  field
    arr         : M.Carrier ⇒ N.Carrier
    preserves-μ : arr ∘ M.μ ≈ N.μ ∘ (arr ⁂ arr)
    preserves-η : arr ∘ M.η ≈ N.η

idMonoidₑ⇒ : ∀ {M} → Monoidₑ⇒ M M
idMonoidₑ⇒ = record
  { arr         = id
  ; preserves-μ = ∘-idˡ ○ ⟺ (refl⟩∘⟨ ⁂-id ○ ∘-idʳ)
  ; preserves-η = ∘-idˡ
  }

_∘Monoidₑ⇒_ : ∀ {M N P} → Monoidₑ⇒ N P → Monoidₑ⇒ M N → Monoidₑ⇒ M P
f ∘Monoidₑ⇒ g = record
  { arr         = F.arr ∘ G.arr
  ; preserves-μ = pullʳ G.preserves-μ ○ pullˡ F.preserves-μ ○ ∘-assoc ○ (refl⟩∘⟨ ⁂∘⁂)
  ; preserves-η = pullʳ G.preserves-η ○ F.preserves-η
  }
  where
    module F = Monoidₑ⇒ f
    module G = Monoidₑ⇒ g

record Groupₑ⇒ (G H : Groupₑ) : Set (ℓ ⊔ e) where
  private
    module G = Groupₑ G
    module H = Groupₑ H
  field
    arr         : G.Carrier ⇒ H.Carrier
    preserves-μ : arr ∘ G.μ ≈ H.μ ∘ (arr ⁂ arr)
    preserves-η : arr ∘ G.η ≈ H.η
    preserves-ι : arr ∘ G.ι ≈ H.ι ∘ arr

idGroupₑ⇒ : ∀ {G} → Groupₑ⇒ G G
idGroupₑ⇒ = record
  { arr         = id
  ; preserves-μ = ∘-idˡ ○ ⟺ (refl⟩∘⟨ ⁂-id ○ ∘-idʳ)
  ; preserves-η = ∘-idˡ
  ; preserves-ι = ∘-idˡ ○ ⟺ ∘-idʳ
  }

_∘Groupₑ⇒_ : ∀ {G H K} → Groupₑ⇒ H K → Groupₑ⇒ G H → Groupₑ⇒ G K
f ∘Groupₑ⇒ g = record
  { arr         = F.arr ∘ G.arr
  ; preserves-μ = pullʳ G.preserves-μ ○ pullˡ F.preserves-μ ○ ∘-assoc ○ (refl⟩∘⟨ ⁂∘⁂)
  ; preserves-η = pullʳ G.preserves-η ○ F.preserves-η
  ; preserves-ι = pullʳ G.preserves-ι ○ pullˡ F.preserves-ι ○ ∘-assoc
  }
  where
    module F = Groupₑ⇒ f
    module G = Groupₑ⇒ g

record CommRingₑ⇒ (R S : CommRingₑ) : Set (ℓ ⊔ e) where
  private
    module R = CommRingₑ R
    module S = CommRingₑ S
  field
    arr           : R.Carrier ⇒ S.Carrier
    preserves-add : arr ∘ R.add ≈ S.add ∘ (arr ⁂ arr)
    preserves-mul : arr ∘ R.mul ≈ S.mul ∘ (arr ⁂ arr)
    preserves-0   : arr ∘ R.zero ≈ S.zero
    preserves-1   : arr ∘ R.one ≈ S.one
    preserves-neg : arr ∘ R.neg ≈ S.neg ∘ arr

idCommRingₑ⇒ : ∀ {R} → CommRingₑ⇒ R R
idCommRingₑ⇒ = record
  { arr           = id
  ; preserves-add = ∘-idˡ ○ ⟺ (refl⟩∘⟨ ⁂-id ○ ∘-idʳ)
  ; preserves-mul = ∘-idˡ ○ ⟺ (refl⟩∘⟨ ⁂-id ○ ∘-idʳ)
  ; preserves-0   = ∘-idˡ
  ; preserves-1   = ∘-idˡ
  ; preserves-neg = ∘-idˡ ○ ⟺ ∘-idʳ
  }

_∘CommRingₑ⇒_ : ∀ {R S T} → CommRingₑ⇒ S T → CommRingₑ⇒ R S → CommRingₑ⇒ R T
f ∘CommRingₑ⇒ g = record
  { arr           = F.arr ∘ G.arr
  ; preserves-add = pullʳ G.preserves-add ○ pullˡ F.preserves-add ○ ∘-assoc ○ (refl⟩∘⟨ ⁂∘⁂)
  ; preserves-mul = pullʳ G.preserves-mul ○ pullˡ F.preserves-mul ○ ∘-assoc ○ (refl⟩∘⟨ ⁂∘⁂)
  ; preserves-0   = pullʳ G.preserves-0 ○ F.preserves-0
  ; preserves-1   = pullʳ G.preserves-1 ○ F.preserves-1
  ; preserves-neg = pullʳ G.preserves-neg ○ pullˡ F.preserves-neg ○ ∘-assoc
  }
  where
    module F = CommRingₑ⇒ f
    module G = CommRingₑ⇒ g
