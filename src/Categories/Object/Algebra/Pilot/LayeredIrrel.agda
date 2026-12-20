{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Variant of Layered with irrelevant law fields. Under --safe (without
-- irrelevant projections), irrelevant law fields cannot be projected
-- into relevant fields of agda-categories or stdlib records such as
-- IsMonoid, IsGroup, IsCommutativeRing, or CommutativeRingᴬ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)

module Categories.Object.Algebra.Pilot.LayeredIrrel
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where

open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Morphism.Reasoning 𝒞

open Category 𝒞 renaming (assoc to ∘-assoc)
open HomReasoning
open BinaryProducts (Cartesian.products cartesian)
  using (_×_; ⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩-cong₂; ⟨⟩∘)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique₂)

private
  variable
    Γ Δ : Obj

  !∘ : ∀ (g : Δ ⇒ Γ) → ! ∘ g ≈ !
  !∘ g = !-unique₂

------------------------------------------------------------------------
-- Layered structures with irrelevant law fields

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
    .assoc : ∀ {Γ} (x y z : Γ ⇒ X) → (x ∙ y) ∙ z ≈ x ∙ (y ∙ z)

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
    .identityˡ : ∀ {Γ} (x : Γ ⇒ X) → ε ∙ x ≈ x
    .identityʳ : ∀ {Γ} (x : Γ ⇒ X) → x ∙ ε ≈ x

record IsCommutativeMonoidₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isMonoidₑ : IsMonoidₑ X

  open IsMonoidₑ isMonoidₑ public

  field
    .comm : ∀ {Γ} (x y : Γ ⇒ X) → x ∙ y ≈ y ∙ x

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
    .inverseˡ : ∀ {Γ} (x : Γ ⇒ X) → inv x ∙ x ≈ ε
    .inverseʳ : ∀ {Γ} (x : Γ ⇒ X) → x ∙ inv x ≈ ε

record IsAbelianGroupₑ (X : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    isGroupₑ : IsGroupₑ X

  open IsGroupₑ isGroupₑ public

  field
    .comm : ∀ {Γ} (x y : Γ ⇒ X) → x ∙ y ≈ y ∙ x

record IsCommutativeRingₑ (R : Obj) : Set (o ⊔ ℓ ⊔ e) where
  field
    +-isAbelianGroup      : IsAbelianGroupₑ R
    ·-isCommutativeMonoid : IsCommutativeMonoidₑ R

  open IsAbelianGroupₑ +-isAbelianGroup public using ()
    renaming (μ to add; η to zero; ι to neg; ε to 0#;
              isGroupₑ to +-isGroupₑ; isMonoidₑ to +-isMonoidₑ;
              ∙-cong to +-cong; ∘-∙ to ∘-+; ∘-ε to ∘-0; ∘-inv to ∘--)
  open IsCommutativeMonoidₑ ·-isCommutativeMonoid public using ()
    renaming (μ to mul; η to one; ε to 1#;
              isMonoidₑ to ·-isMonoidₑ;
              ∙-cong to ·-cong; ∘-∙ to ∘-·; ∘-ε to ∘-1)

  field
    .distribˡ : ∀ {Γ} (x y z : Γ ⇒ R) →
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
  ∘-− x y g = ∘-+ x (- y) g ○ (refl⟩∘⟨ ⟨⟩-cong₂ Equiv.refl (∘-- y g))

------------------------------------------------------------------------
-- Self-contained test: the trivial commutative ring on ⊤. Two values
-- built with different proof terms are definitionally equal because
-- all law fields are irrelevant.

private
  triv : ∀ {Γ} (f g : Γ ⇒ ⊤) → f ≈ g
  triv f g = !-unique₂

  triv′ : ∀ {Γ} (f g : Γ ⇒ ⊤) → f ≈ g
  triv′ f g = Equiv.trans (!-unique₂ {f = f} {g = !}) (Equiv.sym (!-unique₂ {f = g} {g = !}))

trivialRing₁ : IsCommutativeRingₑ ⊤
trivialRing₁ = record
  { +-isAbelianGroup = record
    { isGroupₑ = record
      { isMonoidₑ = record
        { isSemigroupₑ = record
          { isMagmaₑ = record { μ = ! }
          ; assoc    = λ _ _ _ → triv _ _
          }
        ; η         = id
        ; identityˡ = λ _ → triv _ _
        ; identityʳ = λ _ → triv _ _
        }
      ; ι        = id
      ; inverseˡ = λ _ → triv _ _
      ; inverseʳ = λ _ → triv _ _
      }
    ; comm = λ _ _ → triv _ _
    }
  ; ·-isCommutativeMonoid = record
    { isMonoidₑ = record
      { isSemigroupₑ = record
        { isMagmaₑ = record { μ = ! }
        ; assoc    = λ _ _ _ → triv _ _
        }
      ; η         = id
      ; identityˡ = λ _ → triv _ _
      ; identityʳ = λ _ → triv _ _
      }
    ; comm = λ _ _ → triv _ _
    }
  ; distribˡ = λ _ _ _ → triv _ _
  }

trivialRing₂ : IsCommutativeRingₑ ⊤
trivialRing₂ = record
  { +-isAbelianGroup = record
    { isGroupₑ = record
      { isMonoidₑ = record
        { isSemigroupₑ = record
          { isMagmaₑ = record { μ = ! }
          ; assoc    = λ _ _ _ → triv′ _ _
          }
        ; η         = id
        ; identityˡ = λ _ → triv′ _ _
        ; identityʳ = λ _ → triv′ _ _
        }
      ; ι        = id
      ; inverseˡ = λ _ → triv′ _ _
      ; inverseʳ = λ _ → triv′ _ _
      }
    ; comm = λ _ _ → triv′ _ _
    }
  ; ·-isCommutativeMonoid = record
    { isMonoidₑ = record
      { isSemigroupₑ = record
        { isMagmaₑ = record { μ = ! }
        ; assoc    = λ _ _ _ → triv′ _ _
        }
      ; η         = id
      ; identityˡ = λ _ → triv′ _ _
      ; identityʳ = λ _ → triv′ _ _
      }
    ; comm = λ _ _ → triv′ _ _
    }
  ; distribˡ = λ _ _ _ → triv′ _ _
  }

trivialRing-eq : trivialRing₁ ≡ trivialRing₂
trivialRing-eq = refl
