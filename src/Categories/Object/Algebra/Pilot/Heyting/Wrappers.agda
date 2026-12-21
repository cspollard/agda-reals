{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bidirectional bridge between Categories.Object.OrderedField and
-- models of the syntactic Heyting theory OrderedFieldT.
--
-- Because finite powers X ^ n are special-cased at arities 0, 1, 2
-- (X ^ 0 = ⊤, X ^ 1 = X, X ^ 2 = X × X), every operation, relation,
-- and homomorphism field matches Categories.Object.OrderedField
-- definitionally with zero power-unpacking wrappers.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Internal.Subobject.Heyting as HSub using ()

module Categories.Object.Algebra.Pilot.Heyting.Wrappers
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞)
  (heyting : HSub.HeytingSubobjects regular extensive) where

open import Data.Product.Base using (_,_)
open import Data.Vec.Base using ([]; _∷_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Functor using (Functor)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞
open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive as OF
  using (OrderedField; OrderedField⇒; IsOrderedField; IsPseudoOrder;
         CommutativeRing; CommutativeRing⇒; IsCommutativeRing)

open import Categories.Object.Algebra.Pilot.Heyting.Syntax
open import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive heyting
open import Categories.Object.Algebra.Pilot.Heyting.Examples
import Categories.Object.Algebra.Pilot.Layered cartesian as L

open Category 𝒞 hiding (op)
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; _⁂_; ⁂∘⟨⟩)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (!)

------------------------------------------------------------------------
-- OrderedField → Model OrderedFieldT

toStruct : OrderedField → Struct OrderedFieldSig
toStruct F = record
  { Carrier = F.Carrier
  ; op      = λ where
      r-add  → F.add
      r-zero → F.zero
      r-neg  → F.neg
      r-mul  → F.mul
      r-one  → F.one
  ; rel     = λ where
      f-lt → F.<ₛ
  }
  where module F = OrderedField F

toModel : OrderedField → Model OrderedFieldT
toModel F = fromKripke (toStruct F) λ where
    f-+-assoc       (x ∷ y ∷ z ∷ []) _ → H.+-assoc x y z
    f-+-identityˡ   (x ∷ [])         _ → H.+-identityˡ x
    f-+-identityʳ   (x ∷ [])         _ → H.+-identityʳ x
    f-inverseˡ      (x ∷ [])         _ → H.-‿inverseˡ x
    f-inverseʳ      (x ∷ [])         _ → H.-‿inverseʳ x
    f-+-comm        (x ∷ y ∷ [])     _ → H.+-comm x y
    f-·-assoc       (x ∷ y ∷ z ∷ []) _ → H.*-assoc x y z
    f-·-identityˡ   (x ∷ [])         _ → H.*-identityˡ x
    f-·-identityʳ   (x ∷ [])         _ → H.*-identityʳ x
    f-·-comm        (x ∷ y ∷ [])     _ → H.*-comm x y
    f-distribˡ      (x ∷ y ∷ z ∷ []) _ → H.distribˡ x y z
    f-<-asym        (x ∷ y ∷ [])     (p , q) → F.<-asym p q
    f-<-cotrans     (x ∷ y ∷ z ∷ []) p → F.<-cotrans p z
    f-≤-antisym     (x ∷ y ∷ [])     (nyx , nxy) →
      F.≤-antisym (OF.Relations.mk≤ nyx) (OF.Relations.mk≤ nxy)
    f-0<1           []               _ →
      F.<-resp-≈ (F.∘-0 !) (F.∘-1 !) (F.<-stable ! F.0<1)
    f-+-mono-<      (x ∷ y ∷ z ∷ []) p → F.+-mono-< z p
    f-·-pos         (x ∷ y ∷ [])     (p , q) → F.·-pos p q
    f-#⇒invertible  (x ∷ [])         (c , l , r) →
      F.#⇒invertible (from F.#⇔
        (c , F.<-resp-≈ Equiv.refl (⟺ (F.∘-0 _)) l
           , F.<-resp-≈ (⟺ (F.∘-0 _)) Equiv.refl r))
    f-invertible⇒#  (x ∷ y ∷ [])     eq →
      let (c , l , r) = to F.#⇔ (F.invertible⇒# eq)
      in c , F.<-resp-≈ Equiv.refl (F.∘-0 _) l
           , F.<-resp-≈ (F.∘-0 _) Equiv.refl r
  where
  module F = OrderedField F
  module H {Γ} = CommutativeRingᴬ (F.homRing Γ)

------------------------------------------------------------------------
-- Model OrderedFieldT → OrderedField

private
  model⇒CommRing : (M : Model OrderedFieldT) → CommutativeRing
  model⇒CommRing M = record
    { Carrier           = Carrier M
    ; isCommutativeRing = L.IsCommutativeRingₑ.toIsCommutativeRing record
        { +-isAbelianGroup = record
            { isGroupₑ = record
                { isMonoidₑ = record
                    { isSemigroupₑ = record
                        { isMagmaₑ = record { μ = op M r-add }
                        ; assoc    = λ x y z → satisfiesₖ M f-+-assoc (x ∷ y ∷ z ∷ []) _
                        }
                    ; η         = op M r-zero
                    ; identityˡ = λ x → satisfiesₖ M f-+-identityˡ (x ∷ []) _
                    ; identityʳ = λ x → satisfiesₖ M f-+-identityʳ (x ∷ []) _
                    }
                ; ι        = op M r-neg
                ; inverseˡ = λ x → satisfiesₖ M f-inverseˡ (x ∷ []) _
                ; inverseʳ = λ x → satisfiesₖ M f-inverseʳ (x ∷ []) _
                }
            ; comm = λ x y → satisfiesₖ M f-+-comm (x ∷ y ∷ []) _
            }
        ; ·-isCommutativeMonoid = record
            { isMonoidₑ = record
                { isSemigroupₑ = record
                    { isMagmaₑ = record { μ = op M r-mul }
                    ; assoc    = λ x y z → satisfiesₖ M f-·-assoc (x ∷ y ∷ z ∷ []) _
                    }
                ; η         = op M r-one
                ; identityˡ = λ x → satisfiesₖ M f-·-identityˡ (x ∷ []) _
                ; identityʳ = λ x → satisfiesₖ M f-·-identityʳ (x ∷ []) _
                }
            ; comm = λ x y → satisfiesₖ M f-·-comm (x ∷ y ∷ []) _
            }
        ; distribˡ = λ x y z → satisfiesₖ M f-distribˡ (x ∷ y ∷ z ∷ []) _
        }
    }

fromModel : Model OrderedFieldT → OrderedField
fromModel M = record
  { commutativeRing = R
  ; isOrderedField  = record
      { isPseudoOrder = record
          { <ₛ       = Struct.rel (struct M) f-lt
          ; <-asym    = λ {Γ} {x} {y} p q → satisfiesₖ M f-<-asym (x ∷ y ∷ []) (p , q)
          ; <-cotrans = λ {Γ} {x} {y} p z → satisfiesₖ M f-<-cotrans (x ∷ y ∷ z ∷ []) p
          ; ≤-antisym = λ {Γ} {x} {y} p q →
              satisfiesₖ M f-≤-antisym (x ∷ y ∷ [])
                (OF.Relations._≤_.refute p , OF.Relations._≤_.refute q)
          }
      ; 0<1          = satisfiesₖ M f-0<1 [] _
      ; +-mono-<     = λ {Γ} {x} {y} z p → satisfiesₖ M f-+-mono-< (x ∷ y ∷ z ∷ []) p
      ; ·-pos        = λ {Γ} {x} {y} p q → satisfiesₖ M f-·-pos (x ∷ y ∷ []) (p , q)
      ; #⇒invertible = λ {Γ} {x} p →
          let (c , l , r) = to (OF.Relations.#⇔ R (Struct.rel (struct M) f-lt)) p
          in satisfiesₖ M f-#⇒invertible (x ∷ [])
               (c , ⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (R.∘-0 _)) l
                  , ⊩-resp-≈ (⟨⟩-cong₂ (R.∘-0 _) Equiv.refl) r)
      ; invertible⇒# = λ {Γ} {x} {y} eq →
          let (c , l , r) = satisfiesₖ M f-invertible⇒# (x ∷ y ∷ []) eq
          in from (OF.Relations.#⇔ R (Struct.rel (struct M) f-lt))
               (c , ⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (⟺ (R.∘-0 _))) l
                  , ⊩-resp-≈ (⟨⟩-cong₂ (⟺ (R.∘-0 _)) Equiv.refl) r)
      }
  }
  where
  R = model⇒CommRing M
  module R = CommutativeRing R
  open BinaryProducts (Cartesian.products cartesian) using (⟨⟩-cong₂)

------------------------------------------------------------------------
-- Homomorphism bridges: OrderedField⇒ ↔ Model⇒

toModel⇒ : ∀ {F G : OrderedField} → OrderedField⇒ F G →
           Model⇒ (toModel F) (toModel G)
toModel⇒ f = record
  { arr           = F.arr
  ; preserves-op  = λ where
      r-add  → F.preserves-add
      r-zero → F.preserves-0 ○ ⟺ identityʳ
      r-neg  → F.preserves-neg
      r-mul  → F.preserves-mul
      r-one  → F.preserves-1 ○ ⟺ identityʳ
  ; preserves-rel = λ where
      f-lt → F.preserves-<ₛ
  }
  where module F = OrderedField⇒ f

fromModel⇒ : ∀ {M N : Model OrderedFieldT} → Model⇒ M N →
             OrderedField⇒ (fromModel M) (fromModel N)
fromModel⇒ {M} {N} f = record
  { ring⇒ = record
      { arr           = arr f
      ; preserves-add = preserves-op f r-add
      ; preserves-mul = preserves-op f r-mul
      ; preserves-0   = preserves-op f r-zero ○ identityʳ
      ; preserves-1   = preserves-op f r-one ○ identityʳ
      }
  ; preserves-< = λ {Γ} {x} {y} p →
      ⊩-resp-≈ ⁂∘⟨⟩
        (to (⊩-^* (arr f ⁂ arr f) {Struct.rel (struct N) f-lt})
          (⊩-≤ (preserves-rel f f-lt) p))
  }

------------------------------------------------------------------------
-- Round-trip and forgetful-functor sanity checks (all definitional!)

roundtrip-carrier-to-from : ∀ (F : OrderedField) →
  OrderedField.Carrier (fromModel (toModel F)) ≡ OrderedField.Carrier F
roundtrip-carrier-to-from _ = refl

roundtrip-carrier-from-to : ∀ (M : Model OrderedFieldT) →
  Carrier (toModel (fromModel M)) ≡ Carrier M
roundtrip-carrier-from-to _ = refl

roundtrip-hom-to-from : ∀ {F G : OrderedField} (f : OrderedField⇒ F G) →
  OrderedField⇒.arr (fromModel⇒ (toModel⇒ f)) ≡ OrderedField⇒.arr f
roundtrip-hom-to-from _ = refl

roundtrip-hom-from-to : ∀ {M N : Model OrderedFieldT} (f : Model⇒ M N) →
  arr (toModel⇒ (fromModel⇒ f)) ≡ arr f
roundtrip-hom-from-to _ = refl

-- Composing the generic forgetful functor with toModel yields a
-- CommRingT model with the exact same carrier.
toCommRingModel : OrderedField → Model CommRingT
toCommRingModel F = Functor.F₀ (Forgetful.OrderedField→CommRing regular extensive heyting) (toModel F)

toCommRingModel-carrier : ∀ (F : OrderedField) →
  Carrier (toCommRingModel F) ≡ OrderedField.Carrier F
toCommRingModel-carrier _ = refl
