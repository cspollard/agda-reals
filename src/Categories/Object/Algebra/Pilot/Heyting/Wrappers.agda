{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Categories.Object.OrderedField and models of the syntactic Heyting
-- theory OrderedFieldT are the same thing: the category OrderedFields
-- of ordered field objects and their homomorphisms is strongly
-- equivalent to Models OrderedFieldT (OrderedFields≃Models), by
-- functors that keep carriers and underlying maps, with identity
-- components.
--
-- The ring of a model is built with the production fromElementLaws.
-- Because arities 0, 1, 2 are special-cased (X ^ 0 = ⊤, X ^ 1 = X,
-- X ^ 2 = X × X) and a nullary operation compiles to a global constant,
-- every axiom of OrderedFieldT reads, at a Vec of elements, exactly as
-- the corresponding field of OrderedField.
--
-- Also: a theory morphism CommRingT⁺ ⇛ OrderedFieldT whose translated
-- axiom distribʳ is *derived* (not an axiom of OrderedFieldT), which the
-- semantic notion of theory morphism admits.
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

open import Level using (_⊔_)
open import Data.Product.Base using (_,_; _×_; Σ-syntax)
open import Data.Vec.Base using ([]; _∷_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Equivalence using (StrongEquivalence)
open import Categories.Functor using (Functor; _∘F_)
open import Categories.NaturalTransformation.NaturalIsomorphism using (niHelper)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞
open import Categories.Object.OrderedField regular extensive as OF
  using (OrderedField; OrderedField⇒; id⇒ᴼ; _∘⇒ᴼ_; CommutativeRing; CommutativeRing⇒;
         ElementLaws; fromElementLaws)

open import Categories.Object.Algebra.Pilot.Heyting.Syntax
import Categories.Object.Algebra.Pilot.Heyting.Semantics.Core as Core
open Core regular extensive using (heyᵉ)
open import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive hey (heyᵉ heyting)
open import Categories.Object.Algebra.Pilot.Heyting.Examples

open Category 𝒞 hiding (op)
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨⟩-cong₂; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (!; ⊤)
open import Categories.Object.Initial 𝒞 using (IsInitial)

------------------------------------------------------------------------
-- The category of ordered field objects

OrderedFields : Category (o ⊔ ℓ ⊔ e) (o ⊔ ℓ ⊔ e) e
OrderedFields = record
  { Obj       = OrderedField
  ; _⇒_       = OrderedField⇒
  ; _≈_       = λ f g → OrderedField⇒.arr f ≈ OrderedField⇒.arr g
  ; id        = id⇒ᴼ
  ; _∘_       = _∘⇒ᴼ_
  ; assoc     = assoc
  ; sym-assoc = sym-assoc
  ; identityˡ = identityˡ
  ; identityʳ = identityʳ
  ; identity² = identity²
  ; equiv     = record { refl = Equiv.refl ; sym = Equiv.sym ; trans = Equiv.trans }
  ; ∘-resp-≈  = ∘-resp-≈
  }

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

-- The axioms hold in toStruct F (opaque: only the structure computes).
opaque
  toModel-satisfies : (F : OrderedField) (a : Ax OrderedFieldT) →
                      ⟦ ant OrderedFieldT a ⟧ₕ (toStruct F) ≤ₛ ⟦ cons OrderedFieldT a ⟧ₕ (toStruct F)
  toModel-satisfies F = Model.satisfies (fromKripke {T = OrderedFieldT} (toStruct F) λ where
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
             , F.<-resp-≈ (F.∘-0 _) Equiv.refl r)
    where
    module F = OrderedField F
    module H {Γ} = CommutativeRingᴬ (F.homRing Γ)

toModel : OrderedField → Model OrderedFieldT
toModel F .Model.struct    = toStruct F
toModel F .Model.satisfies = toModel-satisfies F

------------------------------------------------------------------------
-- Model OrderedFieldT → OrderedField

opaque
  modelLaws : (M : Model OrderedFieldT) →
              ElementLaws (op (struct M) r-add) (op (struct M) r-mul) (op (struct M) r-zero) (op (struct M) r-one) (op (struct M) r-neg)
  modelLaws M =
    record
      { +-assoc     = λ x y z → satisfiesₖ M f-+-assoc (x ∷ y ∷ z ∷ []) _
      ; +-identityˡ = λ x → satisfiesₖ M f-+-identityˡ (x ∷ []) _
      ; +-identityʳ = λ x → satisfiesₖ M f-+-identityʳ (x ∷ []) _
      ; -‿inverseˡ  = λ x → satisfiesₖ M f-inverseˡ (x ∷ []) _
      ; -‿inverseʳ  = λ x → satisfiesₖ M f-inverseʳ (x ∷ []) _
      ; ·-assoc     = λ x y z → satisfiesₖ M f-·-assoc (x ∷ y ∷ z ∷ []) _
      ; ·-identityˡ = λ x → satisfiesₖ M f-·-identityˡ (x ∷ []) _
      ; ·-identityʳ = λ x → satisfiesₖ M f-·-identityʳ (x ∷ []) _
      ; +-comm      = λ x y → satisfiesₖ M f-+-comm (x ∷ y ∷ []) _
      ; ·-comm      = λ x y → satisfiesₖ M f-·-comm (x ∷ y ∷ []) _
      ; distribˡ    = λ x y z → satisfiesₖ M f-distribˡ (x ∷ y ∷ z ∷ []) _
      }

modelRing : Model OrderedFieldT → CommutativeRing
modelRing M .CommutativeRing.Carrier           = Carrier (struct M)
modelRing M .CommutativeRing.isCommutativeRing =
  fromElementLaws (op (struct M) r-add) (op (struct M) r-mul) (op (struct M) r-zero) (op (struct M) r-one) (op (struct M) r-neg) (modelLaws M)

-- The order laws of a model, opaque.
module ModelLaws (M : Model OrderedFieldT) where
  private
    R : CommutativeRing
    R = modelRing M
    <ₛ : Sub (Carrier (struct M) ×ᶜ Carrier (struct M))
    <ₛ = Struct.rel (struct M) f-lt
    module R = CommutativeRing R
  open CommutativeRing R using (_+_; _·_; 0#; 1#)
  open OF.Relations R <ₛ

  opaque
    <-asymᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x < y → y < x → IsInitial Γ
    <-asymᴹ {x = x} {y} p q = satisfiesₖ M f-<-asym (x ∷ y ∷ []) (p , q)

    <-cotransᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x < y → ∀ z →
                 Σ[ c ∈ BinaryCover Γ ] (x ∘ BinaryCover.e₁ c < z ∘ BinaryCover.e₁ c ×
                                         z ∘ BinaryCover.e₂ c < y ∘ BinaryCover.e₂ c)
    <-cotransᴹ {x = x} {y} p z = satisfiesₖ M f-<-cotrans (x ∷ y ∷ z ∷ []) p

    ≤-antisymᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x ≤ y → y ≤ x → x ≈ y
    ≤-antisymᴹ {x = x} {y} p q =
      satisfiesₖ M f-≤-antisym (x ∷ y ∷ []) (_≤_.refute p , _≤_.refute q)

    0<1ᴹ : 0# {⊤} < 1#
    0<1ᴹ = satisfiesₖ M f-0<1 [] _

    +-mono-<ᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} (z : Γ ⇒ Carrier (struct M)) → x < y → x + z < y + z
    +-mono-<ᴹ {x = x} {y} z p = satisfiesₖ M f-+-mono-< (x ∷ y ∷ z ∷ []) p

    ·-posᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → 0# < x → 0# < y → 0# < x · y
    ·-posᴹ {x = x} {y} p q = satisfiesₖ M f-·-pos (x ∷ y ∷ []) (p , q)

    #⇒invertibleᴹ : ∀ {Γ} {x : Γ ⇒ Carrier (struct M)} → x # 0# →
                    Locally (λ k → Σ[ y ∈ _ ⇒ Carrier (struct M) ] (x ∘ k) · y ≈ 1#)
    #⇒invertibleᴹ {x = x} p =
      let (c , l , r) = to #⇔ p
      in satisfiesₖ M f-#⇒invertible (x ∷ [])
           (c , ⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (R.∘-0 _)) l
              , ⊩-resp-≈ (⟨⟩-cong₂ (R.∘-0 _) Equiv.refl) r)

    invertible⇒#ᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x · y ≈ 1# → x # 0#
    invertible⇒#ᴹ {x = x} {y} eq =
      let (c , l , r) = satisfiesₖ M f-invertible⇒# (x ∷ y ∷ []) eq
      in from #⇔
           (c , ⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (⟺ (R.∘-0 _))) l
              , ⊩-resp-≈ (⟨⟩-cong₂ (⟺ (R.∘-0 _)) Equiv.refl) r)

fromModel : Model OrderedFieldT → OrderedField
fromModel M .OrderedField.commutativeRing = modelRing M
fromModel M .OrderedField.isOrderedField  = record
  { isPseudoOrder = record
      { <ₛ        = Struct.rel (struct M) f-lt
      ; <-asym    = <-asymᴹ
      ; <-cotrans = <-cotransᴹ
      ; ≤-antisym = ≤-antisymᴹ
      }
  ; 0<1          = 0<1ᴹ
  ; +-mono-<     = +-mono-<ᴹ
  ; ·-pos        = ·-posᴹ
  ; #⇒invertible = #⇒invertibleᴹ
  ; invertible⇒# = invertible⇒#ᴹ
  }
  where open ModelLaws M

------------------------------------------------------------------------
-- Homomorphisms

toModel⇒ : ∀ {F G : OrderedField} → OrderedField⇒ F G → Model⇒ (toModel F) (toModel G)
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

fromModel⇒ : ∀ {M N : Model OrderedFieldT} → Model⇒ M N → OrderedField⇒ (fromModel M) (fromModel N)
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
        (to (⊩-^* (arr f ^₁ 2) {Struct.rel (struct N) f-lt})
          (⊩-≤ (preserves-rel f f-lt) p))
  }

------------------------------------------------------------------------
-- The strong equivalence OrderedFields ≃ Models OrderedFieldT

ToModels : Functor OrderedFields (Models OrderedFieldT)
ToModels = record
  { F₀           = toModel
  ; F₁           = toModel⇒
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ p → p
  }

FromModels : Functor (Models OrderedFieldT) OrderedFields
FromModels = record
  { F₀           = fromModel
  ; F₁           = fromModel⇒
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ p → p
  }

private
  -- Identity-carrier homomorphisms between an object and its round trip,
  -- typed exactly as the composite functors reduce (F₀ (G ∘F F) X =
  -- G.F₀ (F.F₀ X)): comparing fromModel (F₀ ToModels X) with
  -- fromModel (toModel X) instead makes Agda unfold fromElementLaws (~30 s).
  idOp : ∀ {X} k {f g : (X ^ k) ⇒ X} → f ≈ g → id ∘ f ≈ g ∘ (id ^₁ k)
  idOp k eq = identityˡ ○ eq ○ ⟺ (refl⟩∘⟨ ^₁-id k ○ identityʳ)

  model-round : ∀ (M : Model OrderedFieldT) → Model⇒ (toModel (Functor.F₀ FromModels M)) M
  model-round M = record
    { arr           = id
    ; preserves-op  = λ where
        r-add  → idOp 2 Equiv.refl
        r-zero → idOp 0 Equiv.refl
        r-neg  → idOp 1 Equiv.refl
        r-mul  → idOp 2 Equiv.refl
        r-one  → idOp 0 Equiv.refl
    ; preserves-rel = λ where
        f-lt → preserves-rel (id⇒ {M = M}) f-lt
    }

  model-round⁻¹ : ∀ (M : Model OrderedFieldT) → Model⇒ M (toModel (Functor.F₀ FromModels M))
  model-round⁻¹ M = record
    { arr           = id
    ; preserves-op  = λ where
        r-add  → idOp 2 Equiv.refl
        r-zero → idOp 0 Equiv.refl
        r-neg  → idOp 1 Equiv.refl
        r-mul  → idOp 2 Equiv.refl
        r-one  → idOp 0 Equiv.refl
    ; preserves-rel = λ where
        f-lt → preserves-rel (id⇒ {M = M}) f-lt
    }

  -- Typed directly, with the equations given by hand: reusing the proofs
  -- of id⇒ᴼ {F} would compare the ring of F with the ring fromElementLaws
  -- builds from toModel F, which fails only after unfolding all of it.
  field-round : ∀ (F : OrderedField) → OrderedField⇒ (Functor.F₀ (FromModels ∘F ToModels) F) F
  field-round F = record
    { ring⇒       = record
        { arr           = id
        ; preserves-add = idOp 2 Equiv.refl
        ; preserves-mul = idOp 2 Equiv.refl
        ; preserves-0   = idOp 0 Equiv.refl ○ identityʳ
        ; preserves-1   = idOp 0 Equiv.refl ○ identityʳ
        }
    ; preserves-< = λ p → ⊩-resp-≈ (⟨⟩-cong₂ (⟺ identityˡ) (⟺ identityˡ)) p
    }

  field-round⁻¹ : ∀ (F : OrderedField) → OrderedField⇒ F (Functor.F₀ (FromModels ∘F ToModels) F)
  field-round⁻¹ F = record
    { ring⇒       = record
        { arr           = id
        ; preserves-add = idOp 2 Equiv.refl
        ; preserves-mul = idOp 2 Equiv.refl
        ; preserves-0   = idOp 0 Equiv.refl ○ identityʳ
        ; preserves-1   = idOp 0 Equiv.refl ○ identityʳ
        }
    ; preserves-< = λ p → ⊩-resp-≈ (⟨⟩-cong₂ (⟺ identityˡ) (⟺ identityˡ)) p
    }

OrderedFields≃Models : StrongEquivalence OrderedFields (Models OrderedFieldT)
OrderedFields≃Models = record
  { F            = ToModels
  ; G            = FromModels
  ; weak-inverse = record
      { F∘G≈id = niHelper record
          { η       = model-round
          ; η⁻¹     = model-round⁻¹
          ; commute = λ f → identityˡ ○ ⟺ identityʳ
          ; iso     = λ M → record { isoˡ = identity² ; isoʳ = identity² }
          }
      ; G∘F≈id = niHelper record
          { η       = field-round
          ; η⁻¹     = field-round⁻¹
          ; commute = λ f → identityˡ ○ ⟺ identityʳ
          ; iso     = λ F → record { isoˡ = identity² ; isoʳ = identity² }
          }
      }
  }

------------------------------------------------------------------------
-- A theory morphism with a derived axiom: CommRingT⁺ (CommRingT plus
-- distribʳ) ⇛ OrderedFieldT. distribʳ is not an axiom of OrderedFieldT;
-- it holds in every model, proved through the model's ring.

CommRingT⁺⇛OrderedFieldT : coh→heyT CommRingT⁺ ⇛ OrderedFieldT
CommRingT⁺⇛OrderedFieldT = mk⇛ CommRingSig↪OrderedFieldSig λ M → λ where
    (base r-+-assoc)     → satisfiesₖ M f-+-assoc
    (base r-+-identityˡ) → satisfiesₖ M f-+-identityˡ
    (base r-+-identityʳ) → satisfiesₖ M f-+-identityʳ
    (base r-inverseˡ)    → satisfiesₖ M f-inverseˡ
    (base r-inverseʳ)    → satisfiesₖ M f-inverseʳ
    (base r-+-comm)      → satisfiesₖ M f-+-comm
    (base r-·-assoc)     → satisfiesₖ M f-·-assoc
    (base r-·-identityˡ) → satisfiesₖ M f-·-identityˡ
    (base r-·-identityʳ) → satisfiesₖ M f-·-identityʳ
    (base r-·-comm)      → satisfiesₖ M f-·-comm
    (base r-distribˡ)    → satisfiesₖ M f-distribˡ
    r-distribʳ (x ∷ y ∷ z ∷ []) _ →
      CommutativeRingᴬ.distribʳ (CommutativeRing.homRing (modelRing M) _) x y z
