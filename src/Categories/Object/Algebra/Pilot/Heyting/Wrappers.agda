{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Categories.Object.OrderedField and models of the syntactic theory
-- OrderedFieldN (coherent, with negative hypotheses, Negative) are the
-- same thing: the category OrderedFields of ordered field objects and
-- their homomorphisms is strongly equivalent to NModels OrderedFieldN
-- (OrderedFields≃Models), by functors that keep carriers and underlying
-- maps, with identity components. This needs only a regular extensive
-- category, like production's OrderedField: ¬ in ≤-antisymmetry is read
-- as refutation, never through Heyting subobjects. (WrappersHeyting
-- gives the Heyting-category reading.)
--
-- The ring of a model is built with the production fromElementLaws.
-- Because arities 0, 1, 2 are special-cased (X ^ 0 = ⊤, X ^ 1 = X,
-- X ^ 2 = X × X) and a nullary operation compiles to a global constant,
-- every axiom of OrderedFieldN reads, at a Vec of elements, exactly as
-- the corresponding field of OrderedField.
--
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.Algebra.Pilot.Heyting.Wrappers
  {o ℓ e} {𝒞 : Category o ℓ e}
  (regular : Regular 𝒞)
  (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (_,_; _×_; Σ-syntax)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Relation.Unary.All using ([]; _∷_)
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
open Core regular extensive using (cohᵉ)
open import Categories.Object.Algebra.Pilot.Heyting.Semantics regular extensive coh cohᵉ
  hiding (struct; satisfies; satisfiesₖ; fromKripke; Model; Models; Model⇒; arr; preserves-op; preserves-rel; id⇒; _∘⇒_)
open import Categories.Object.Algebra.Pilot.Heyting.Negative regular extensive
open import Categories.Object.Algebra.Pilot.Heyting.Examples

open Category 𝒞 hiding (op)

private
  ltᶠ : Fin 2 → Fin 2 → HFm OrderedFieldSig coh 2
  ltᶠ i j = HFm.rel f-lt (var i ∷ var j ∷ [])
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
-- OrderedField → NModel OrderedFieldN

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
  toModel-satisfies : (F : OrderedField) → Satisfies OrderedFieldN (toStruct F)
  toModel-satisfies F = KSat⇒Satisfies OrderedFieldN (toStruct F) λ where
      f-+-assoc       (x ∷ y ∷ z ∷ []) _ _ → H.+-assoc x y z
      f-+-identityˡ   (x ∷ [])         _ _ → H.+-identityˡ x
      f-+-identityʳ   (x ∷ [])         _ _ → H.+-identityʳ x
      f-inverseˡ      (x ∷ [])         _ _ → H.-‿inverseˡ x
      f-inverseʳ      (x ∷ [])         _ _ → H.-‿inverseʳ x
      f-+-comm        (x ∷ y ∷ [])     _ _ → H.+-comm x y
      f-·-assoc       (x ∷ y ∷ z ∷ []) _ _ → H.*-assoc x y z
      f-·-identityˡ   (x ∷ [])         _ _ → H.*-identityˡ x
      f-·-identityʳ   (x ∷ [])         _ _ → H.*-identityʳ x
      f-·-comm        (x ∷ y ∷ [])     _ _ → H.*-comm x y
      f-distribˡ      (x ∷ y ∷ z ∷ []) _ _ → H.distribˡ x y z
      f-<-asym        (x ∷ y ∷ [])     (p , q) _ → F.<-asym p q
      f-<-cotrans     (x ∷ y ∷ z ∷ []) p _ → F.<-cotrans p z
      f-≤-antisym     (x ∷ y ∷ [])     _ (nyx ∷ nxy ∷ []) →
        F.≤-antisym (OF.Relations.mk≤ (refuteᴿ (refute-F⇒K (toStruct F) (ltᶠ (suc zero) zero) (toEnv (x ∷ y ∷ [])) nyx)))
                    (OF.Relations.mk≤ (refuteᴿ (refute-F⇒K (toStruct F) (ltᶠ zero (suc zero)) (toEnv (x ∷ y ∷ [])) nxy)))
      f-0<1           []               _ _ →
        F.<-resp-≈ (F.∘-0 !) (F.∘-1 !) (F.<-stable ! F.0<1)
      f-+-mono-<      (x ∷ y ∷ z ∷ []) p _ → F.+-mono-< z p
      f-·-pos         (x ∷ y ∷ [])     (p , q) _ → F.·-pos p q
      f-#⇒invertible  (x ∷ [])         (c , l , r) _ →
        F.#⇒invertible (from F.#⇔
          (c , F.<-resp-≈ Equiv.refl (⟺ (F.∘-0 _)) l
             , F.<-resp-≈ (⟺ (F.∘-0 _)) Equiv.refl r))
      f-invertible⇒#  (x ∷ y ∷ [])     eq _ →
        let (c , l , r) = to F.#⇔ (F.invertible⇒# eq)
        in c , F.<-resp-≈ Equiv.refl (F.∘-0 _) l
             , F.<-resp-≈ (F.∘-0 _) Equiv.refl r
    where
    module F = OrderedField F
    module H {Γ} = CommutativeRingᴬ (F.homRing Γ)

toModel : OrderedField → NModel OrderedFieldN
toModel F .NModel.struct    = toStruct F
toModel F .NModel.satisfies = toModel-satisfies F

------------------------------------------------------------------------
-- NModel OrderedFieldN → OrderedField

opaque
  modelLaws : (M : NModel OrderedFieldN) →
              ElementLaws (op (struct M) r-add) (op (struct M) r-mul) (op (struct M) r-zero) (op (struct M) r-one) (op (struct M) r-neg)
  modelLaws M =
    record
      { +-assoc     = λ x y z → satisfiesₖ M f-+-assoc (x ∷ y ∷ z ∷ []) _ []
      ; +-identityˡ = λ x → satisfiesₖ M f-+-identityˡ (x ∷ []) _ []
      ; +-identityʳ = λ x → satisfiesₖ M f-+-identityʳ (x ∷ []) _ []
      ; -‿inverseˡ  = λ x → satisfiesₖ M f-inverseˡ (x ∷ []) _ []
      ; -‿inverseʳ  = λ x → satisfiesₖ M f-inverseʳ (x ∷ []) _ []
      ; ·-assoc     = λ x y z → satisfiesₖ M f-·-assoc (x ∷ y ∷ z ∷ []) _ []
      ; ·-identityˡ = λ x → satisfiesₖ M f-·-identityˡ (x ∷ []) _ []
      ; ·-identityʳ = λ x → satisfiesₖ M f-·-identityʳ (x ∷ []) _ []
      ; +-comm      = λ x y → satisfiesₖ M f-+-comm (x ∷ y ∷ []) _ []
      ; ·-comm      = λ x y → satisfiesₖ M f-·-comm (x ∷ y ∷ []) _ []
      ; distribˡ    = λ x y z → satisfiesₖ M f-distribˡ (x ∷ y ∷ z ∷ []) _ []
      }

modelRing : NModel OrderedFieldN → CommutativeRing
modelRing M .CommutativeRing.Carrier           = Carrier (struct M)
modelRing M .CommutativeRing.isCommutativeRing =
  fromElementLaws (op (struct M) r-add) (op (struct M) r-mul) (op (struct M) r-zero) (op (struct M) r-one) (op (struct M) r-neg) (modelLaws M)

-- The order laws of a model, opaque.
module ModelLaws (M : NModel OrderedFieldN) where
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
    <-asymᴹ {x = x} {y} p q = satisfiesₖ M f-<-asym (x ∷ y ∷ []) (p , q) []

    <-cotransᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x < y → ∀ z →
                 Σ[ c ∈ BinaryCover Γ ] (x ∘ BinaryCover.e₁ c < z ∘ BinaryCover.e₁ c ×
                                         z ∘ BinaryCover.e₂ c < y ∘ BinaryCover.e₂ c)
    <-cotransᴹ {x = x} {y} p z = satisfiesₖ M f-<-cotrans (x ∷ y ∷ z ∷ []) p []

    ≤-antisymᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x ≤ y → y ≤ x → x ≈ y
    ≤-antisymᴹ {x = x} {y} p q =
      satisfiesₖ M f-≤-antisym (x ∷ y ∷ []) _
        ( refute-K⇒F (struct M) (ltᶠ (suc zero) zero) (toEnv (x ∷ y ∷ [])) (refuted (_≤_.refute p))
        ∷ refute-K⇒F (struct M) (ltᶠ zero (suc zero)) (toEnv (x ∷ y ∷ [])) (refuted (_≤_.refute q)) ∷ [] )

    0<1ᴹ : 0# {⊤} < 1#
    0<1ᴹ = satisfiesₖ M f-0<1 [] _ []

    +-mono-<ᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} (z : Γ ⇒ Carrier (struct M)) → x < y → x + z < y + z
    +-mono-<ᴹ {x = x} {y} z p = satisfiesₖ M f-+-mono-< (x ∷ y ∷ z ∷ []) p []

    ·-posᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → 0# < x → 0# < y → 0# < x · y
    ·-posᴹ {x = x} {y} p q = satisfiesₖ M f-·-pos (x ∷ y ∷ []) (p , q) []

    #⇒invertibleᴹ : ∀ {Γ} {x : Γ ⇒ Carrier (struct M)} → x # 0# →
                    Locally (λ k → Σ[ y ∈ _ ⇒ Carrier (struct M) ] (x ∘ k) · y ≈ 1#)
    #⇒invertibleᴹ {x = x} p =
      let (c , l , r) = to #⇔ p
      in satisfiesₖ M f-#⇒invertible (x ∷ [])
           (c , ⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (R.∘-0 _)) l
              , ⊩-resp-≈ (⟨⟩-cong₂ (R.∘-0 _) Equiv.refl) r) []

    invertible⇒#ᴹ : ∀ {Γ} {x y : Γ ⇒ Carrier (struct M)} → x · y ≈ 1# → x # 0#
    invertible⇒#ᴹ {x = x} {y} eq =
      let (c , l , r) = satisfiesₖ M f-invertible⇒# (x ∷ y ∷ []) eq []
      in from #⇔
           (c , ⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (⟺ (R.∘-0 _))) l
              , ⊩-resp-≈ (⟨⟩-cong₂ (⟺ (R.∘-0 _)) Equiv.refl) r)

fromModel : NModel OrderedFieldN → OrderedField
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

toModel⇒ : ∀ {F G : OrderedField} → OrderedField⇒ F G → NModel⇒ (toModel F) (toModel G)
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

fromModel⇒ : ∀ {M N : NModel OrderedFieldN} → NModel⇒ M N → OrderedField⇒ (fromModel M) (fromModel N)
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
-- The strong equivalence OrderedFields ≃ NModels OrderedFieldN

ToModels : Functor OrderedFields (NModels OrderedFieldN)
ToModels = record
  { F₀           = toModel
  ; F₁           = toModel⇒
  ; identity     = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈     = λ p → p
  }

FromModels : Functor (NModels OrderedFieldN) OrderedFields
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

  model-round : ∀ (M : NModel OrderedFieldN) → NModel⇒ (toModel (Functor.F₀ FromModels M)) M
  model-round M = record
    { arr           = id
    ; preserves-op  = λ where
        r-add  → idOp 2 Equiv.refl
        r-zero → idOp 0 Equiv.refl
        r-neg  → idOp 1 Equiv.refl
        r-mul  → idOp 2 Equiv.refl
        r-one  → idOp 0 Equiv.refl
    ; preserves-rel = λ where
        f-lt → preserves-rel (id⇒ᴺ {M = M}) f-lt
    }

  model-round⁻¹ : ∀ (M : NModel OrderedFieldN) → NModel⇒ M (toModel (Functor.F₀ FromModels M))
  model-round⁻¹ M = record
    { arr           = id
    ; preserves-op  = λ where
        r-add  → idOp 2 Equiv.refl
        r-zero → idOp 0 Equiv.refl
        r-neg  → idOp 1 Equiv.refl
        r-mul  → idOp 2 Equiv.refl
        r-one  → idOp 0 Equiv.refl
    ; preserves-rel = λ where
        f-lt → preserves-rel (id⇒ᴺ {M = M}) f-lt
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

OrderedFields≃Models : StrongEquivalence OrderedFields (NModels OrderedFieldN)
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

