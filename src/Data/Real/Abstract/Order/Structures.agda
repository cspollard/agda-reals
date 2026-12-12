{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Pseudo-orders: strict orders that are asymmetric and cotransitive,
-- with the non-strict order _≤_ defined as the negation of the converse
-- strict one, in the sense of Troelstra–van Dalen, Constructivism in
-- Mathematics I, Def. 5.2.1, and Bridges–Vîță, Techniques of
-- Constructive Analysis, §2.1 (the HoTT book, §11.2, calls these strict
-- pseudo-orders).
--
--   x < y → ¬ y < x                       (asym)
--   x < y → x < z ∨ z < y                 (cotrans)
--   ¬ y < x → ¬ x < y → x ≈ y             (≤-antisym, "tightness")
--
-- An apartness relation _#_ is an extra parameter of the second
-- structure; it must agree with _<_ via  x # y ⇔ x < y ∨ y < x.
-- Stdlib has IsStrictPartialOrder and IsApartnessRelation but no
-- structure with cotransitivity and tightness for _<_.
------------------------------------------------------------------------

open import Relation.Binary.Core using (Rel; _⇒_)

module Data.Real.Abstract.Order.Structures
  {a ℓ} {A : Set a} (_≈_ : Rel A ℓ) where

open import Level using (_⊔_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; swap; map)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Relation.Binary.Definitions
  using (Cotransitive; Tight; Irreflexive; Asymmetric; Transitive; Reflexive; Symmetric; _Respects₂_; _Respectsˡ_; _Respectsʳ_)
open import Relation.Binary.Structures
  using (IsEquivalence; IsStrictPartialOrder; IsPartialOrder; IsPreorder; IsApartnessRelation)
open import Relation.Nullary.Negation.Core using (¬_)

record IsPseudoOrder {ℓ₂} (_<_ : Rel A ℓ₂) : Set (a ⊔ ℓ ⊔ ℓ₂) where
  field
    isEquivalence : IsEquivalence _≈_
    <-resp-≈      : _<_ Respects₂ _≈_
    asym          : Asymmetric _<_
    cotrans       : Cotransitive _<_
    ≤-antisym     : ∀ {x y} → ¬ y < x → ¬ x < y → x ≈ y

  module Eq = IsEquivalence isEquivalence

  infix 4 _≤_
  _≤_ : Rel A ℓ₂
  x ≤ y = ¬ y < x

  <-respʳ-≈ : _<_ Respectsʳ _≈_
  <-respʳ-≈ = proj₁ <-resp-≈

  <-respˡ-≈ : _<_ Respectsˡ _≈_
  <-respˡ-≈ = proj₂ <-resp-≈

  irrefl : Irreflexive _≈_ _<_
  irrefl x≈y x<y = asym x<x x<x
    where
    x<x = <-respʳ-≈ (Eq.sym x≈y) x<y

  trans : Transitive _<_
  trans {x} {y} {z} x<y y<z with cotrans x<y z
  ... | inj₁ x<z = x<z
  ... | inj₂ z<y = ⊥-elim (asym y<z z<y)

  isStrictPartialOrder : IsStrictPartialOrder _≈_ _<_
  isStrictPartialOrder = record
    { isEquivalence = isEquivalence
    ; irrefl        = irrefl
    ; trans         = trans
    ; <-resp-≈      = <-resp-≈
    }

  <⇒≤ : _<_ ⇒ _≤_
  <⇒≤ x<y y<x = asym x<y y<x

  ≤-reflexive : _≈_ ⇒ _≤_
  ≤-reflexive x≈y y<x = irrefl (Eq.sym x≈y) y<x

  ≤-refl : Reflexive _≤_
  ≤-refl = ≤-reflexive Eq.refl

  ≤-trans : Transitive _≤_
  ≤-trans {x} {y} {z} x≤y y≤z z<x with cotrans z<x y
  ... | inj₁ z<y = y≤z z<y
  ... | inj₂ y<x = x≤y y<x

  ≤-respʳ-≈ : _≤_ Respectsʳ _≈_
  ≤-respʳ-≈ y≈y′ x≤y y′<x = x≤y (<-respˡ-≈ (Eq.sym y≈y′) y′<x)

  ≤-respˡ-≈ : _≤_ Respectsˡ _≈_
  ≤-respˡ-≈ x≈x′ x≤y y<x′ = x≤y (<-respʳ-≈ (Eq.sym x≈x′) y<x′)

  ≤-resp-≈ : _≤_ Respects₂ _≈_
  ≤-resp-≈ = ≤-respʳ-≈ , ≤-respˡ-≈

  ≤-antisym′ : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y
  ≤-antisym′ = ≤-antisym

  ≤-isPreorder : IsPreorder _≈_ _≤_
  ≤-isPreorder = record
    { isEquivalence = isEquivalence
    ; reflexive     = ≤-reflexive
    ; trans         = ≤-trans
    }

  ≤-isPartialOrder : IsPartialOrder _≈_ _≤_
  ≤-isPartialOrder = record
    { isPreorder = ≤-isPreorder
    ; antisym    = ≤-antisym′
    }

  <-≤-trans : ∀ {x y z} → x < y → y ≤ z → x < z
  <-≤-trans {x} {y} {z} x<y y≤z with cotrans x<y z
  ... | inj₁ x<z = x<z
  ... | inj₂ z<y = ⊥-elim (y≤z z<y)

  ≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
  ≤-<-trans {x} {y} {z} x≤y y<z with cotrans y<z x
  ... | inj₁ y<x = ⊥-elim (x≤y y<x)
  ... | inj₂ x<z = x<z

-- An apartness relation compatible with the order.
record IsApartnessPseudoOrder {ℓ₂ ℓ₃} (_#_ : Rel A ℓ₂) (_<_ : Rel A ℓ₃)
                              : Set (a ⊔ ℓ ⊔ ℓ₂ ⊔ ℓ₃) where
  field
    isPseudoOrder : IsPseudoOrder _<_
    #⇔<⊎>         : ∀ {x y} → x # y ⇔ (x < y ⊎ y < x)

  open IsPseudoOrder isPseudoOrder public

  private
    to : ∀ {x y} → x # y → x < y ⊎ y < x
    to {x} {y} = Equivalence.to (#⇔<⊎> {x} {y})

    from : ∀ {x y} → x < y ⊎ y < x → x # y
    from {x} {y} = Equivalence.from (#⇔<⊎> {x} {y})

  #-respʳ-≈ : _#_ Respectsʳ _≈_
  #-respʳ-≈ y≈y′ x#y = from (map (<-respʳ-≈ y≈y′) (<-respˡ-≈ y≈y′) (to x#y))

  #-respˡ-≈ : _#_ Respectsˡ _≈_
  #-respˡ-≈ x≈x′ x#y = from (map (<-respˡ-≈ x≈x′) (<-respʳ-≈ x≈x′) (to x#y))

  #-resp-≈ : _#_ Respects₂ _≈_
  #-resp-≈ = #-respʳ-≈ , #-respˡ-≈

  #-irrefl : Irreflexive _≈_ _#_
  #-irrefl x≈y x#y with to x#y
  ... | inj₁ x<y = irrefl x≈y x<y
  ... | inj₂ y<x = irrefl (Eq.sym x≈y) y<x

  #-sym : Symmetric _#_
  #-sym x#y = from (swap (to x#y))

  #-cotrans : Cotransitive _#_
  #-cotrans x#y z with to x#y
  ... | inj₁ x<y with cotrans x<y z
  ...   | inj₁ x<z = inj₁ (from (inj₁ x<z))
  ...   | inj₂ z<y = inj₂ (from (inj₁ z<y))
  #-cotrans x#y z | inj₂ y<x with cotrans y<x z
  ...   | inj₁ y<z = inj₂ (from (inj₂ y<z))
  ...   | inj₂ z<x = inj₁ (from (inj₂ z<x))

  isApartnessRelation : IsApartnessRelation _≈_ _#_
  isApartnessRelation = record
    { irrefl  = #-irrefl
    ; sym     = #-sym
    ; cotrans = #-cotrans
    }

  #-tight : Tight _≈_ _#_
  #-tight x y = (λ ¬x#y → ≤-antisym (λ y<x → ¬x#y (from (inj₂ y<x))) (λ x<y → ¬x#y (from (inj₁ x<y))))
                , λ x≈y → #-irrefl x≈y
