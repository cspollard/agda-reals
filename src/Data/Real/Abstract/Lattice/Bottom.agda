{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Adding -∞ to a pseudo-ordered lattice, for max-folds over possibly
-- empty index sets (max-reduce, max-pool).  Nothing is constructed: the
-- carrier A ₋ with ⊥₋ and [_] is stdlib's
-- Relation.Nullary.Construct.Add.Infimum, the lifted equality and strict
-- order are its _≈₋_ and _<₋_ (…Add.Infimum.{Equality,Strict}), and the
-- lifted join is Algebra.Construct.Add.Identity.liftOp, whose unit is
-- ⊥₋ (the same Pointed type).  Only what stdlib lacks is proved here, as
-- candidates for upstreaming:
--
--   * liftOp _⊔_ is commutative and idempotent, so that (A ₋, liftOp _⊔_,
--     ⊥₋) is a stdlib IsIdempotentCommutativeMonoid;
--   * _<₋_ is a pseudo-order (IsPseudoOrder) when _<_ is, with the lifted
--     _≤_ as defined there (¬ y <₋ x);
--   * [_] preserves and reflects _<_, _≤_, _≈_ and _⊔_;
--   * a fold of liftOp _⊔_ over a nonempty list of [ x ]'s is [ ] of the
--     fold of _⊔_ (foldr₁), so that folds may be done in A ₋ and then
--     read back.
--
-- _≤₋_ of stdlib (…Infimum.NonStrict) is built from a given ≤ on A,
-- constructor by constructor; here  x ≤ y  is  ¬ y < x, so the lifted
-- order is  ¬ y <₋ x  (what IsPseudoOrder _≈₋_ _<₋_ defines as _≤_),
-- and the two lifts are related by ≤₋⇔¬<₋.  Everything else is stated
-- with ¬ _<₋_, in the style of Order.Structures.
------------------------------------------------------------------------

open import Algebra.Core using (Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Lattice.Bottom
  {a ℓ ℓ₂} {A : Set a} {_≈_ : Rel A ℓ} {_<_ : Rel A ℓ₂} {_⊔_ _⊓_ : Op₂ A}
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Algebra.Bundles using (IdempotentCommutativeMonoid)
open import Data.Empty using (⊥-elim)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.List.NonEmpty.Base as List⁺ using (List⁺; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Sum.Base
open import Function.Bundles using (_⇔_; mk⇔)
open import Algebra.Structures _≈_ using (IsMagma; IsSemigroup)
open import Algebra.Definitions using (Commutative; Idempotent)
open import Algebra.Construct.Add.Identity using (liftOp; isMonoid; cong₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Construct.Add.Infimum using (_₋; ⊥₋; [_])
open import Relation.Binary.Construct.Add.Infimum.Equality _≈_
  using (_≈₋_; ⊥₋≈⊥₋; ≈₋-refl; ≈₋-isEquivalence; [≈]-injective; [_])
open import Relation.Binary.Construct.Add.Infimum.Strict _<_
  using (_<₋_; ⊥₋<[_]; [<]-injective; <₋-asym; <₋-resp-≈₋; [_])

open import Data.Real.Abstract.Order.Structures _≈₋_ using (IsPseudoOrder)
open import Data.Real.Abstract.Lattice.Properties L
  using (⊔-comm; ⊔-assoc; ⊔-idem)
open IsPseudoOrderedLattice L
  using (isPseudoOrder; isEquivalence; <-resp-≈; asym; cotrans; ≤-antisym; ⊔-cong; _≤_; module Eq)
open import Relation.Binary.Construct.Add.Infimum.NonStrict _≤_
  using (_≤₋_; ⊥₋≤_; [≤]-injective; [_])
open import Algebra.Structures _≈₋_
  using (IsCommutativeMonoid; IsIdempotentCommutativeMonoid)

-- The lifted join: [ x ] ⊔₋ [ y ] = [ x ⊔ y ], and ⊥₋ is the unit.
infixr 6 _⊔₋_
_⊔₋_ : Op₂ (A ₋)
_⊔₋_ = liftOp _⊔_

------------------------------------------------------------------------
-- The lifted pseudo-order

<₋-cotrans : ∀ {x y} → x <₋ y → ∀ z → x <₋ z ⊎ z <₋ y
<₋-cotrans ⊥₋<[ l ] ⊥₋    = inj₂ ⊥₋<[ l ]
<₋-cotrans ⊥₋<[ l ] [ c ] = inj₁ ⊥₋<[ c ]
<₋-cotrans [ p ]    ⊥₋    = inj₂ ⊥₋<[ _ ]
<₋-cotrans [ p ]    [ c ] = Data.Sum.Base.map [_] [_] (cotrans p c)

≤₋-antisym : ∀ {x y} → ¬ y <₋ x → ¬ x <₋ y → x ≈₋ y
≤₋-antisym {⊥₋}   {⊥₋}   _  _  = ⊥₋≈⊥₋
≤₋-antisym {⊥₋}   {[ b ]} _  h₂ = ⊥-elim (h₂ ⊥₋<[ b ])
≤₋-antisym {[ a ]} {⊥₋}  h₁ _  = ⊥-elim (h₁ ⊥₋<[ a ])
≤₋-antisym {[ a ]} {[ b ]} h₁ h₂ = [ ≤-antisym (λ b<a → h₁ [ b<a ]) (λ a<b → h₂ [ a<b ]) ]

isPseudoOrder₋ : IsPseudoOrder _<₋_
isPseudoOrder₋ = record
  { isEquivalence = ≈₋-isEquivalence isEquivalence
  ; <-resp-≈      = <₋-resp-≈₋ <-resp-≈
  ; asym          = <₋-asym asym
  ; cotrans       = <₋-cotrans
  ; ≤-antisym     = ≤₋-antisym
  }

-- stdlib's _≤₋_ (from our ¬ y < x) and the negation of the converse
-- lifted strict order agree.
≤₋⇒¬<₋ : ∀ {x y} → x ≤₋ y → ¬ y <₋ x
≤₋⇒¬<₋ (⊥₋≤ _) ()
≤₋⇒¬<₋ [ p ]   [ q ] = p q

¬<₋⇒≤₋ : ∀ {x y} → ¬ y <₋ x → x ≤₋ y
¬<₋⇒≤₋ {⊥₋}   {y}    h = ⊥₋≤ y
¬<₋⇒≤₋ {[ a ]} {⊥₋}  h = ⊥-elim (h ⊥₋<[ a ])
¬<₋⇒≤₋ {[ a ]} {[ b ]} h = [ (λ b<a → h [ b<a ]) ]

≤₋⇔¬<₋ : ∀ {x y} → x ≤₋ y ⇔ (¬ y <₋ x)
≤₋⇔¬<₋ = mk⇔ ≤₋⇒¬<₋ ¬<₋⇒≤₋

------------------------------------------------------------------------
-- [_] preserves and reflects _<_, _≤_, _≈_ and _⊔_

[]-<⇔ : ∀ {x y} → x < y ⇔ [ x ] <₋ [ y ]
[]-<⇔ = mk⇔ [_] [<]-injective

[]-≤⇔ : ∀ {x y} → x ≤ y ⇔ [ x ] ≤₋ [ y ]
[]-≤⇔ = mk⇔ [_] [≤]-injective

[]-≈⇔ : ∀ {x y} → x ≈ y ⇔ [ x ] ≈₋ [ y ]
[]-≈⇔ = mk⇔ [_] [≈]-injective

[]-⊔ : ∀ x y → [ x ⊔ y ] ≈₋ ([ x ] ⊔₋ [ y ])
[]-⊔ x y = [ Eq.refl ]

------------------------------------------------------------------------
-- (A ₋, _⊔₋_, ⊥₋) is an idempotent commutative monoid

⊔₋-comm : Commutative _≈₋_ _⊔₋_
⊔₋-comm [ x ] [ y ] = [ ⊔-comm x y ]
⊔₋-comm [ x ] ⊥₋    = ≈₋-refl Eq.refl
⊔₋-comm ⊥₋    [ y ] = ≈₋-refl Eq.refl
⊔₋-comm ⊥₋    ⊥₋    = ⊥₋≈⊥₋

⊔₋-idem : Idempotent _≈₋_ _⊔₋_
⊔₋-idem [ x ] = [ ⊔-idem x ]
⊔₋-idem ⊥₋    = ⊥₋≈⊥₋

isIdempotentCommutativeMonoid : IsIdempotentCommutativeMonoid _⊔₋_ ⊥₋
isIdempotentCommutativeMonoid = record
  { isCommutativeMonoid = record
    { isMonoid = isMonoid isSemigroup
    ; comm     = ⊔₋-comm
    }
  ; idem = ⊔₋-idem
  }
  where
  isSemigroup : IsSemigroup _⊔_
  isSemigroup = record
    { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = ⊔-cong }
    ; assoc   = ⊔-assoc
    }

-- The bundle.
idempotentCommutativeMonoid : IdempotentCommutativeMonoid a (a ⊔ˡ ℓ)
idempotentCommutativeMonoid = record
  { Carrier = A ₋
  ; _≈_ = _≈₋_
  ; _∙_ = _⊔₋_
  ; ε   = ⊥₋
  ; isIdempotentCommutativeMonoid = isIdempotentCommutativeMonoid
  }

------------------------------------------------------------------------
-- Folds over nonempty lists: [ ] of the fold in A

fold-[] : ∀ xs → List.foldr _⊔₋_ ⊥₋ (List.map [_] (List⁺.toList xs)) ≈₋ [ List⁺.foldr₁ _⊔_ xs ]
fold-[] (x ∷ xs) = go x xs
  where
  go : ∀ x xs → List.foldr _⊔₋_ ⊥₋ (List.map [_] (x ∷ xs)) ≈₋ [ List⁺.foldr₁ _⊔_ (x ∷ xs) ]
  go x []       = ≈₋-refl Eq.refl
  go x (y ∷ ys) = cong₂ Eq.refl ⊔-cong (≈₋-refl Eq.refl) (go y ys)
