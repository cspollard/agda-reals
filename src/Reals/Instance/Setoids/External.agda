{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: an external ordered Heyting field (Data.Real.Abstract.Field) is
-- an ordered field object in Setoids ℓ ℓ.
--
-- The carrier is the setoid (A, ≈), the ring operations are the field's
-- (Reals.Instance.Setoids.Ring), and the order is the subsetoid
-- { (x , y) | x < y } of A × A. An element Γ ⇒ A is a family of elements
-- of A, and each internal statement unfolds to the pointwise one:
--
--   x < y  at Γ   iff   ∀ γ. x γ < y γ        (<⇔)
--   x ≤ y         iff   ∀ γ. x γ ≤ y γ        (≤⇔)
--   x # y         iff   ∀ γ. x γ # y γ        (#⇔)
--
-- Covers are surjections. A case split by cotransitivity is the binary
-- cover by the two pieces of Γ (splitCover), and a choice of inverse (or
-- of a natural number, a limit, ...) is made on the discrete cover, Γ
-- with propositional equality, so it need not respect ≈. Locally at Γ
-- is read pointwise in Reals.Instance.Setoids.External.Locally.
--
-- This is the generalisation of what Reals.Instance.Setoids.OrderedField
-- did for Bishop's reals; that module is now this one applied to
-- Data.Real.Bishop.Instances.
------------------------------------------------------------------------

open import Level using (Level)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

module Reals.Instance.Setoids.External {ℓ : Level} (E : OrderedHeytingField ℓ ℓ ℓ ℓ) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic using (tt)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Function.Bundles using (_⟨$⟩_; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

open import Reals.Instance.Setoids.Ring ℓ using (ringObject; plus-≈; times-≈; negate-≈)
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ)

open import Categories.Object.Initial 𝒮 using (IsInitial)
open Category 𝒮 using (Obj; _⇒_; _∘_; _≈_)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; swap) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)

private
  module A = OrderedHeytingField E

------------------------------------------------------------------------
-- The ring object and the order

ℝᴿ : CommutativeRing
ℝᴿ = ringObject A.commutativeRing

ℝₛ : Obj
ℝₛ = CommutativeRing.Carrier ℝᴿ

LtS : Obj
LtS = restrictₛ (ℝₛ ×ᶜ ℝₛ) (λ p → proj₁ p A.< proj₂ p)

<ₛ : Sub (ℝₛ ×ᶜ ℝₛ)
<ₛ = LtS , record { mor = restrictι _ ; mono = λ _ _ e → e }

open Relations ℝᴿ <ₛ public
open CommutativeRing ℝᴿ public using (0#; 1#; _+_; _·_; _-_; -_)

private
  variable
    Γ : Obj

------------------------------------------------------------------------
-- The relations are pointwise

∈<⇒ : ∀ {a b} → (a , b) ∈ <ₛ → a A.< b
∈<⇒ (mk∈ ((a′ , b′) , p) (a′≃a , b′≃b)) = A.<-respˡ-≈ a′≃a (A.<-respʳ-≈ b′≃b p)

<⇒∈ : ∀ {a b} → a A.< b → (a , b) ∈ <ₛ
<⇒∈ p = mk∈ (_ , p) (A.refl , A.refl)

<⇔ : ∀ {x y : Γ ⇒ ℝₛ} → x < y ⇔ (∀ γ → x ⟨$⟩ γ A.< y ⟨$⟩ γ)
<⇔ {x = x} {y} = mk⇔
  (λ p γ → ∈<⇒ (to (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = <ₛ}) p γ))
  (λ h → from (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = <ₛ}) λ γ → <⇒∈ (h γ))

≤⇔ : ∀ {x y : Γ ⇒ ℝₛ} → x ≤ y ⇔ (∀ γ → x ⟨$⟩ γ A.≤ y ⟨$⟩ γ)
≤⇔ {Γ} {x} {y} = mk⇔
  (λ (mk≤ r) γ yx →
     initial⇒empty (r (pt Γ γ) (from (<⇔ {x = y ∘ pt Γ γ} {x ∘ pt Γ γ}) λ _ → yx)) tt)
  (λ h → mk≤ λ g yx → empty⇒initial λ δ →
     h (g ⟨$⟩ δ) (to (<⇔ {x = y ∘ g} {x ∘ g}) yx δ))

#⇔ : ∀ {x y : Γ ⇒ ℝₛ} → x # y ⇔ (∀ γ → x ⟨$⟩ γ A.# y ⟨$⟩ γ)
#⇔ {x = x} {y} = mk⇔
  (λ p γ → from A.#⇔<⊎> (case to (∈-∨ {φ = <ₛ} {swap ^* <ₛ}) (to (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = #ₛ}) p γ) of λ where
     (inj₁ l) → inj₁ (∈<⇒ l)
     (inj₂ r) → inj₂ (∈<⇒ (to (∈-^* swap {φ = <ₛ}) r))))
  (λ h → from (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = #ₛ}) λ γ → from (∈-∨ {φ = <ₛ} {swap ^* <ₛ}) (case to A.#⇔<⊎> (h γ) of λ where
     (inj₁ l) → inj₁ (<⇒∈ l)
     (inj₂ r) → inj₂ (from (∈-^* swap {φ = <ₛ}) (<⇒∈ r))))

------------------------------------------------------------------------
-- The ring operations, pointwise

+-pt : ∀ (x z : Γ ⇒ ℝₛ) γ → (x + z) ⟨$⟩ γ A.≈ (x ⟨$⟩ γ) A.+ (z ⟨$⟩ γ)
+-pt x z γ = plus-≈ A.commutativeRing (x ⟨$⟩ γ) (z ⟨$⟩ γ)

·-pt : ∀ (x z : Γ ⇒ ℝₛ) γ → (x · z) ⟨$⟩ γ A.≈ (x ⟨$⟩ γ) A.* (z ⟨$⟩ γ)
·-pt x z γ = times-≈ A.commutativeRing (x ⟨$⟩ γ) (z ⟨$⟩ γ)

-pt : ∀ (x z : Γ ⇒ ℝₛ) γ → (x - z) ⟨$⟩ γ A.≈ (x ⟨$⟩ γ) A.- (z ⟨$⟩ γ)
-pt x z γ = A.trans (+-pt x (CommutativeRing.-_ ℝᴿ z) γ)
  (A.+-cong A.refl (negate-≈ A.commutativeRing (z ⟨$⟩ γ)))

0-pt : ∀ γ → (0# {Γ}) ⟨$⟩ γ A.≈ A.0#
0-pt _ = A.refl

1-pt : ∀ γ → (1# {Γ}) ⟨$⟩ γ A.≈ A.1#
1-pt _ = A.refl

------------------------------------------------------------------------
-- The axioms, one typed lemma each

private
  neg0 : A.- A.0# A.≈ A.0#
  neg0 = A.trans (A.sym (A.+-identityʳ (A.- A.0#))) (A.-‿inverseˡ A.0#)

  sub0 : ∀ x → x A.- A.0# A.≈ x
  sub0 x = A.trans (A.+-cong A.refl neg0) (A.+-identityʳ x)

ℝ<-asym : ∀ {x y : Γ ⇒ ℝₛ} → x < y → y < x → IsInitial Γ
ℝ<-asym {Γ} {x} {y} p q = empty⇒initial go
  where
  go : Setoid.Carrier Γ → ⊥
  go γ = A.irrefl {x ⟨$⟩ γ} {x ⟨$⟩ γ} A.refl
           (A.<-trans {x ⟨$⟩ γ} {y ⟨$⟩ γ} {x ⟨$⟩ γ} (to (<⇔ {Γ} {x} {y}) p γ) (to (<⇔ {Γ} {y} {x}) q γ))

ℝ<-cotrans : ∀ {x y : Γ ⇒ ℝₛ} → x < y → ∀ z →
             Σ[ c ∈ BinaryCover Γ ] (x ∘ BinaryCover.e₁ c < z ∘ BinaryCover.e₁ c × z ∘ BinaryCover.e₂ c < y ∘ BinaryCover.e₂ c)
ℝ<-cotrans {Γ} {x} {y} p z = c , l , r
  where
  P Q : Setoid.Carrier Γ → Set ℓ
  P γ = x ⟨$⟩ γ A.< z ⟨$⟩ γ
  Q γ = z ⟨$⟩ γ A.< y ⟨$⟩ γ
  c : BinaryCover Γ
  c = splitCover P Q λ γ → A.cotrans {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (<⇔ {Γ} {x} {y}) p γ) (z ⟨$⟩ γ)
  l : x ∘ BinaryCover.e₁ c < z ∘ BinaryCover.e₁ c
  l = from (<⇔ {restrictₛ Γ P} {x ∘ BinaryCover.e₁ c} {z ∘ BinaryCover.e₁ c}) proj₂
  r : z ∘ BinaryCover.e₂ c < y ∘ BinaryCover.e₂ c
  r = from (<⇔ {restrictₛ Γ Q} {z ∘ BinaryCover.e₂ c} {y ∘ BinaryCover.e₂ c}) proj₂

ℝ≤-antisym : ∀ {x y : Γ ⇒ ℝₛ} → x ≤ y → y ≤ x → ∀ {γ} → x ⟨$⟩ γ A.≈ y ⟨$⟩ γ
ℝ≤-antisym {Γ} {x} {y} p q {γ} =
  A.≤-antisym {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (≤⇔ {Γ} {x} {y}) p γ) (to (≤⇔ {Γ} {y} {x}) q γ)

ℝ0<1 : 0# {⋆} < 1#
ℝ0<1 = from (<⇔ {⋆} {0#} {1#}) λ _ → A.0<1

-- transport _<_ along ≈ on both sides
<-resp : ∀ {a a′ b b′} → a A.≈ a′ → b A.≈ b′ → a A.< b → a′ A.< b′
<-resp p q r = A.<-respˡ-≈ p (A.<-respʳ-≈ q r)

ℝ+-mono-< : ∀ {x y : Γ ⇒ ℝₛ} (z : Γ ⇒ ℝₛ) → x < y → x + z < y + z
ℝ+-mono-< {Γ} {x} {y} z p = from (<⇔ {Γ} {x + z} {y + z}) λ γ →
  <-resp {(x ⟨$⟩ γ) A.+ (z ⟨$⟩ γ)} {(x + z) ⟨$⟩ γ} {(y ⟨$⟩ γ) A.+ (z ⟨$⟩ γ)} {(y + z) ⟨$⟩ γ}
    (A.sym (+-pt x z γ)) (A.sym (+-pt y z γ))
    (A.+-mono-< {x ⟨$⟩ γ} {y ⟨$⟩ γ} (z ⟨$⟩ γ) (to (<⇔ {Γ} {x} {y}) p γ))

ℝ·-pos : ∀ {x y : Γ ⇒ ℝₛ} → 0# < x → 0# < y → 0# < x · y
ℝ·-pos {Γ} {x} {y} p q = from (<⇔ {Γ} {0#} {x · y}) λ γ →
  A.<-respʳ-≈ {A.0#} {(x ⟨$⟩ γ) A.* (y ⟨$⟩ γ)} {(x · y) ⟨$⟩ γ}
    (A.sym (·-pt x y γ))
    (A.*-pos {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (<⇔ {Γ} {0#} {x}) p γ) (to (<⇔ {Γ} {0#} {y}) q γ))

-- Pointwise apartness from zero, and the pointwise inverse; the inverse
-- is a map out of the discrete cover, so it need not respect ≈.
#0-pt : ∀ (x : Γ ⇒ ℝₛ) → x # 0# → ∀ γ → x ⟨$⟩ γ A.# A.0#
#0-pt {Γ} x p = to (#⇔ {Γ} {x} {0#}) p

invₛ : ∀ (x : Γ ⇒ ℝₛ) → (∀ γ → x ⟨$⟩ γ A.# A.0#) → discrete Γ ⇒ ℝₛ
invₛ x h = record
  { to   = λ γ → proj₁ (A.#⇒invertible (h γ))
  ; cong = λ { {γ} ≡.refl → A.refl } }

ℝ#⇒invertible : ∀ {x : Γ ⇒ ℝₛ} → x # 0# →
                Locally (λ k → Σ[ y ∈ _ ⇒ ℝₛ ] (x ∘ k) · y ≈ 1#)
ℝ#⇒invertible {Γ} {x} p = discreteCover Γ ▸ (y , λ {γ} → eq γ)
  where
  x#0 : ∀ γ → x ⟨$⟩ γ A.# A.0#
  x#0 = #0-pt x p
  y : discrete Γ ⇒ ℝₛ
  y = invₛ x x#0
  x′ : discrete Γ ⇒ ℝₛ
  x′ = x ∘ Cover.cover (discreteCover Γ)
  eq : ∀ γ → (x′ · y) ⟨$⟩ γ A.≈ A.1#
  eq γ = A.trans (·-pt x′ y γ) (proj₂ (A.#⇒invertible (x#0 γ)))

ℝinvertible⇒# : ∀ {x y : Γ ⇒ ℝₛ} → x · y ≈ 1# → x # 0#
ℝinvertible⇒# {Γ} {x} {y} e = from (#⇔ {Γ} {x} {0#}) go
  where
  go : ∀ γ → x ⟨$⟩ γ A.# A.0#
  go γ = A.invertible⇒# {x ⟨$⟩ γ} {y ⟨$⟩ γ} (A.trans (A.sym (·-pt x y γ)) (e {γ}))

------------------------------------------------------------------------
-- The ordered field object

isPseudoOrder : IsPseudoOrder ℝᴿ
isPseudoOrder = record
  { <ₛ        = <ₛ
  ; <-asym    = ℝ<-asym
  ; <-cotrans = ℝ<-cotrans
  ; ≤-antisym = ℝ≤-antisym
  }

isOrderedField : IsOrderedField ℝᴿ
isOrderedField = record
  { isPseudoOrder = isPseudoOrder
  ; 0<1           = ℝ0<1
  ; +-mono-<      = ℝ+-mono-<
  ; ·-pos         = ℝ·-pos
  ; #⇒invertible  = ℝ#⇒invertible
  ; invertible⇒#  = λ {Γ} {x} {y} → ℝinvertible⇒# {Γ} {x} {y}
  }

orderedField : OrderedField
orderedField = record { commutativeRing = ℝᴿ ; isOrderedField = isOrderedField }
