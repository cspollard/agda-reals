{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M6: Bishop's reals (M1) as an ordered field object in Setoids.
--
-- The carrier is the setoid (ℝ, ≃), the ring operations are those of M1,
-- and the order is the subsetoid { (x , y) | x < y } of ℝ × ℝ. An element
-- Γ ⇒ ℝ is a family of reals, and each internal statement unfolds to the
-- pointwise one: x < y at Γ iff x γ < y γ for all γ (<⇔), and likewise
-- for ≤ (≤⇔). Covers are surjections; a case split by cotransitivity is
-- the binary cover by the two pieces of Γ (splitCover), and a choice of
-- inverse (or of a natural number, a limit, ...) is made on the discrete
-- cover, Γ with propositional equality, so it need not respect ≈.
------------------------------------------------------------------------

module Reals.Instance.Setoids.OrderedField where

open import Level using (0ℓ)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic using (tt)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

import Reals.Bishop as B
open import Reals.Instance.Setoids.Ring 0ℓ using (ringObject; plus-≈; times-≈)
open import Categories.Internal.Instance.Setoids 0ℓ
open import Categories.Internal.Logic (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)
open import Categories.Object.OrderedField (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)

open import Categories.Object.Initial 𝒮 using (IsInitial)
open Category 𝒮 using (Obj; _⇒_; _∘_; id; _≈_)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; swap) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)
open Func using (cong)

------------------------------------------------------------------------
-- The ring object and the order

ℝᴿ : CommutativeRing
ℝᴿ = ringObject B.+-*-commutativeRing

ℝₛ : Obj
ℝₛ = CommutativeRing.Carrier ℝᴿ

LtS : Obj
LtS = restrictₛ (ℝₛ ×ᶜ ℝₛ) (λ p → proj₁ p B.< proj₂ p)

<ₛ : Sub (ℝₛ ×ᶜ ℝₛ)
<ₛ = LtS , record { mor = restrictι _ ; mono = λ _ _ e → e }

open Relations ℝᴿ <ₛ
open CommutativeRing ℝᴿ using (0#; 1#; _+_; _·_; _-_)

private
  variable
    Γ : Obj

------------------------------------------------------------------------
-- The relations are pointwise

∈<⇒ : ∀ {a b} → (a , b) ∈ <ₛ → a B.< b
∈<⇒ (mk∈ ((a′ , b′) , p) (a′≃a , b′≃b)) = B.<-respˡ-≃ a′≃a (B.<-respʳ-≃ b′≃b p)

<⇒∈ : ∀ {a b} → a B.< b → (a , b) ∈ <ₛ
<⇒∈ {a} {b} p = mk∈ ((a , b) , p) (B.≃-refl {a} , B.≃-refl {b})

<⇔ : ∀ {x y : Γ ⇒ ℝₛ} → x < y ⇔ (∀ γ → x ⟨$⟩ γ B.< y ⟨$⟩ γ)
<⇔ {x = x} {y} = mk⇔
  (λ p γ → ∈<⇒ (to (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = <ₛ}) p γ))
  (λ h → from (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = <ₛ}) λ γ → <⇒∈ (h γ))

≤⇔ : ∀ {x y : Γ ⇒ ℝₛ} → x ≤ y ⇔ (∀ γ → x ⟨$⟩ γ B.≤ y ⟨$⟩ γ)
≤⇔ {Γ} {x} {y} = mk⇔
  (λ (mk≤ r) γ → B.≯⇒≤ λ yx →
     initial⇒empty (r (pt Γ γ) (from (<⇔ {x = y ∘ pt Γ γ} {x ∘ pt Γ γ}) λ _ → yx)) tt)
  (λ h → mk≤ λ g yx → empty⇒initial λ δ →
     B.≤⇒≯ (h (g ⟨$⟩ δ)) (to (<⇔ {x = y ∘ g} {x ∘ g}) yx δ))

#⇔ : ∀ {x y : Γ ⇒ ℝₛ} → x # y ⇔ (∀ γ → x ⟨$⟩ γ B.# y ⟨$⟩ γ)
#⇔ {x = x} {y} = mk⇔
  (λ p γ → case to (∈-∨ {φ = <ₛ} {swap ^* <ₛ}) (to (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = #ₛ}) p γ) of λ where
     (inj₁ l) → inj₁ (∈<⇒ l)
     (inj₂ r) → inj₂ (∈<⇒ (to (∈-^* swap {φ = <ₛ}) r)))
  (λ h → from (⊩⇔∈ {a = ⟨ x , y ⟩} {φ = #ₛ}) λ γ → from (∈-∨ {φ = <ₛ} {swap ^* <ₛ}) (case h γ of λ where
     (inj₁ l) → inj₁ (<⇒∈ l)
     (inj₂ r) → inj₂ (from (∈-^* swap {φ = <ₛ}) (<⇒∈ r))))

------------------------------------------------------------------------
-- The ring operations, pointwise

+-pt : ∀ (x z : Γ ⇒ ℝₛ) γ → (x + z) ⟨$⟩ γ B.≃ (x ⟨$⟩ γ) B.+ (z ⟨$⟩ γ)
+-pt x z γ = plus-≈ B.+-*-commutativeRing (x ⟨$⟩ γ) (z ⟨$⟩ γ)

·-pt : ∀ (x z : Γ ⇒ ℝₛ) γ → (x · z) ⟨$⟩ γ B.≃ (x ⟨$⟩ γ) B.* (z ⟨$⟩ γ)
·-pt x z γ = times-≈ B.+-*-commutativeRing (x ⟨$⟩ γ) (z ⟨$⟩ γ)

------------------------------------------------------------------------
-- The axioms, one typed lemma each

private
  sub0 : ∀ x → x B.- B.0ℝ B.≃ x
  neg0 : B.- B.0ℝ B.≃ B.0ℝ
  neg0 = B.pointwise-≃ {B.- B.0ℝ} {B.0ℝ} λ _ → ≡.refl

  sub0 x = B.≃-trans {x B.- B.0ℝ} {x B.+ B.0ℝ} {x}
             (B.+-cong {x} {x} {B.- B.0ℝ} {B.0ℝ} (B.≃-refl {x}) neg0) (B.+-identityʳ x)

  -- transport _<_ along ≃ on both sides
  <-resp : ∀ {a a′ b b′} → a B.≃ a′ → b B.≃ b′ → a B.< b → a′ B.< b′
  <-resp {a} {a′} {b} {b′} p q r =
    B.<-respˡ-≃ {a} {a′} {b′} p (B.<-respʳ-≃ {a} {b} {b′} q r)

ℝ<-asym : ∀ {x y : Γ ⇒ ℝₛ} → x < y → y < x → IsInitial Γ
ℝ<-asym {Γ} {x} {y} p q = empty⇒initial go
  where
  go : Setoid.Carrier Γ → ⊥
  go γ = B.<-irrefl {x ⟨$⟩ γ} {x ⟨$⟩ γ} (B.≃-refl {x ⟨$⟩ γ})
           (B.<-trans {x ⟨$⟩ γ} {y ⟨$⟩ γ} {x ⟨$⟩ γ} (to (<⇔ {Γ} {x} {y}) p γ) (to (<⇔ {Γ} {y} {x}) q γ))

ℝ<-cotrans : ∀ {x y : Γ ⇒ ℝₛ} → x < y → ∀ z →
             Σ[ c ∈ BinaryCover Γ ] (x ∘ BinaryCover.e₁ c < z ∘ BinaryCover.e₁ c × z ∘ BinaryCover.e₂ c < y ∘ BinaryCover.e₂ c)
ℝ<-cotrans {Γ} {x} {y} p z = c , l , r
  where
  P Q : Setoid.Carrier Γ → Set
  P γ = x ⟨$⟩ γ B.< z ⟨$⟩ γ
  Q γ = z ⟨$⟩ γ B.< y ⟨$⟩ γ
  c : BinaryCover Γ
  c = splitCover P Q λ γ → B.<-cotrans {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (<⇔ {Γ} {x} {y}) p γ) (z ⟨$⟩ γ)
  l : x ∘ BinaryCover.e₁ c < z ∘ BinaryCover.e₁ c
  l = from (<⇔ {restrictₛ Γ P} {x ∘ BinaryCover.e₁ c} {z ∘ BinaryCover.e₁ c}) proj₂
  r : z ∘ BinaryCover.e₂ c < y ∘ BinaryCover.e₂ c
  r = from (<⇔ {restrictₛ Γ Q} {z ∘ BinaryCover.e₂ c} {y ∘ BinaryCover.e₂ c}) proj₂

ℝ≤-antisym : ∀ {x y : Γ ⇒ ℝₛ} → x ≤ y → y ≤ x → ∀ {γ} → x ⟨$⟩ γ B.≃ y ⟨$⟩ γ
ℝ≤-antisym {Γ} {x} {y} p q {γ} =
  B.≤-antisym {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (≤⇔ {Γ} {x} {y}) p γ) (to (≤⇔ {Γ} {y} {x}) q γ)

ℝ0<1 : 0# {⋆} < 1#
ℝ0<1 = from (<⇔ {⋆} {0#} {1#}) λ _ → B.0<1

ℝ+-mono-< : ∀ {x y : Γ ⇒ ℝₛ} (z : Γ ⇒ ℝₛ) → x < y → x + z < y + z
ℝ+-mono-< {Γ} {x} {y} z p = from (<⇔ {Γ} {x + z} {y + z}) λ γ →
  <-resp {(x ⟨$⟩ γ) B.+ (z ⟨$⟩ γ)} {(x + z) ⟨$⟩ γ} {(y ⟨$⟩ γ) B.+ (z ⟨$⟩ γ)} {(y + z) ⟨$⟩ γ}
    (B.≃-sym {(x + z) ⟨$⟩ γ} {(x ⟨$⟩ γ) B.+ (z ⟨$⟩ γ)} (+-pt x z γ))
    (B.≃-sym {(y + z) ⟨$⟩ γ} {(y ⟨$⟩ γ) B.+ (z ⟨$⟩ γ)} (+-pt y z γ))
    (B.+-monoˡ-< (z ⟨$⟩ γ) {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (<⇔ {Γ} {x} {y}) p γ))

ℝ·-pos : ∀ {x y : Γ ⇒ ℝₛ} → 0# < x → 0# < y → 0# < x · y
ℝ·-pos {Γ} {x} {y} p q = from (<⇔ {Γ} {0#} {x · y}) λ γ →
  B.<-respʳ-≃ {B.0ℝ} {(x ⟨$⟩ γ) B.* (y ⟨$⟩ γ)} {(x · y) ⟨$⟩ γ}
    (B.≃-sym {(x · y) ⟨$⟩ γ} {(x ⟨$⟩ γ) B.* (y ⟨$⟩ γ)} (·-pt x y γ))
    (B.0<-* {x ⟨$⟩ γ} {y ⟨$⟩ γ} (to (<⇔ {Γ} {0#} {x}) p γ) (to (<⇔ {Γ} {0#} {y}) q γ))

-- Pointwise apartness from zero, and the pointwise inverse; the inverse
-- is a map out of the discrete cover, so it need not respect ≃.
#0-pt : ∀ (x : Γ ⇒ ℝₛ) → x # 0# → ∀ γ → x ⟨$⟩ γ B.# B.0ℝ
#0-pt {Γ} x p = to (#⇔ {Γ} {x} {0#}) p

invₛ : ∀ (x : Γ ⇒ ℝₛ) → (∀ γ → x ⟨$⟩ γ B.# B.0ℝ) → discrete Γ ⇒ ℝₛ
invₛ x h = record { to = λ γ → B.inv (x ⟨$⟩ γ) (h γ) ; cong = λ { {γ} ≡.refl → B.≃-refl {B.inv (x ⟨$⟩ γ) (h γ)} } }

ℝ#⇒invertible : ∀ {x : Γ ⇒ ℝₛ} → x # 0# →
                Σ[ c ∈ Cover Γ ] Σ[ y ∈ Cover.Γ′ c ⇒ ℝₛ ] (x ∘ Cover.cover c) · y ≈ 1#
ℝ#⇒invertible {Γ} {x} p = discreteCover Γ , y , λ {γ} → eq γ
  where
  x#0 : ∀ γ → x ⟨$⟩ γ B.# B.0ℝ
  x#0 = #0-pt x p
  y : discrete Γ ⇒ ℝₛ
  y = invₛ x x#0
  x′ : discrete Γ ⇒ ℝₛ
  x′ = x ∘ Cover.cover (discreteCover Γ)
  eq : ∀ γ → (x′ · y) ⟨$⟩ γ B.≃ B.1ℝ
  eq γ = B.≃-trans {(x′ · y) ⟨$⟩ γ} {(x ⟨$⟩ γ) B.* B.inv (x ⟨$⟩ γ) (x#0 γ)} {B.1ℝ}
           (·-pt x′ y γ) (B.inv-inverseʳ (x ⟨$⟩ γ) (x#0 γ))

ℝinvertible⇒# : ∀ {x y : Γ ⇒ ℝₛ} → x · y ≈ 1# → x # 0#
ℝinvertible⇒# {Γ} {x} {y} e = from (#⇔ {Γ} {x} {0#}) go
  where
  go : ∀ γ → x ⟨$⟩ γ B.# B.0ℝ
  go γ = B.invertible⇒# {a} {B.0ℝ} (b , l , r)
    where
    a b : B.ℝ
    a = x ⟨$⟩ γ
    b = y ⟨$⟩ γ
    ab : a B.* b B.≃ B.1ℝ
    ab = B.≃-trans {a B.* b} {(x · y) ⟨$⟩ γ} {B.1ℝ}
           (B.≃-sym {(x · y) ⟨$⟩ γ} {a B.* b} (·-pt x y γ)) (e {γ})
    l : b B.* (a B.- B.0ℝ) B.≃ B.1ℝ
    l = B.≃-trans {b B.* (a B.- B.0ℝ)} {b B.* a} {B.1ℝ}
          (B.*-cong {b} {b} {a B.- B.0ℝ} {a} (B.≃-refl {b}) (sub0 a))
          (B.≃-trans {b B.* a} {a B.* b} {B.1ℝ} (B.*-comm b a) ab)
    r : (a B.- B.0ℝ) B.* b B.≃ B.1ℝ
    r = B.≃-trans {(a B.- B.0ℝ) B.* b} {a B.* b} {B.1ℝ}
          (B.*-cong {a B.- B.0ℝ} {a} {b} {b} (sub0 a) (B.≃-refl {b})) ab

isOrderedField : IsOrderedField ℝᴿ
isOrderedField = record
  { <ₛ           = <ₛ
  ; <-asym       = ℝ<-asym
  ; <-cotrans    = ℝ<-cotrans
  ; ≤-antisym    = ℝ≤-antisym
  ; 0<1          = ℝ0<1
  ; +-mono-<     = ℝ+-mono-<
  ; ·-pos        = ℝ·-pos
  ; #⇒invertible = ℝ#⇒invertible
  ; invertible⇒# = λ {Γ} {x} {y} → ℝinvertible⇒# {Γ} {x} {y}
  }

orderedField : OrderedField
orderedField = record { commutativeRing = ℝᴿ ; isOrderedField = isOrderedField }
