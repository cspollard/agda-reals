{-# OPTIONS --without-K --allow-unsolved-metas #-}  -- WIP: has open holes

------------------------------------------------------------------------
-- The integers and the rationals, defined extrinsically by universal
-- properties among commutative ring objects, in a cartesian category
-- with a PNNO.
--
-- * An integers object is an initial commutative ring object.
-- * A rationals object is an initial commutative ring object in which
--   the positive naturals are invertible: the localisation of the
--   integers at the positive naturals. Since a ring map preserves
--   inverses, maps out of it are unique into any ring object.
--
-- Such objects are unique up to a unique ring isomorphism. The concrete
-- constructions (Categories.Object.Integers, Categories.Object.Rationals)
-- are instances: they show the objects exist in a regular extensive
-- category with a PNNO, without quotients.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.NumberObjects
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞)
  (pnno : ParametrizedNNO 𝒞 cartesian) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _,_)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; s; rec) renaming (zero to zeroᴺ; suc to sucᴺ)
open import Categories.Object.CommutativeRing cartesian

open Category 𝒞
open HomReasoning
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; π₂)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open CommutativeRing⇒ using (arr)

private
  variable
    Γ : Obj
    R S : CommutativeRing

------------------------------------------------------------------------
-- The naturals in a ring object: n ↦ n · 1

fromℕᴿ : (R : CommutativeRing) → N ⇒ CommutativeRing.Carrier R
fromℕᴿ R = rec {A = ⊤} zero (add ∘ ⟨ π₂ , one ∘ ! ⟩) ∘ ⟨ ! , id ⟩
  where open CommutativeRing R using (add; zero; one)

module _ {R : CommutativeRing} where
  open CommutativeRing R using (Carrier; _+_; 0#; 1#)

  fromℕᴿ-zero : fromℕᴿ R ∘ zeroᴺ ≈ 0# {Γ}
  fromℕᴿ-zero = {!!}

  fromℕᴿ-suc : ∀ (n : Γ ⇒ N) → fromℕᴿ R ∘ sucᴺ n ≈ fromℕᴿ R ∘ n + 1#
  fromℕᴿ-suc = {!!}

-- Ring maps commute with n ↦ n · 1.
fromℕᴿ-natural : ∀ (f : CommutativeRing⇒ R S) → arr f ∘ fromℕᴿ R ≈ fromℕᴿ S
fromℕᴿ-natural = {!!}

------------------------------------------------------------------------
-- Integers objects

record IsIntegers (ℤ : CommutativeRing) : Set (o ⊔ ℓ ⊔ e) where
  field
    hom    : ∀ (R : CommutativeRing) → CommutativeRing⇒ ℤ R
    unique : ∀ {R} (f g : CommutativeRing⇒ ℤ R) → arr f ≈ arr g

------------------------------------------------------------------------
-- Rationals objects

-- Every n + 1 has an inverse (necessarily unique).
PositivesInvertible : CommutativeRing → Set (ℓ ⊔ e)
PositivesInvertible R = Σ[ r ∈ N ⇒ Carrier ] ((fromℕᴿ R ∘ s) · r ≈ 1#)
  where open CommutativeRing R using (Carrier; _·_; 1#)

record IsRationals (ℚ : CommutativeRing) : Set (o ⊔ ℓ ⊔ e) where
  field
    invertible : PositivesInvertible ℚ
    hom        : ∀ (R : CommutativeRing) → PositivesInvertible R → CommutativeRing⇒ ℚ R
    unique     : ∀ {R} (f g : CommutativeRing⇒ ℚ R) → arr f ≈ arr g

-- Invertibility of the positive naturals is carried along ring maps.
PositivesInvertible-⇒ : CommutativeRing⇒ R S → PositivesInvertible R → PositivesInvertible S
PositivesInvertible-⇒ = {!!}

------------------------------------------------------------------------
-- Uniqueness up to unique isomorphism

infix 4 _≅ᴿ_

record _≅ᴿ_ (R S : CommutativeRing) : Set (ℓ ⊔ e) where
  field
    from : CommutativeRing⇒ R S
    to   : CommutativeRing⇒ S R
    isoˡ : arr to ∘ arr from ≈ id
    isoʳ : arr from ∘ arr to ≈ id

integers-unique : ∀ {A B} → IsIntegers A → IsIntegers B → A ≅ᴿ B
integers-unique {A} {B} a b = record
  { from = a.hom B
  ; to   = b.hom A
  ; isoˡ = a.unique (b.hom A ∘⇒ a.hom B) id⇒
  ; isoʳ = b.unique (a.hom B ∘⇒ b.hom A) id⇒
  }
  where
  module a = IsIntegers a
  module b = IsIntegers b

rationals-unique : ∀ {A B} → IsRationals A → IsRationals B → A ≅ᴿ B
rationals-unique {A} {B} a b = record
  { from = a.hom B b.invertible
  ; to   = b.hom A a.invertible
  ; isoˡ = a.unique (b.hom A a.invertible ∘⇒ a.hom B b.invertible) id⇒
  ; isoʳ = b.unique (a.hom B b.invertible ∘⇒ b.hom A a.invertible) id⇒
  }
  where
  module a = IsRationals a
  module b = IsRationals b

-- A rationals object receives the integers.
integers⇒rationals : ∀ {Z Q} → IsIntegers Z → IsRationals Q → CommutativeRing⇒ Z Q
integers⇒rationals {Q = Q} z _ = IsIntegers.hom z Q
