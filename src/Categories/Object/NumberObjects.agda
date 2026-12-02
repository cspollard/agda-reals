{-# OPTIONS --without-K --safe #-}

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
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; s; rec; rec-zero; rec-suc; rec-unique; ∘-suc) renaming (zero to zeroᴺ; suc to sucᴺ)
open import Categories.Object.CommutativeRing cartesian

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian) using (_×_; ⟨_,_⟩; π₂; _⁂_; project₂; ⟨⟩∘; ⟨⟩-cong₂; ⁂∘⟨⟩)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique; !-unique₂)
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
  open CommutativeRing R using (Carrier; add; zero; one; _+_; 0#; 1#)

  private
    step : ⊤ × Carrier ⇒ Carrier
    step = add ∘ ⟨ π₂ , one ∘ ! ⟩

    at : ∀ (n : Γ ⇒ N) → fromℕᴿ R ∘ n ≈ rec zero step ∘ ⟨ ! , n ⟩
    at n = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (⟺ (!-unique _)) identityˡ)

  fromℕᴿ-zero : fromℕᴿ R ∘ zeroᴺ ≈ 0# {Γ}
  fromℕᴿ-zero = at zeroᴺ ○ rec-zero !

  fromℕᴿ-suc : ∀ (n : Γ ⇒ N) → fromℕᴿ R ∘ sucᴺ n ≈ fromℕᴿ R ∘ n + 1#
  fromℕᴿ-suc n = begin
    fromℕᴿ R ∘ sucᴺ n                         ≈⟨ at (sucᴺ n) ○ rec-suc ! n ⟩
    step ∘ ⟨ ! , rec zero step ∘ ⟨ ! , n ⟩ ⟩  ≈⟨ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ (!-unique₂))) ⟩
    rec zero step ∘ ⟨ ! , n ⟩ + 1#            ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (at n)) refl ⟩
    fromℕᴿ R ∘ n + 1#                         ∎

  -- fromℕᴿ is characterised by its recursion equations.
  fromℕᴿ-unique : ∀ (u : N ⇒ Carrier) →
                  (∀ {Γ} → u ∘ zeroᴺ ≈ 0# {Γ}) →
                  (∀ {Γ} (n : Γ ⇒ N) → u ∘ sucᴺ n ≈ u ∘ n + 1#) →
                  u ≈ fromℕᴿ R
  fromℕᴿ-unique u hz hs = begin
    u                       ≈⟨ ⟺ (pullʳ project₂ ○ identityʳ) ⟩
    (u ∘ π₂) ∘ ⟨ ! , id ⟩   ≈⟨ rec-unique z′ s′ ⟩∘⟨refl ⟩
    fromℕᴿ R                ∎
    where
    z′ : ∀ {Γ} (a : Γ ⇒ ⊤) → (u ∘ π₂) ∘ ⟨ a , zeroᴺ ⟩ ≈ zero ∘ a
    z′ a = pullʳ project₂ ○ hz ○ (refl⟩∘⟨ !-unique a)
    s′ : ∀ {Γ} (a : Γ ⇒ ⊤) (n : Γ ⇒ N) →
         (u ∘ π₂) ∘ ⟨ a , sucᴺ n ⟩ ≈ step ∘ ⟨ a , (u ∘ π₂) ∘ ⟨ a , n ⟩ ⟩
    s′ a n = begin
      (u ∘ π₂) ∘ ⟨ a , sucᴺ n ⟩                ≈⟨ pullʳ project₂ ○ hs n ⟩
      add ∘ ⟨ u ∘ n , one ∘ ! ⟩                ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (pullʳ project₂) refl ⟨
      add ∘ ⟨ (u ∘ π₂) ∘ ⟨ a , n ⟩ , one ∘ ! ⟩ ≈⟨ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (pullʳ !-unique₂)) ⟨
      step ∘ ⟨ a , (u ∘ π₂) ∘ ⟨ a , n ⟩ ⟩      ∎

-- Ring maps preserve elementwise sums, products and 1.
module _ (f : CommutativeRing⇒ R S) where
  private
    module R = CommutativeRing R
    module S = CommutativeRing S
    module f = CommutativeRing⇒ f

  arr-+ : ∀ (x y : Γ ⇒ R.Carrier) → f.arr ∘ (x R.+ y) ≈ f.arr ∘ x S.+ f.arr ∘ y
  arr-+ x y = pullˡ f.preserves-add ○ pullʳ ⁂∘⟨⟩

  arr-· : ∀ (x y : Γ ⇒ R.Carrier) → f.arr ∘ (x R.· y) ≈ f.arr ∘ x S.· f.arr ∘ y
  arr-· x y = pullˡ f.preserves-mul ○ pullʳ ⁂∘⟨⟩

  arr-1# : f.arr ∘ R.1# {Γ} ≈ S.1#
  arr-1# = pullˡ f.preserves-1

  arr-0# : f.arr ∘ R.0# {Γ} ≈ S.0#
  arr-0# = pullˡ f.preserves-0

  arr-neg : ∀ (x : Γ ⇒ R.Carrier) → f.arr ∘ (R.- x) ≈ S.- (f.arr ∘ x)
  arr-neg x = pullˡ f.preserves-neg ○ assoc

  -- Ring maps commute with n ↦ n · 1.
  fromℕᴿ-natural : f.arr ∘ fromℕᴿ R ≈ fromℕᴿ S
  fromℕᴿ-natural = fromℕᴿ-unique {S} (f.arr ∘ fromℕᴿ R)
    (pullʳ (fromℕᴿ-zero {R}) ○ arr-0#)
    (λ n → pullʳ (fromℕᴿ-suc {R} n) ○ arr-+ _ _ ○ ⟨⟩-cong₂′ (⟺ assoc) arr-1#)
    where
    ⟨⟩-cong₂′ : ∀ {Γ} {a b c d : Γ ⇒ S.Carrier} → a ≈ b → c ≈ d → a S.+ c ≈ b S.+ d
    ⟨⟩-cong₂′ p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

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
PositivesInvertible-⇒ {R} {S} f (r , r-inv) = arr f ∘ r , (begin
  (fromℕᴿ S ∘ s) S.· (arr f ∘ r)                  ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (pushˡ′ (fromℕᴿ-natural f)) refl ⟨
  (arr f ∘ fromℕᴿ R ∘ s) S.· (arr f ∘ r)          ≈⟨ arr-· f _ _ ⟨
  arr f ∘ ((fromℕᴿ R ∘ s) R.· r)                  ≈⟨ refl⟩∘⟨ r-inv ⟩
  arr f ∘ R.1#                                    ≈⟨ arr-1# f ⟩
  S.1#                                            ∎)
  where
  module R = CommutativeRing R
  module S = CommutativeRing S
  pushˡ′ : ∀ {A B C D} {h : C ⇒ D} {g : B ⇒ C} {k : B ⇒ D} {x : A ⇒ B} → h ∘ g ≈ k → h ∘ g ∘ x ≈ k ∘ x
  pushˡ′ e = pullˡ e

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
