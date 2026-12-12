{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Every rationals object is an ordered field.
--
-- A rationals object (NumberObjects.IsRationals) is defined by a
-- universal property among commutative ring objects, so it carries no
-- order. The concrete reduced-fraction Q (Categories.Object.Rationals) is
-- an ordered field, and any rationals object is isomorphic to it by a
-- unique ring isomorphism (rationals-unique). The order is pulled back
-- along that isomorphism: x < y iff φ x < φ y in the concrete Q.
--
-- The transport is general: an ordered field structure pulls back along
-- any ring isomorphism.
--
-- Ring maps out of ℚ into an ordered field preserve and reflect the
-- order (hom-<, hom-reflect, hom-≤), so are ordered-field maps
-- (hom-OrderedField⇒).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Rationals.Ordered
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ; cancelˡ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N)
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.OrderedField.Naturals regular extensive pnno using (fromℕ-suc-pos)
import Categories.Object.Rationals as Concrete

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; _⁂_; swap; ⁂∘⟨⟩; ⟨⟩∘; swap∘⟨⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open CommutativeRing⇒ using (arr)
open BinaryCover using (e₁; e₂)
open Cover using (cover)

private
  variable
    Γ : Obj
  module C = Concrete regular extensive pnno
  module CQ = OrderedField C.ℚ

  -- The forward map of a ring isomorphism is monic.
  ≅ᴿ-cancel : ∀ {R S : CommutativeRing} (φ : R ≅ᴿ S) {x y : Γ ⇒ CommutativeRing.Carrier R} →
              arr (_≅ᴿ_.from φ) ∘ x ≈ arr (_≅ᴿ_.from φ) ∘ y → x ≈ y
  ≅ᴿ-cancel φ e = ⟺ (cancelˡ (_≅ᴿ_.isoˡ φ)) ○ (refl⟩∘⟨ e) ○ cancelˡ (_≅ᴿ_.isoˡ φ)


------------------------------------------------------------------------
-- Pulling an order back along a ring isomorphism

module _ {R S : CommutativeRing} (φ : R ≅ᴿ S) (S-ordered : IsOrderedField S) where
  private
    module R = CommutativeRing R
    module S = IsOrderedField S-ordered
    module Sr = CommutativeRing S
    module F = CommutativeRing⇒ (_≅ᴿ_.from φ)
    module G = CommutativeRing⇒ (_≅ᴿ_.to φ)
    f = F.arr
    g = G.arr

    <ₛᴿ : Sub (R.Carrier ×ᶜ R.Carrier)
    <ₛᴿ = (f ⁂ f) ^* S.<ₛ

    module Rel = Relations R <ₛᴿ

    <⇔ : ∀ {x y : Γ ⇒ R.Carrier} → x Rel.< y ⇔ f ∘ x S.< f ∘ y
    <⇔ = mk⇔ (λ p → ⊩-resp-≈ ⁂∘⟨⟩ (to (⊩-^* (f ⁂ f) {S.<ₛ}) p))
             (λ q → from (⊩-^* (f ⁂ f) {S.<ₛ}) (⊩-resp-≈ (⟺ ⁂∘⟨⟩) q))

    up : ∀ {x y : Γ ⇒ R.Carrier} → x Rel.< y → f ∘ x S.< f ∘ y
    up = to <⇔

    down : ∀ {x y : Γ ⇒ R.Carrier} → f ∘ x S.< f ∘ y → x Rel.< y
    down = from <⇔

    -- Restricting along a map commutes with f.
    downₐ : ∀ {Δ} {x y : Γ ⇒ R.Carrier} {h : Δ ⇒ Γ} → (f ∘ x) ∘ h S.< (f ∘ y) ∘ h → x ∘ h Rel.< y ∘ h
    downₐ p = down (S.<-resp-≈ assoc assoc p)

    upₐ : ∀ {Δ} {x y : Γ ⇒ R.Carrier} {h : Δ ⇒ Γ} → x ∘ h Rel.< y ∘ h → (f ∘ x) ∘ h S.< (f ∘ y) ∘ h
    upₐ p = S.<-resp-≈ sym-assoc sym-assoc (up p)

    f-+ : ∀ (x y : Γ ⇒ R.Carrier) → f ∘ (x R.+ y) ≈ f ∘ x Sr.+ f ∘ y
    f-+ x y = pullˡ F.preserves-add ○ pullʳ ⁂∘⟨⟩

    f-· : ∀ (x y : Γ ⇒ R.Carrier) → f ∘ (x R.· y) ≈ f ∘ x Sr.· f ∘ y
    f-· x y = pullˡ F.preserves-mul ○ pullʳ ⁂∘⟨⟩

    f-0 : f ∘ R.0# {Γ} ≈ Sr.0#
    f-0 = pullˡ F.preserves-0

    f-1 : f ∘ R.1# {Γ} ≈ Sr.1#
    f-1 = pullˡ F.preserves-1

    fg : ∀ {y : Γ ⇒ Sr.Carrier} → f ∘ g ∘ y ≈ y
    fg = cancelˡ (_≅ᴿ_.isoʳ φ)

    -- f reflects equality.
    cancel : ∀ {x y : Γ ⇒ R.Carrier} → f ∘ x ≈ f ∘ y → x ≈ y
    cancel = ≅ᴿ-cancel φ

    #-up : ∀ {x y : Γ ⇒ R.Carrier} → x Rel.# y → f ∘ x S.# f ∘ y
    #-up {x = x} {y} p =
      let (c , l , r) = to (⊩-∨ {a = ⟨ x , y ⟩} {<ₛᴿ} {swap ^* <ₛᴿ}) p
      in from S.#⇔ (c , upₐ (⊩-resp-≈ ⟨⟩∘ l)
                       , upₐ (⊩-resp-≈ ((refl⟩∘⟨ ⟨⟩∘) ○ swap∘⟨⟩) (to (⊩-^* swap {<ₛᴿ}) r)))

    #-down : ∀ {x y : Γ ⇒ R.Carrier} → f ∘ x S.# f ∘ y → x Rel.# y
    #-down p =
      let (c , l , r) = to S.#⇔ p
      in glue⟨⟩ {φ = Rel.#ₛ} c (Rel.#-inl (downₐ l)) (Rel.#-inr (downₐ r))

    ≤-up : ∀ {x y : Γ ⇒ R.Carrier} → x Rel.≤ y → f ∘ x S.≤ f ∘ y
    ≤-up (Rel.mk≤ a) = S.mk≤ λ h q → a h (downₐ q)

  transport : IsOrderedField R
  transport = record
    { isPseudoOrder = record
      { <ₛ           = <ₛᴿ
      ; <-asym       = λ p q → S.<-asym (up p) (up q)
      ; <-cotrans    = λ {_} {x} {y} p z →
          let (c , l , r) = S.<-cotrans (up p) (f ∘ z) in c , downₐ l , downₐ r
      ; ≤-antisym    = λ p q → cancel (S.≤-antisym (≤-up p) (≤-up q))
      }
    ; 0<1          = down (S.<-resp-≈ (⟺ f-0) (⟺ f-1) S.0<1)
    ; +-mono-<     = λ z p → down (S.<-resp-≈ (⟺ (f-+ _ z)) (⟺ (f-+ _ z)) (S.+-mono-< (f ∘ z) (up p)))
    ; ·-pos        = λ p q → down (S.<-resp-≈ (⟺ f-0) (⟺ (f-· _ _))
                       (S.·-pos (S.<-resp-≈ f-0 refl (up p)) (S.<-resp-≈ f-0 refl (up q))))
    ; #⇒invertible = λ {_} {x} p →
        let (c ▸ (y , eq)) = S.#⇒invertible (⊩-resp-≈ (⟨⟩-cong₂ refl f-0) (#-up p))
        in c ▸ (g ∘ y , cancel (begin
             f ∘ ((x ∘ cover c) R.· (g ∘ y))     ≈⟨ f-· (x ∘ cover c) (g ∘ y) ⟩
             f ∘ (x ∘ cover c) Sr.· f ∘ (g ∘ y)  ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc fg ⟩
             (f ∘ x) ∘ cover c Sr.· y            ≈⟨ eq ⟩
             Sr.1#                               ≈⟨ f-1 ⟨
             f ∘ R.1#                            ∎))
    ; invertible⇒# = λ {_} {x} {y} eq →
        #-down (⊩-resp-≈ (⟨⟩-cong₂ refl (⟺ f-0))
          (S.invertible⇒# {y = f ∘ y} (⟺ (f-· x y) ○ (refl⟩∘⟨ eq) ○ f-1)))
    }

  transport-<⇔ : ∀ {x y : Γ ⇒ R.Carrier} → IsOrderedField._<_ transport x y ⇔ f ∘ x S.< f ∘ y
  transport-<⇔ = <⇔

------------------------------------------------------------------------
-- Any rationals object is an ordered field

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  -- Opaque: unfolding these drags in the whole concrete construction of Q
  -- (Specification.agda ran out of heap). Use transport-<⇔ to compute.
  opaque
    -- The unique ring isomorphism with the concrete Q.
    toConcrete : ℚ ≅ᴿ C.ℚ-ring
    toConcrete = rationals-unique isRationals C.isRationals

    isOrderedField : IsOrderedField ℚ
    isOrderedField = transport toConcrete C.isOrderedField

    -- The order, computed in the concrete Q.
    <⇔ᶜ : ∀ {x y : Γ ⇒ CommutativeRing.Carrier ℚ} →
          IsOrderedField._<_ isOrderedField x y ⇔
          arr (_≅ᴿ_.from toConcrete) ∘ x C.< arr (_≅ᴿ_.from toConcrete) ∘ y
    <⇔ᶜ = transport-<⇔ toConcrete C.isOrderedField

  orderedField : OrderedField
  orderedField = record { commutativeRing = ℚ ; isOrderedField = isOrderedField }

  private
    module Q = OrderedField orderedField
    module QH (Γ : Obj) = CommutativeRingᴬ (Q.homRing Γ)
    f = arr (_≅ᴿ_.from toConcrete)
    g = arr (_≅ᴿ_.to toConcrete)

  -- Archimedean: every rational is below some n · 1.
  archimedean : ∀ (x : Γ ⇒ Q.Carrier) → Σ[ n ∈ Γ ⇒ N ] x Q.< fromℕᴿ ℚ ∘ n
  archimedean x =
    let (n , p) = C.archimedean (f ∘ x)
    in n , from <⇔ᶜ (CQ.<-resp-≈ refl (⟺ (C.fromℕᴿ-Q n) ○ ⟺ (pullˡ (fromℕᴿ-natural (_≅ᴿ_.from toConcrete))))
                     p)

  -- The order as a boolean test, for definitions by cases.
  lt? : Q.Carrier ×ᶜ Q.Carrier ⇒ C.ℕ.𝟚
  lt? = C.lt? ∘ (f ⁂ f)

  <?-correct : ∀ {x y : Γ ⇒ Q.Carrier} → x Q.< y ⇔ lt? ∘ ⟨ x , y ⟩ ≈ C.ℕ.true
  <?-correct = mk⇔
    (λ p → pullʳ ⁂∘⟨⟩ ○ to C.<?-correct (to <⇔ᶜ p))
    (λ t → from <⇔ᶜ (from C.<?-correct (⟺ (pullʳ ⁂∘⟨⟩) ○ t)))

  ----------------------------------------------------------------------
  -- Ring maps out of ℚ preserve the order

  module _ (F : OrderedField) where
    private
      module F = OrderedField F
      module FH (Γ : Obj) = CommutativeRingᴬ (F.homRing Γ)

    -- In the concrete Q: y · (b+1) = a+1 is carried to F.
    hom-posᶜ : ∀ (k : CommutativeRing⇒ C.ℚ-ring F.commutativeRing) {y : Γ ⇒ C.Q} →
               CQ.0# C.< y → F.0# F.< arr k ∘ y
    hom-posᶜ {Γ} k {y} p =
      let (a , b , eq) = C.pos-fraction p
          nat = λ (n : Γ ⇒ N) → pullˡ (fromℕᴿ-natural k) {f = n}
          e : (arr k ∘ y) F.· (fromℕᴿ F.commutativeRing ∘ C.ℕ.suc b) ≈ fromℕᴿ F.commutativeRing ∘ C.ℕ.suc a
          e = FH.*-cong Γ refl (⟺ (nat (C.ℕ.suc b))) ○ ⟺ (arr-· k _ _) ○ (refl⟩∘⟨ eq) ○ nat (C.ℕ.suc a)
      in OFP.pos-cancel F (fromℕ-suc-pos F b) (F.<-resp-≈ refl (⟺ e) (fromℕ-suc-pos F a))

    hom-pos : ∀ (h : CommutativeRing⇒ ℚ F.commutativeRing) {x : Γ ⇒ Q.Carrier} →
              Q.0# Q.< x → F.0# F.< arr h ∘ x
    hom-pos h {x} p =
      F.<-resp-≈ refl (pullʳ (cancelˡ (_≅ᴿ_.isoˡ toConcrete)))
        (hom-posᶜ (h ∘⇒ _≅ᴿ_.to toConcrete)
          (CQ.<-resp-≈ (arr-0# (_≅ᴿ_.from toConcrete)) refl (to <⇔ᶜ p)))

    hom-< : ∀ (h : CommutativeRing⇒ ℚ F.commutativeRing) {q r : Γ ⇒ Q.Carrier} →
            q Q.< r → arr h ∘ q F.< arr h ∘ r
    hom-< {Γ} h {q} {r} p =
      F.<-resp-≈ (FH.+-identityˡ Γ _) (⟺ (arr-+ h _ _) ○ (refl⟩∘⟨ r-q+q))
        (F.+-mono-< (arr h ∘ q) (hom-pos h (OFP.<⇒0<- orderedField p)))
      where
      r-q+q : (r Q.- q) Q.+ q ≈ r
      r-q+q = QH.+-assoc Γ r (Q.- q) q ○ QH.+-congˡ Γ (QH.-‿inverseˡ Γ q) ○ QH.+-identityʳ Γ r

    -- Ring maps out of ℚ reflect the order: equality in ℚ is decidable,
    -- and on the equal and reversed parts the hypothesis is absurd.
    hom-reflect : ∀ (h : CommutativeRing⇒ ℚ F.commutativeRing) {q r : Γ ⇒ Q.Carrier} →
                  arr h ∘ q F.< arr h ∘ r → q Q.< r
    hom-reflect {Γ} h {q} {r} p = go (C.≟-split (f ∘ q) (f ∘ r))
      where
      pe : ∀ {Δ} (e : Δ ⇒ Γ) → arr h ∘ (q ∘ e) F.< arr h ∘ (r ∘ e)
      pe e = F.<-resp-≈ assoc assoc (F.<-stable e p)

      cancel : ∀ {Δ} {a b : Δ ⇒ Q.Carrier} → f ∘ a ≈ f ∘ b → a ≈ b
      cancel = ≅ᴿ-cancel toConcrete

      equal : ∀ {Δ} (e : Δ ⇒ Γ) → q ∘ e ≈ r ∘ e → IsInitial Δ
      equal e qr = F.<-asym (pe e) (F.<-resp-≈ (refl⟩∘⟨ qr) (refl⟩∘⟨ ⟺ qr) (pe e))

      apart : ∀ {Δ} (e : Δ ⇒ Γ) →
              Σ[ b ∈ BinaryCover Δ ] (((f ∘ q) ∘ e) ∘ e₁ b CQ.< ((f ∘ r) ∘ e) ∘ e₁ b
                                     × ((f ∘ r) ∘ e) ∘ e₂ b CQ.< ((f ∘ q) ∘ e) ∘ e₂ b) →
              (q ∘ e) Q.< (r ∘ e)
      apart e (b , l , u) = glue⟨⟩ {φ = Q.<ₛ} b
        (Q.<-resp-≈ sym-assoc sym-assoc (from <⇔ᶜ (CQ.<-resp-≈ (assoc ○ assoc) (assoc ○ assoc) l)))
        (⊩-initial (F.<-asym (pe (e ∘ e₂ b))
          (hom-< h (from <⇔ᶜ (CQ.<-resp-≈ (assoc ○ assoc) (assoc ○ assoc) u)))))

      go : Σ[ c ∈ BinaryCover Γ ] ((f ∘ q) ∘ e₁ c ≈ (f ∘ r) ∘ e₁ c × (f ∘ q) ∘ e₂ c CQ.# (f ∘ r) ∘ e₂ c) →
           q Q.< r
      go (c , eq , ap) = glue⟨⟩ {φ = Q.<ₛ} c
        (⊩-initial (equal (e₁ c) (cancel (sym-assoc ○ eq ○ assoc))))
        (apart (e₂ c) (to CQ.#⇔ ap))

    -- Hence they preserve ≤, and are ordered-field maps.
    hom-≤ : ∀ (h : CommutativeRing⇒ ℚ F.commutativeRing) {q r : Γ ⇒ Q.Carrier} →
            q Q.≤ r → arr h ∘ q F.≤ arr h ∘ r
    hom-≤ h p = F.mk≤ λ k l → Q._≤_.refute p k (hom-reflect h (F.<-resp-≈ assoc assoc l))

    hom-OrderedField⇒ : CommutativeRing⇒ ℚ F.commutativeRing → OrderedField⇒ orderedField F
    hom-OrderedField⇒ h = record { ring⇒ = h ; preserves-< = hom-< h }
