{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Ordered (Heyting) field objects in a coherent category: a commutative
-- ring object with a strict pseudo-order, in the sense of Troelstra–van
-- Dalen (Constructivism in Mathematics, ch. 5) and the HoTT book
-- (Def. 11.2.7), cf. Bridges, TCS 219 (1999) and Bridges–Vîță,
-- Techniques of Constructive Analysis (2006); externally this is
-- stdlib's HeytingField.
--
-- The order is a subobject <ₛ ↣ R × R. Its axioms are the Kripke–Joyal
-- readings, over generalised elements x y : Γ ⇒ R, of
--
--   x < y → y < x → ⊥                        (asymmetry)
--   x < y → x < z ∨ z < y                    (cotransitivity)
--   ¬ (x < y) → ¬ (y < x) → x = y            (tightness)
--   0 < 1,  x < y → x + z < y + z,  0 < x → 0 < y → 0 < x · y
--   x # 0 ↔ ∃ y. x · y = 1                   (field)
--
-- where ⊥ at stage Γ means Γ is initial, ∨ and ∃ are read with covers of
-- Γ (Logic), and ¬ φ at Γ means φ holds only at initial stages over Γ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.OrderedField
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 hiding (glue)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi; RegularEpi⇒Epi)
open import Categories.Diagram.Coequalizer 𝒞 using (module IsCoequalizer)

open import Categories.Internal.Logic regular extensive

cartesian : Cartesian
cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open import Categories.Object.CommutativeRing cartesian public
open import Categories.Internal.Term cartesian public
open import Categories.Internal.Formula regular extensive using (Formula; Tmᶠ; _∈ᶠ_)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; swap; _⁂_; ⟨⟩∘; ⟨⟩-cong₂; swap∘⟨⟩; ⁂∘⟨⟩; g-η)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open BinaryCover using (e₁; e₂)
open Cover using (Γ′; cover)

private
  variable
    Γ Δ : Obj


------------------------------------------------------------------------
-- The structure

module _ (R : CommutativeRing) where
  open CommutativeRing R

  -- The relations induced by a candidate order <ₛ.
  module Relations (<ₛ : Sub (Carrier ×ᶜ Carrier)) where
    infix 4 _<_ _#_ _≤_

    -- x < y at stage Γ
    _<_ : (x y : Γ ⇒ Carrier) → Set (ℓ ⊔ e)
    x < y = ⟨ x , y ⟩ ⊩ <ₛ

    -- Apartness, x < y ∨ y < x, as a subobject.
    #ₛ : Sub (Carrier ×ᶜ Carrier)
    #ₛ = <ₛ ∨ₛ (swap ^* <ₛ)

    _#_ : (x y : Γ ⇒ Carrier) → Set (ℓ ⊔ e)
    x # y = ⟨ x , y ⟩ ⊩ #ₛ

    -- x ≤ y is ¬ (y < x): y < x holds only at initial stages over Γ.
    -- A record, so that it unifies by its indices.
    record _≤_ (x y : Γ ⇒ Carrier) : Set (o ⊔ ℓ ⊔ e) where
      constructor mk≤
      field
        refute : ∀ {Δ} (g : Δ ⇒ Γ) → y ∘ g < x ∘ g → IsInitial Δ

    -- ≤ is the refutation of the reversed strict order.
    ≤⇔Refute : ∀ {x y : Γ ⇒ Carrier} → x ≤ y ⇔ Refute (λ k → y ∘ k < x ∘ k)
    ≤⇔Refute = mk⇔ (λ (mk≤ r) → refuted r) (λ (refuted r) → mk≤ r)
      where open import Function.Bundles using (mk⇔)

    #-inl : ∀ {x y : Γ ⇒ Carrier} → x < y → x # y
    #-inl = ⊩-∨₁ {φ = <ₛ} {swap ^* <ₛ}

    #-inr : ∀ {x y : Γ ⇒ Carrier} → y < x → x # y
    #-inr {x = x} {y} p = ⊩-∨₂ {φ = <ₛ} {swap ^* <ₛ}
      (from (⊩-^* {a = ⟨ x , y ⟩} swap {<ₛ}) (⊩-resp-≈ (⟺ swap∘⟨⟩) p))

    #-stable : ∀ {x y : Γ ⇒ Carrier} (g : Δ ⇒ Γ) → x # y → x ∘ g # y ∘ g
    #-stable g p = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = #ₛ} g p)

  -- The pseudo-order alone (Troelstra–van Dalen 5.2.1), field for field as in
  -- Data.Real.Abstract.Order.Structures.IsPseudoOrder. The equivalence and
  -- <-resp-≈ of the external record are automatic here: ≈ is the equality of
  -- morphisms and < is a forcing relation.
  record IsPseudoOrder : Set (o ⊔ ℓ ⊔ e) where
    field
      <ₛ : Sub (Carrier ×ᶜ Carrier)

    open Relations <ₛ public

    field
      <-asym     : ∀ {x y : Γ ⇒ Carrier} → x < y → y < x → IsInitial Γ
      <-cotrans  : ∀ {x y : Γ ⇒ Carrier} → x < y → ∀ z →
                   Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < z ∘ e₁ c × z ∘ e₂ c < y ∘ e₂ c)
      ≤-antisym  : ∀ {x y : Γ ⇒ Carrier} → x ≤ y → y ≤ x → x ≈ y

    --------------------------------------------------------------------
    -- Derived: the order

    <-stable : ∀ {x y : Γ ⇒ Carrier} (g : Δ ⇒ Γ) → x < y → x ∘ g < y ∘ g
    <-stable g p = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = <ₛ} g p)

    <-resp-≈ : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
    <-resp-≈ p q = ⊩-resp-≈ (⟨⟩-cong₂ p q)

    -- The order as an atomic formula (Categories.Internal.Formula).
    infix 5 _‵<_
    _‵<_ : ∀ {fr Ξ} → Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Formula fr Ξ
    s ‵< t = ‵⟨ s , t ⟩ ∈ᶠ <ₛ

    -- Restriction of an inequation between terms (Categories.Internal.Term).
    <-restrict : ∀ (s t : Tm Γ Carrier) (k : Δ ⇒ Γ) → ⟦ s ⟧ < ⟦ t ⟧ → ⟦ s [ k ] ⟧ < ⟦ t [ k ] ⟧
    <-restrict s t k p = <-resp-≈ (⟦⟧-∘ s k) (⟦⟧-∘ t k) (<-stable k p)

    <-irrefl : ∀ {x : Γ ⇒ Carrier} → x < x → IsInitial Γ
    <-irrefl p = <-asym p p

    <-trans : ∀ {x y z : Γ ⇒ Carrier} → x < y → y < z → x < z
    <-trans {x = x} {y} {z} p q =
      let (c , l , r) = <-cotrans p z
      in glue⟨⟩ {φ = <ₛ} c l (⊩-initial (<-asym (<-stable (e₂ c) q) r))

    ≤-refl : ∀ {x : Γ ⇒ Carrier} → x ≤ x
    ≤-refl = mk≤ λ _ p → <-irrefl p

    ≤-trans : ∀ {x y z : Γ ⇒ Carrier} → x ≤ y → y ≤ z → x ≤ z
    ≤-trans {x = x} {y} {z} (mk≤ f) (mk≤ h) = mk≤ λ g r →
      let (c , l , r′) = <-cotrans r (y ∘ g)
      in initial-glue c (h (g ∘ e₁ c) (<-resp-≈ assoc assoc l))
                        (f (g ∘ e₂ c) (<-resp-≈ assoc assoc r′))

    <⇒≤ : ∀ {x y : Γ ⇒ Carrier} → x < y → x ≤ y
    <⇒≤ p = mk≤ λ g q → <-asym (<-stable g p) q

    <-≤-trans : ∀ {x y z : Γ ⇒ Carrier} → x < y → y ≤ z → x < z
    <-≤-trans {x = x} {y} {z} p (mk≤ f) =
      let (c , l , r) = <-cotrans p z
      in glue⟨⟩ {φ = <ₛ} c l (⊩-initial (f (e₂ c) r))

    ≤-<-trans : ∀ {x y z : Γ ⇒ Carrier} → x ≤ y → y < z → x < z
    ≤-<-trans {x = x} {y} {z} (mk≤ f) q =
      let (c , l , r) = <-cotrans q x
      in glue⟨⟩ {φ = <ₛ} c (⊩-initial (f (e₁ c) l)) r

  record IsOrderedField : Set (o ⊔ ℓ ⊔ e) where
    field
      isPseudoOrder : IsPseudoOrder

    open IsPseudoOrder isPseudoOrder public

    field
      0<1        : 0# {⊤} < 1#
      +-mono-<   : ∀ {x y : Γ ⇒ Carrier} (z : Γ ⇒ Carrier) → x < y → x + z < y + z
      ·-pos      : ∀ {x y : Γ ⇒ Carrier} → 0# < x → 0# < y → 0# < x · y
      #⇒invertible : ∀ {x : Γ ⇒ Carrier} → x # 0# →
                     Locally (λ k → Σ[ y ∈ _ ⇒ Carrier ] (x ∘ k) · y ≈ 1#)
      invertible⇒# : ∀ {x y : Γ ⇒ Carrier} → x · y ≈ 1# → x # 0#

    --------------------------------------------------------------------
    -- Derived: apartness

    #⇔ : ∀ {x y : Γ ⇒ Carrier} →
         x # y ⇔ (Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c < x ∘ e₂ c))
    #⇔ {x = x} {y} = mk⇔′
      (λ p → let (c , l , r) = to (⊩-∨ {a = ⟨ x , y ⟩} {<ₛ} {swap ^* <ₛ}) p
             in c , ⊩-resp-≈ ⟨⟩∘ l
                  , ⊩-resp-≈ (swap∘⟨⟩ ○ ⟨⟩-cong₂ refl refl)
                      (⊩-resp-≈ (refl⟩∘⟨ ⟨⟩∘)
                        (to (⊩-^* {a = ⟨ x , y ⟩ ∘ e₂ c} swap {<ₛ}) r)))
      (λ (c , l , r) → glue⟨⟩ {φ = #ₛ} c (#-inl l) (#-inr r))
      where open import Function.Bundles using () renaming (mk⇔ to mk⇔′)

    #-irrefl : ∀ {x : Γ ⇒ Carrier} → x # x → IsInitial Γ
    #-irrefl p = let (c , l , r) = to #⇔ p in initial-glue c (<-irrefl l) (<-irrefl r)

    #-sym : ∀ {x y : Γ ⇒ Carrier} → x # y → y # x
    #-sym p = let (c , l , r) = to #⇔ p in glue⟨⟩ {φ = #ₛ} c (#-inr l) (#-inl r)

    #-cotrans : ∀ {x y : Γ ⇒ Carrier} → x # y → ∀ z →
                Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c # z ∘ e₁ c × z ∘ e₂ c # y ∘ e₂ c)
    #-cotrans {Γ = Γ} {x = x} {y} p z =
      let (c , l , r) = to (⊩-∨ {a = id} {φ = φ₁} {φ₂}) Φ-holds
      in c , out x z l , out z y r
      where
      -- The two disjuncts, as subobjects of the stage.
      φ₁ φ₂ : Sub Γ
      φ₁ = ⟨ x , z ⟩ ^* #ₛ
      φ₂ = ⟨ z , y ⟩ ^* #ₛ

      into : ∀ {Δ} (u v : Γ ⇒ Carrier) {h : Δ ⇒ Γ} → u ∘ h # v ∘ h → h ⊩ ⟨ u , v ⟩ ^* #ₛ
      into u v {h} q = from (⊩-^* {a = h} ⟨ u , v ⟩ {#ₛ}) (⊩-resp-≈ (⟺ ⟨⟩∘) q)

      out : ∀ {Δ} (u v : Γ ⇒ Carrier) {h : Δ ⇒ Γ} → id ∘ h ⊩ ⟨ u , v ⟩ ^* #ₛ → u ∘ h # v ∘ h
      out u v {h} q =
        ⊩-resp-≈ ⟨⟩∘ (to (⊩-^* {a = h} ⟨ u , v ⟩ {#ₛ}) (⊩-resp-≈ identityˡ q))

      inl : ∀ {Δ} {h : Δ ⇒ Γ} → x ∘ h # z ∘ h → h ⊩ φ₁ ∨ₛ φ₂
      inl q = ⊩-∨₁ {φ = φ₁} {φ₂} (into x z q)

      inr : ∀ {Δ} {h : Δ ⇒ Γ} → z ∘ h # y ∘ h → h ⊩ φ₁ ∨ₛ φ₂
      inr q = ⊩-∨₂ {φ = φ₁} {φ₂} (into z y q)

      -- Reassociate a < between iterated restrictions.
      re : ∀ {Δ Δ′} {u v : Γ ⇒ Carrier} {h : Δ ⇒ Γ} {k : Δ′ ⇒ Δ} →
           (u ∘ h) ∘ k < (v ∘ h) ∘ k → u ∘ h ∘ k < v ∘ h ∘ k
      re = <-resp-≈ assoc assoc

      Φ-holds : id ⊩ φ₁ ∨ₛ φ₂
      Φ-holds =
        let (c , l , r) = to #⇔ p
            (c₁ , l₁ , r₁) = <-cotrans l (z ∘ e₁ c)
            (c₂ , l₂ , r₂) = <-cotrans r (z ∘ e₂ c)
        in ⊩-glue {φ = φ₁ ∨ₛ φ₂} c
             (⊩-resp-≈ (⟺ identityˡ)
               (⊩-glue {φ = φ₁ ∨ₛ φ₂} c₁ (inl (#-inl (re l₁))) (inr (#-inl (re r₁)))))
             (⊩-resp-≈ (⟺ identityˡ)
               (⊩-glue {φ = φ₁ ∨ₛ φ₂} c₂ (inr (#-inr (re l₂))) (inl (#-inr (re r₂)))))

    -- Tightness: x = y as soon as x # y holds only at initial stages.
    #-tight : ∀ {x y : Γ ⇒ Carrier} →
              (∀ {Δ} (g : Δ ⇒ Γ) → x ∘ g # y ∘ g → IsInitial Δ) → x ≈ y
    #-tight h = ≤-antisym (mk≤ λ g q → h g (#-inr q)) (mk≤ λ g q → h g (#-inl q))

    1#0 : 1# {Γ} # 0#
    1#0 = #-inr (<-resp-≈ (∘-0 !) (∘-1 !) (<-stable ! 0<1))

    --------------------------------------------------------------------
    -- Derived: inverses. Local inverses are unique, so they descend
    -- along the cover (a regular epi is the coequaliser of its kernel
    -- pair): an element apart from 0 has a global inverse.

    inverse-unique : ∀ {x y y′ : Γ ⇒ Carrier} → x · y ≈ 1# → x · y′ ≈ 1# → y ≈ y′
    inverse-unique {Γ = Γ} {x} {y} {y′} p q = begin
      y               ≈⟨ H.*-identityʳ y ⟨
      y · 1#          ≈⟨ H.*-congˡ q ⟨
      y · (x · y′)    ≈⟨ H.*-assoc y x y′ ⟨
      (y · x) · y′    ≈⟨ H.*-congʳ (H.*-comm y x) ⟩
      (x · y) · y′    ≈⟨ H.*-congʳ p ⟩
      1# · y′         ≈⟨ H.*-identityˡ y′ ⟩
      y′              ∎
      where module H = CommutativeRingᴬ (homRing Γ)

    inverse : ∀ {x : Γ ⇒ Carrier} → x # 0# → Σ[ y ∈ Γ ⇒ Carrier ] x · y ≈ 1#
    inverse {Γ = Γ} {x} p =
      let (c ▸ (y , eq)) = #⇒invertible p
          module E = RegularEpi (Cover.covers c)
          module Q = IsCoequalizer E.coequalizer
          x′ = x ∘ cover c
          -- y restricted along either leg of the kernel pair is an
          -- inverse of the same element, so the restrictions agree.
          loc : ∀ k → (x′ ∘ k) · (y ∘ k) ≈ 1#
          loc k = ⟺ (∘-· x′ y k) ○ (eq ⟩∘⟨refl) ○ ∘-1 k
          x′-eq : x′ ∘ E.g ≈ x′ ∘ E.h
          x′-eq = assoc ○ (refl⟩∘⟨ ⟺ Q.equality) ○ sym-assoc
          desc : y ∘ E.h ≈ y ∘ E.g
          desc = inverse-unique (loc E.h)
                   ((refl⟩∘⟨ ⟨⟩-cong₂ (⟺ x′-eq) refl) ○ loc E.g)
          y⁻ = Q.coequalize desc
      in y⁻ , RegularEpi⇒Epi (Cover.covers c) _ _ (begin
           (x · y⁻) ∘ cover c          ≈⟨ ∘-· x y⁻ (cover c) ⟩
           x′ · (y⁻ ∘ cover c)         ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl Q.universal ⟨
           x′ · y                      ≈⟨ eq ⟩
           1#                          ≈⟨ ∘-1 (cover c) ⟨
           1# ∘ cover c                ∎)

record OrderedField : Set (o ⊔ ℓ ⊔ e) where
  field
    commutativeRing : CommutativeRing
    isOrderedField  : IsOrderedField commutativeRing

  open CommutativeRing commutativeRing public
  open IsOrderedField isOrderedField public

------------------------------------------------------------------------
-- Homomorphisms: ring homomorphisms that preserve the order.

record OrderedField⇒ (F G : OrderedField) : Set (o ⊔ ℓ ⊔ e) where
  private
    module F = OrderedField F
    module G = OrderedField G
  field
    ring⇒       : CommutativeRing⇒ F.commutativeRing G.commutativeRing

  open CommutativeRing⇒ ring⇒ public

  field
    preserves-< : ∀ {x y : Γ ⇒ F.Carrier} → x F.< y → arr ∘ x G.< arr ∘ y

  preserves-# : ∀ {x y : Γ ⇒ F.Carrier} → x F.# y → arr ∘ x G.# arr ∘ y
  preserves-# p =
    let (c , l , r) = to F.#⇔ p
    in from G.#⇔ (c , G.<-resp-≈ sym-assoc sym-assoc (preserves-< l)
                    , G.<-resp-≈ sym-assoc sym-assoc (preserves-< r))

  -- As subobjects: <_F ≤ (arr × arr)^* <_G.
  preserves-<ₛ : F.<ₛ ≤ₛ (arr ⁂ arr) ^* G.<ₛ
  preserves-<ₛ = ⊩⇒≤ {φ = F.<ₛ} {(arr ⁂ arr) ^* G.<ₛ}
    (from (⊩-^* {a = ι} (arr ⁂ arr) {G.<ₛ})
      (⊩-resp-≈ (⟺ ((refl⟩∘⟨ ⟺ g-η) ○ ⁂∘⟨⟩))
        (preserves-< (⊩-resp-≈ (⟺ g-η) (⊩-ι F.<ₛ)))))
    where ι = ιₛ F.<ₛ

------------------------------------------------------------------------
-- Identity, composition and isomorphism of homomorphisms

id⇒ᴼ : ∀ {F} → OrderedField⇒ F F
id⇒ᴼ {F} = record
  { ring⇒       = id⇒
  ; preserves-< = λ p → F.<-resp-≈ (⟺ identityˡ) (⟺ identityˡ) p
  }
  where module F = OrderedField F

infixr 9 _∘⇒ᴼ_
_∘⇒ᴼ_ : ∀ {F G H} → OrderedField⇒ G H → OrderedField⇒ F G → OrderedField⇒ F H
_∘⇒ᴼ_ {H = H} g f = record
  { ring⇒       = OrderedField⇒.ring⇒ g ∘⇒ OrderedField⇒.ring⇒ f
  ; preserves-< = λ p → H.<-resp-≈ sym-assoc sym-assoc
                          (OrderedField⇒.preserves-< g (OrderedField⇒.preserves-< f p))
  }
  where module H = OrderedField H

infix 4 _≅ᴼ_
record _≅ᴼ_ (F G : OrderedField) : Set (o ⊔ ℓ ⊔ e) where
  field
    from : OrderedField⇒ F G
    to   : OrderedField⇒ G F
    isoˡ : OrderedField⇒.arr to ∘ OrderedField⇒.arr from ≈ id
    isoʳ : OrderedField⇒.arr from ∘ OrderedField⇒.arr to ≈ id
