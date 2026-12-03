{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M7: the Dedekind reals are Dedekind complete, hence a DedekindReals.
--
-- A cut (L, U) of ℚ at Γ is itself an element x = make L U of ℝᴰ at Γ,
-- no cover needed. Its value property is roundedness: q ∈ L iff some
-- r > q is in L, iff ⌜q⌝ < x (some r is above ⌜q⌝ and in the lower
-- part of x); dually for U.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Internal.PowerObject as PO

module Reals.Construction.Dedekind.Reals
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (PQ : PO.PowerObject regular extensive (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
open NO cartesian pnno using (module IsRationals)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
open import Reals.Construction.Dedekind.Cut regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Rational regular extensive pnno heyting isRationals PQ
open import Reals.Construction.Dedekind.Order regular extensive pnno heyting isRationals PQ
  using (<ₛ; _<_; ⊩-<; between)
open import Reals.Construction.Dedekind.CommRing regular extensive pnno heyting isRationals PQ
  using (⌜id⌝; ⌜⌝⇒)
open import Reals.Construction.Dedekind.Field regular extensive pnno heyting isRationals PQ
  using (orderedFieldᴰ; isArchimedeanᴰ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module IC = S.IsCut
  Qᶜ = ℚ.Carrier

  variable
    Γ Δ : Obj

  <-resp : ∀ {x x′ y y′ : Γ ⇒ ℝᴰ} → x ≈ x′ → y ≈ y′ → x < y → x′ < y′
  <-resp ex ey = ⊩-resp-≈ {φ = <ₛ} (⟨⟩-cong₂ ex ey)

  <-local : ∀ {a b : Γ ⇒ ℝᴰ} (c : Cover Γ) → a ∘ cover c < b ∘ cover c → a < b
  <-local {a = a} {b} c p = ⊩-local {a = ⟨ a , b ⟩} {φ = <ₛ} c (⊩-resp-≈ {φ = <ₛ} (⟺ ⟨⟩∘) p)

  -- the embedding of ℚ given by the specification is ⌜_⌝ᴰ
  ⌜⌝-spec : ∀ (q : Γ ⇒ Qᶜ) → S.⌜_⌝ isRationals orderedFieldᴰ q ≈ ⌜ q ⌝ᴰ
  ⌜⌝-spec q = (IsRationals.unique isRationals (S.embed isRationals orderedFieldᴰ) ⌜⌝⇒ ⟩∘⟨refl) ○ ⌜id⌝ q

  -- pulling back along id ⁂ id
  pb : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ (id ⁂ id) ^* φ ⇔ ⟨ g , q ⟩ ⊩ φ
  pb {φ = φ} g q = mk⇔
    (λ m → ⊩-resp-≈ {φ = φ} (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ identityˡ) (to (⊩-^* {a = ⟨ g , q ⟩} (id ⁂ id) {φ}) m))
    (λ m → from (⊩-^* {a = ⟨ g , q ⟩} (id ⁂ id) {φ})
             (⊩-resp-≈ {φ = φ} (⟺ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ identityˡ)) m))

------------------------------------------------------------------------
-- Dedekind completeness

module _ {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where
  private
    x = make L U ic

  value-lower : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L ⇔ ⌜ q ⌝ᴰ < x ∘ g
  value-lower {Δ} g q = mk⇔ (λ m → fwd (to (IC.roundedL ic g q) m)) (λ p → bwd (to ⊩-< p))
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ L) → ⌜ q ⌝ᴰ < x ∘ g
    fwd (c , r , q<r , r∈) = <-local c (between ⌜ q ⌝ᴰ (x ∘ g) (cover c) r
      (from (upper-⌜⌝ q (cover c) r) q<r)
      (from (lower-∘ x g (cover c) r) (from (lower-make L U ic (g ∘ cover c) r) r∈)))

    bwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ cover c , r ⟩ ⊩ upper (cutOf ⌜ q ⌝ᴰ) × ⟨ cover c , r ⟩ ⊩ lower (cutOf (x ∘ g))) →
          ⟨ g , q ⟩ ⊩ L
    bwd (c , r , u , l) = from (IC.roundedL ic g q)
      (c , r , to (upper-⌜⌝ q (cover c) r) u , to (lower-make L U ic (g ∘ cover c) r) (to (lower-∘ x g (cover c) r) l))

  value-upper : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U ⇔ x ∘ g < ⌜ q ⌝ᴰ
  value-upper {Δ} g q = mk⇔ (λ m → fwd (to (IC.roundedU ic g q) m)) (λ p → bwd (to ⊩-< p))
    where
    fwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U) → x ∘ g < ⌜ q ⌝ᴰ
    fwd (c , r , r<q , r∈) = <-local c (between (x ∘ g) ⌜ q ⌝ᴰ (cover c) r
      (from (upper-∘ x g (cover c) r) (from (upper-make L U ic (g ∘ cover c) r) r∈))
      (from (lower-⌜⌝ q (cover c) r) r<q))

    bwd : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
            (⟨ cover c , r ⟩ ⊩ upper (cutOf (x ∘ g)) × ⟨ cover c , r ⟩ ⊩ lower (cutOf ⌜ q ⌝ᴰ)) →
          ⟨ g , q ⟩ ⊩ U
    bwd (c , r , u , l) = from (IC.roundedU ic g q)
      (c , r , to (lower-⌜⌝ q (cover c) r) l , to (upper-make L U ic (g ∘ cover c) r) (to (upper-∘ x g (cover c) r) u))

isDedekindCompleteᴰ : S.IsDedekindComplete isRationals orderedFieldᴰ
isDedekindCompleteᴰ = record { value = λ L U ic → idᶜ , make L U ic , value L U ic }
  where
  value : ∀ {Γ} (L U : Sub (Γ ×ᶜ Qᶜ)) (ic : S.IsCut isRationals L U) →
          S.IsCutValue isRationals orderedFieldᴰ ((id ⁂ id) ^* L) ((id ⁂ id) ^* U) (make L U ic)
  value L U ic = record
    { lower = λ g q → ⇔-trans (pb {φ = L} g q) (⇔-trans (value-lower ic g q) (resp⇔ (⟺ (⌜⌝-spec q)) refl))
    ; upper = λ g q → ⇔-trans (pb {φ = U} g q) (⇔-trans (value-upper ic g q) (resp⇔ refl (⟺ (⌜⌝-spec q))))
    }
    where
    ⇔-trans : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} → A ⇔ B → B ⇔ C → A ⇔ C
    ⇔-trans f h = mk⇔ (λ a → to h (to f a)) (λ c → from f (from h c))
    resp⇔ : ∀ {Δ} {x x′ y y′ : Δ ⇒ ℝᴰ} → x ≈ x′ → y ≈ y′ → x < y ⇔ x′ < y′
    resp⇔ ex ey = mk⇔ (<-resp ex ey) (<-resp (⟺ ex) (⟺ ey))

------------------------------------------------------------------------
-- The bundle

dedekindReals : S.DedekindReals isRationals
dedekindReals = record
  { orderedField       = orderedFieldᴰ
  ; isArchimedean      = isArchimedeanᴰ
  ; isDedekindComplete = isDedekindCompleteᴰ
  }
