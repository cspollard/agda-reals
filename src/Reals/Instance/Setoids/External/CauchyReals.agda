{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: external Cauchy reals (Data.Real.Specification.Bundles) are
-- Cauchy reals objects in Setoids (Categories.Object.Reals.Specification)
-- over the rationals object SetoidsQ.
--
-- The ordered field, Archimedean property and Cauchy completeness are
-- Reals.Instance.Setoids.External{,.Naturals,.Complete}. What is new is
-- rational approximation: x γ is the limit of its own rational
-- approximations (qs γ n), each named inside the rationals object as
-- (a − b) · 1/(d+1) with a, b, d natural numbers (Represent), and
--
--   embed (named (qs γ n))  ≈  ⌜ qs γ n ⌝          (E-pt)
--
-- relates the internal embedding ℚ ⇒ A to the external ⌜_⌝. The
-- construction is generic in the rationals object R, its inverses and
-- the ring map f : R ⇒ A, as the instance at SetoidsQ unfolds the
-- concrete construction (reduced fractions) and exhausts the heap
-- (Performance.md, M6).
------------------------------------------------------------------------

open import Level using (Level)
open import Data.Real.Specification.Bundles using (CauchyReals)

module Reals.Instance.Setoids.External.CauchyReals
  {ℓ : Level} (R : CauchyReals ℓ ℓ ℓ ℓ) where

open import Level using (lift; lower)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Rational using (1/[1+_])
open import Data.Real.Rational.Represent using (numPos; numNeg; den; posPart; negPart)

E : OrderedHeytingField ℓ ℓ ℓ ℓ
E = CauchyReals.orderedHeytingField R

open import Reals.Instance.Setoids.External E public
open import Reals.Instance.Setoids.Ring ℓ using (negate-≈)
open import Reals.Instance.Setoids.External.Naturals E renaming (isArchimedean to isArchimedean′)
open import Reals.Instance.Setoids.External.Complete E using () renaming (isCauchyComplete to isCauchyComplete′)
open import Reals.Instance.Setoids.NaturalNumbers ℓ using (ℕₛ; Setoids-PNNO)
open import Reals.Instance.Setoids.Rationals ℓ using (module SetoidsQ)
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
  using (cartesian; CommutativeRing; CommutativeRing⇒)
open import Categories.Object.NumberObjects cartesian Setoids-PNNO
  using (fromℕᴿ; fromℕᴿ-natural; arr-+; arr-·; arr-neg; PositivesInvertible; PositivesInvertible-⇒; IsRationals)
import Categories.Object.Reals.Specification (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO as S
import Data.Real.Abstract.Archimedean (OrderedHeytingField.isOrderedHeytingField E) as XA
import Data.Real.Abstract.Complete (OrderedHeytingField.isOrderedHeytingField E) as XC
import Data.Real.Specification (OrderedHeytingField.isOrderedHeytingField E) as XS

open Category 𝒮 using (Obj; _⇒_; _∘_; id)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; _⁂_) renaming (_×_ to _×ᶜ_)
open CommutativeRing⇒ using (arr)
module Q = SetoidsQ

private
  module A = OrderedHeytingField E
  module RA = CauchyReals R

  inv : ∀ {Γ} → Γ ⇒ ℕₛ → Γ ⇒ ℝₛ
  inv n = S.1/[1+_] orderedField n

  -- (a − b) as an integer's two parts: fromℕ (pos i) − fromℕ (neg i) ≈ fromℤ i
  posneg : ∀ i → XA.fromℕ (posPart i) A.- XA.fromℕ (negPart i) A.≈ XS.fromℤ i
  posneg (+ n)    = A.trans (A.+-cong A.refl (A.trans (A.sym (A.+-identityʳ (A.- A.0#)))
                      (A.-‿inverseˡ A.0#))) (A.+-identityʳ (XA.fromℕ n))
  posneg -[1+ n ] = A.+-identityˡ (A.- XA.fromℕ (suc n))

------------------------------------------------------------------------
-- A ring map f : R ⇒ A, at an element. Generic in R, its inverses and f.

module Eval (R′ : CommutativeRing) (isR : IsRationals R′) (f : CommutativeRing⇒ R′ ℝᴿ) where
  module R′ = CommutativeRing R′

  pi : PositivesInvertible R′
  pi = IsRationals.invertible isR

  E′ : R′.Carrier ⇒ ℝₛ
  E′ = arr f

  nat-pt : ∀ {Δ} (n : Δ ⇒ ℕₛ) δ → (E′ ∘ (fromℕᴿ R′ ∘ n)) ⟨$⟩ δ A.≈ XA.fromℕ (lower (n ⟨$⟩ δ))
  nat-pt n δ = A.trans (fromℕᴿ-natural f {n ⟨$⟩ δ}) (fromℕ-pt (lower (n ⟨$⟩ δ)))

  recip-pt : ∀ {Δ} (n : Δ ⇒ ℕₛ) δ → (E′ ∘ (proj₁ pi ∘ n)) ⟨$⟩ δ A.≈ XC.1/[1+ lower (n ⟨$⟩ δ) ]
  recip-pt n δ = inv-pt (proj₁ P) (proj₂ P) (lower (n ⟨$⟩ δ))
    where P = PositivesInvertible-⇒ f pi

  tr : ∀ {Δ} (x y : Δ ⇒ R′.Carrier) → x ≡.≡ y → ∀ δ w → (E′ ∘ y) ⟨$⟩ δ A.≈ w → (E′ ∘ x) ⟨$⟩ δ A.≈ w
  tr x .x ≡.refl δ w h = h

  neg-pt : ∀ {Δ} (b : Δ ⇒ R′.Carrier) δ v → (E′ ∘ b) ⟨$⟩ δ A.≈ v → (E′ ∘ (R′.- b)) ⟨$⟩ δ A.≈ A.- v
  neg-pt b δ v bv =
    A.trans (arr-neg f b {δ}) (A.trans (negate-≈ A.commutativeRing ((E′ ∘ b) ⟨$⟩ δ)) (A.-‿cong bv))

  add-pt : ∀ {Δ} (a c : Δ ⇒ R′.Carrier) δ u w → (E′ ∘ a) ⟨$⟩ δ A.≈ u → (E′ ∘ c) ⟨$⟩ δ A.≈ w →
           (E′ ∘ (a R′.+ c)) ⟨$⟩ δ A.≈ u A.+ w
  add-pt a c δ u w au cw =
    A.trans (arr-+ f a c {δ}) (A.trans (+-pt (E′ ∘ a) (E′ ∘ c) δ) (A.+-cong au cw))

  sub-pt : ∀ {Δ} (a b : Δ ⇒ R′.Carrier) δ u v → (E′ ∘ a) ⟨$⟩ δ A.≈ u → (E′ ∘ b) ⟨$⟩ δ A.≈ v →
           (E′ ∘ (a R′.- b)) ⟨$⟩ δ A.≈ u A.- v
  sub-pt a b δ u v au bv = tr (a R′.- b) (a R′.+ (R′.- b)) ≡.refl δ (u A.- v)
    (add-pt a (R′.- b) δ u (A.- v) au (neg-pt b δ v bv))

  mul-pt : ∀ {Δ} (a b : Δ ⇒ R′.Carrier) δ u v → (E′ ∘ a) ⟨$⟩ δ A.≈ u → (E′ ∘ b) ⟨$⟩ δ A.≈ v →
           (E′ ∘ (a R′.· b)) ⟨$⟩ δ A.≈ u A.* v
  mul-pt a b δ u v au bv =
    A.trans (arr-· f a b {δ}) (A.trans (·-pt (E′ ∘ a) (E′ ∘ b) δ) (A.*-cong au bv))

  ----------------------------------------------------------------------
  -- x is the limit of its own terms, named in R′.

  module Approx (ra : XS.IsRationallyApproximable) {Γ : Obj} (x : Γ ⇒ ℝₛ) where
    -- the rational approximations of x γ
    qs : Setoid.Carrier Γ → ℕ → ℚ
    qs γ = proj₁ (XS.IsRationallyApproximable.approximate ra (x ⟨$⟩ γ))

    reg : ∀ γ → XC.IsRegular (λ n → XS.⌜ qs γ n ⌝)
    reg γ = proj₁ (proj₂ (XS.IsRationallyApproximable.approximate ra (x ⟨$⟩ γ)))

    lim : ∀ γ → XC.IsLimit (λ n → XS.⌜ qs γ n ⌝) (x ⟨$⟩ γ)
    lim γ = proj₂ (proj₂ (XS.IsRationallyApproximable.approximate ra (x ⟨$⟩ γ)))

    -- a natural number computed from the term qs γ n
    natₛ′ : (ℚ → ℕ) → discrete Γ ×ᶜ ℕₛ ⇒ ℕₛ
    natₛ′ h = record
      { to   = λ p → lift (h (qs (proj₁ p) (lower (proj₂ p))))
      ; cong = λ { (≡.refl , ≡.refl) → ≡.refl } }

    posN negN rec q : discrete Γ ×ᶜ ℕₛ ⇒ R′.Carrier
    posN = fromℕᴿ R′ ∘ natₛ′ numPos
    negN = fromℕᴿ R′ ∘ natₛ′ numNeg
    rec  = proj₁ pi ∘ natₛ′ den
    q    = (posN R′.- negN) R′.· rec

    E-pt : ∀ p → (E′ ∘ q) ⟨$⟩ p A.≈ XS.⌜ qs (proj₁ p) (lower (proj₂ p)) ⌝
    E-pt p =
      A.trans
        (tr q ((posN R′.- negN) R′.· rec) ≡.refl p
          ((XA.fromℕ (numPos r) A.- XA.fromℕ (numNeg r)) A.* XC.1/[1+ den r ])
          (mul-pt (posN R′.- negN) rec p (XA.fromℕ (numPos r) A.- XA.fromℕ (numNeg r)) (XC.1/[1+ den r ])
            (sub-pt posN negN p (XA.fromℕ (numPos r)) (XA.fromℕ (numNeg r))
              (nat-pt (natₛ′ numPos) p) (nat-pt (natₛ′ numNeg) p))
            (recip-pt (natₛ′ den) p)))
        (A.*-cong (posneg (ℚ.↥ r)) A.refl)
      where
      r : ℚ
      r = qs (proj₁ p) (lower (proj₂ p))

    isRegular : S.IsRegular orderedField (E′ ∘ q)
    isRegular = record { modulus = λ {Δ} g m k →
      ⇒within {Δ} {inv m + inv k} {(E′ ∘ q) ∘ ⟨ g , m ⟩} {(E′ ∘ q) ∘ ⟨ g , k ⟩} λ δ →
        XC.Within-resp-≈ (A.sym (inv+inv-at m k δ))
          (A.sym (E-pt (g ⟨$⟩ δ , m ⟨$⟩ δ))) (A.sym (E-pt (g ⟨$⟩ δ , k ⟨$⟩ δ)))
          (reg (g ⟨$⟩ δ) (lower (m ⟨$⟩ δ)) (lower (k ⟨$⟩ δ))) }

    isLimit : S.IsLimit orderedField (E′ ∘ q) (x ∘ Cover.cover (discreteCover Γ))
    isLimit = record { converges = λ {Δ} g n →
      ⇒within {Δ} {inv n} {(E′ ∘ q) ∘ ⟨ g , n ⟩} {(x ∘ Cover.cover (discreteCover Γ)) ∘ g} λ δ →
        XC.Within-resp-≈ (A.sym (inv-at n δ))
          (A.sym (E-pt (g ⟨$⟩ δ , n ⟨$⟩ δ))) A.refl
          (lim (g ⟨$⟩ δ) (lower (n ⟨$⟩ δ))) }

------------------------------------------------------------------------
-- The bundle

private
  module EQ = Eval Q.ℚ-ring Q.isRationals (S.embed Q.isRationals orderedField)

isRationallyApproximable : S.IsRationallyApproximable Q.isRationals orderedField
isRationallyApproximable = record { approximate = λ {Γ} x →
  discreteCover Γ ▸ (EQ.Approx.q RA.isRationallyApproximable x
                    , EQ.Approx.isRegular RA.isRationallyApproximable x
                    , EQ.Approx.isLimit RA.isRationallyApproximable x) }

-- the Archimedean property and Cauchy completeness, at this ordered field
-- (the same module copy as orderedField, so that users need not compare
-- two copies of the ordered field object)
isArchimedean : S.IsArchimedean orderedField
isArchimedean = isArchimedean′ RA.isArchimedean

isCauchyComplete : S.IsCauchyComplete orderedField
isCauchyComplete = isCauchyComplete′ RA.isCauchyComplete

cauchyReals : S.CauchyReals Q.isRationals
cauchyReals = record
  { orderedField             = orderedField
  ; isCauchyComplete         = isCauchyComplete
  ; isRationallyApproximable = isRationallyApproximable
  }
