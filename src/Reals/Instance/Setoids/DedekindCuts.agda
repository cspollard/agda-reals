{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cuts in Setoids have values in Bishop's reals, for any rationals
-- object R whose elements are fractions (Reals.Instance.Setoids.Dedekind
-- applies this at SetoidsQ).  Generic in R, because stating facts about
-- the map ℚ ⇒ ℝ at SetoidsQ unfolds its construction and exhausts the
-- heap (Performance.md).
--
-- An internal cut L, U ↣ Γ × R gives at each γ the cut
--   { r ∈ ℚ | (γ , named r) ∈ L },  { r ∈ ℚ | (γ , named r) ∈ U }
-- of stdlib's ℚ, where named r is r in R.  Its value is
-- Data.Real.Bishop.Instances.Dedekind, and the values form a map out of
-- the discrete cover of Γ.  Conversely every element p of R has a value
-- val p ∈ ℚ, and by roundedness (γ , p) lies in the cut iff
-- (γ , named (val p)) does.
------------------------------------------------------------------------

module Reals.Instance.Setoids.DedekindCuts where

open import Level using (0ℓ; lift; lower)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as ℚ
open import Data.Unit.Polymorphic using (tt)
open import Data.Empty using (⊥)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Unary using (Pred)

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)

import Data.Real.Bishop.Instances.Complete as Bishop
import Data.Real.Bishop.Instances.Dedekind as BishopDedekind
open import Data.Real.Bishop.Base using (ℝ; fromℚ; _≃_)
import Data.Real.Bishop.Base as B
open import Data.Real.Bishop.Properties.Equality using (≃-sym; ≃-trans; ≃-refl)
open import Data.Real.Bishop.Properties.Order using (<-respˡ-≃; <-respʳ-≃)
open import Data.Real.Bishop.Properties.Rational
  using (fromℚ-mono-<; fromℚ-cancel-<)
import Data.Real.Rational as Q
open import Data.Real.Specification.Cut using (IsCut)

open import Reals.Instance.Setoids.External.CauchyReals Bishop.cauchyReals
  using (E; ℝₛ; ℝᴿ; orderedField; isArchimedean; <⇔; module Eval)
open import Reals.Instance.Setoids.NaturalNumbers 0ℓ using (ℕₛ; Setoids-PNNO)
open import Reals.Instance.Setoids.Rationals 0ℓ using (module SetoidsQ)
open import Categories.Internal.Instance.Setoids 0ℓ
open import Categories.Internal.Logic (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)
open import Categories.Object.OrderedField (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ)
  using (cartesian; CommutativeRing; CommutativeRing⇒)
open import Categories.Object.NumberObjects cartesian Setoids-PNNO using (fromℕᴿ; IsRationals)
import Categories.Object.Integers.Universal (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as ℤᵁ
import Categories.Object.Rationals.Ordered (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as Ordered
open import Categories.Category.BinaryProducts 𝒮 using (module BinaryProducts)
open import Categories.Category.Cartesian 𝒮 using (Cartesian)
import Categories.Object.Reals.Specification (Setoids-Regular 0ℓ) (Setoids-Extensive 0ℓ) Setoids-PNNO as S
open import Data.Real.Abstract.Field.Bundles using (module OrderedHeytingField)
import Data.Real.Abstract.Complete (OrderedHeytingField.isOrderedHeytingField E) as XC
import Data.Real.Abstract.Archimedean (OrderedHeytingField.isOrderedHeytingField E) as XA
import Data.Real.Specification (OrderedHeytingField.isOrderedHeytingField E) as XS
open import Data.Real.Specification.Bundles using (module CauchyReals)

open Category 𝒮 using (Obj; _⇒_; _∘_; _≈_; id)
open CommutativeRing⇒ using (arr)

open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; _⁂_) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)
open IsCut using (inhabitedL)

------------------------------------------------------------------------------------------------------------------------------------------
-- The argument, for any rationals object R in which every element p is
-- (a − b)/(d + 1): p · (d + 1) = a − b.

module SQ = SetoidsQ

module Cuts (R : CommutativeRing) (isR : IsRationals R)
            (fraction : ∀ p → SQ.Fraction R (pt {CommutativeRing.Carrier R} p)) where

  private
    module A = OrderedHeytingField E
    module R = CommutativeRing R

    embed : CommutativeRing⇒ R ℝᴿ
    embed = S.embed isR orderedField

    module EQ = Eval R isR embed

    Qᶜ : Obj
    Qᶜ = R.Carrier

    -- The real an element of the rationals object stands for.
    ρ : Setoid.Carrier Qᶜ → ℝ
    ρ a = arr embed ⟨$⟩ a

  ------------------------------------------------------------------------
  -- Internal and stdlib rationals
  private
    ra : XS.IsRationallyApproximable
    ra = CauchyReals.isRationallyApproximable Bishop.cauchyReals

    const : ≡.setoid ℚ ⇒ ℝₛ
    const = record { to = fromℚ ; cong = λ { {r} ≡.refl → ≃-refl {fromℚ r} } }

    opaque
      -- r, in the rationals object
      named : ℚ → Setoid.Carrier Qᶜ
      named r = EQ.Approx.q ra const ⟨$⟩ (r , lift 0)

      ρ-named : ∀ r → ρ (named r) ≃ fromℚ r
      ρ-named r = ≃-trans {ρ (named r)} {XS.⌜ r ⌝} {fromℚ r}
        (EQ.Approx.E-pt ra const (r , lift 0)) (Bishop.⌜⌝≃fromℚ r)

  -- The value of an element p of Qᶜ.
  private
    count : ⋆ ⇒ ℕₛ → ℕ
    count n = lower (n ⟨$⟩ tt)

    val : Setoid.Carrier Qᶜ → ℚ
    val p = let SQ.fractionᶠ a b d _ = fraction p
            in (Q.ℕ→ℚ (count a) ℚ.- Q.ℕ→ℚ (count b)) ℚ.* Q.1/[1+ count d ]

    opaque
      ρ-fraction : ∀ p (a b d : ⋆ ⇒ ℕₛ) →
        Setoid._≈_ Qᶜ ((pt p R.· (fromℕᴿ R ∘ (ℤᵁ.ℤ.ℕ.suc d))) ⟨$⟩ tt)
                      ((fromℕᴿ R ∘ a R.- fromℕᴿ R ∘ b) ⟨$⟩ tt) →
        ρ p ≃ fromℚ ((Q.ℕ→ℚ (count a) ℚ.- Q.ℕ→ℚ (count b)) ℚ.* Q.1/[1+ count d ])
      ρ-fraction p a b d eq = ≃-trans {ρ p}
        {(XA.fromℕ m A.- XA.fromℕ n) A.* XC.1/[1+ k ]}
        {fromℚ ((Q.ℕ→ℚ m ℚ.- Q.ℕ→ℚ n) ℚ.* Q.1/[1+ k ])}
        quotient
        (Bishop.prod-cong {XA.fromℕ m A.- XA.fromℕ n} {XC.1/[1+ k ]}
          (Q.ℕ→ℚ m ℚ.- Q.ℕ→ℚ n) Q.1/[1+ k ]
          (Bishop.sum-cong {XA.fromℕ m} {A.- XA.fromℕ n} (Q.ℕ→ℚ m) (ℚ.- Q.ℕ→ℚ n)
            (Bishop.fromℕ≃ m) (Bishop.neg-cong {XA.fromℕ n} (Q.ℕ→ℚ n) (Bishop.fromℕ≃ n)))
          (Bishop.1/[1+]≃ k))
        where
        m n k : ℕ
        m = count a
        n = count b
        k = count d

        natural-pt : ∀ (j : ⋆ ⇒ ℕₛ) → (arr embed ∘ (fromℕᴿ R ∘ j)) ⟨$⟩ tt ≃ XA.fromℕ (count j)
        natural-pt j = EQ.nat-pt j tt

        cleared : ρ p A.* XA.fromℕ (suc k) ≃ XA.fromℕ m A.- XA.fromℕ n
        cleared =
          A.trans (A.sym (EQ.mul-pt (pt p) (fromℕᴿ R ∘ (ℤᵁ.ℤ.ℕ.suc d)) tt (ρ p) (XA.fromℕ (suc k))
                            A.refl (natural-pt (ℤᵁ.ℤ.ℕ.suc d))))
          (A.trans (Func.cong (arr embed) eq)
            (EQ.sub-pt (fromℕᴿ R ∘ a) (fromℕᴿ R ∘ b) tt (XA.fromℕ m) (XA.fromℕ n)
              (natural-pt a) (natural-pt b)))

        quotient : ρ p ≃ (XA.fromℕ m A.- XA.fromℕ n) A.* XC.1/[1+ k ]
        quotient =
          A.trans (A.sym (A.*-identityʳ (ρ p)))
          (A.trans (A.*-cong A.refl (A.sym (XC.1/[1+]-inverse k)))
          (A.trans (A.sym (A.*-assoc (ρ p) (XA.fromℕ (suc k)) XC.1/[1+ k ]))
                   (A.*-cong cleared A.refl)))

      ρ-val : ∀ p → ρ p ≃ fromℚ (val p)
      ρ-val p = let SQ.fractionᶠ a b d eq = fraction p in ρ-fraction p a b d (eq {tt})

  ------------------------------------------------------------------------
  -- The order of Qᶜ is that of the values

  private
    lt-of : ∀ {a b s t} → ρ a ≃ fromℚ s → ρ b ≃ fromℚ t → s ℚ.< t → ρ a B.< ρ b
    lt-of {a} {b} {s} {t} ha hb s<t =
      <-respˡ-≃ {fromℚ s} {ρ a} {ρ b} (≃-sym {ρ a} {fromℚ s} ha)
        (<-respʳ-≃ {fromℚ s} {fromℚ t} {ρ b} (≃-sym {ρ b} {fromℚ t} hb) (fromℚ-mono-< s<t))

    lt-to : ∀ {a b s t} → ρ a ≃ fromℚ s → ρ b ≃ fromℚ t → ρ a B.< ρ b → s ℚ.< t
    lt-to {a} {b} {s} {t} ha hb a<b = fromℚ-cancel-<
      (<-respˡ-≃ {ρ a} {fromℚ s} {fromℚ t} ha (<-respʳ-≃ {ρ a} {ρ b} {fromℚ t} hb a<b))

  ------------------------------------------------------------------------
  -- A cut over Γ, at a point of Γ

  private
    module Point {Γ : Obj} (L U : Sub (Γ ×ᶜ Qᶜ)) (cut : S.IsCut isR L U)
                 (γ : Setoid.Carrier Γ) where
      private module C = S.IsCut cut

      InL InU : Setoid.Carrier Qᶜ → Set
      InL a = ⟨ pt γ , pt a ⟩ ⊩ L
      InU a = ⟨ pt γ , pt a ⟩ ⊩ U

      -- Forcing at a point of a cover of the point gives forcing at the point.
      private
        at-point : ∀ {Δ} (V : Sub (Γ ×ᶜ Qᶜ)) (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (δ : Setoid.Carrier Δ) →
                   Setoid._≈_ Γ (g ⟨$⟩ δ) γ → ⟨ g , q ⟩ ⊩ V → ⟨ pt γ , pt (q ⟨$⟩ δ) ⟩ ⊩ V
        at-point V g q δ e h = ⊩-resp-≈ (e , Setoid.refl Qᶜ) (⊩-stable (pt δ) h)

      L-down : ∀ {a b} → ρ a B.< ρ b → InL b → InL a
      L-down {a} {b} a<b h = from (C.roundedL (pt γ) (pt a))
        (pureᴸ (pt b
          , Ordered.hom-reflect isR orderedField embed (from <⇔ λ _ → a<b)
          , ⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ) h))

      U-up : ∀ {a b} → ρ a B.< ρ b → InU a → InU b
      U-up {a} {b} a<b h = from (C.roundedU (pt γ) (pt b))
        (pureᴸ (pt a
          , Ordered.hom-reflect isR orderedField embed (from <⇔ λ _ → a<b)
          , ⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ) h))

      L-open : ∀ {a} → InL a → Σ[ b ∈ Setoid.Carrier Qᶜ ] (ρ a B.< ρ b × InL b)
      L-open {a} h =
        let l = to (C.roundedL (pt γ) (pt a)) h
            c = Locally.cov l
            (r , a<r , hr) = Locally.val l
            δ = proj₁ (surjective (Cover.covers c) tt)
        in r ⟨$⟩ δ
         , to <⇔ (Ordered.hom-< isR orderedField embed a<r) δ
         , at-point L (pt γ ∘ Cover.cover c) r δ (Setoid.refl Γ) hr

      U-open : ∀ {a} → InU a → Σ[ b ∈ Setoid.Carrier Qᶜ ] (ρ b B.< ρ a × InU b)
      U-open {a} h =
        let l = to (C.roundedU (pt γ) (pt a)) h
            c = Locally.cov l
            (r , r<a , hr) = Locally.val l
            δ = proj₁ (surjective (Cover.covers c) tt)
        in r ⟨$⟩ δ
         , to <⇔ (Ordered.hom-< isR orderedField embed r<a) δ
         , at-point U (pt γ ∘ Cover.cover c) r δ (Setoid.refl Γ) hr

    -- The cut of stdlib's ℚ at γ.
      Lγ Uγ : Pred ℚ 0ℓ
      Lγ r = InL (named r)
      Uγ r = InU (named r)

      L⇔ : ∀ a → InL a ⇔ Lγ (val a)
      L⇔ a = mk⇔
        (λ h → let (b , a<b , hb) = L-open h
               in L-down {named (val a)} {b} (lt-of {named (val a)} {b} (ρ-named (val a)) (ρ-val b)
                     (lt-to {a} {b} (ρ-val a) (ρ-val b) a<b)) hb)
        (λ h → let (b , n<b , hb) = L-open h
               in L-down {a} {b} (lt-of {a} {b} (ρ-val a) (ρ-val b)
                     (lt-to {named (val a)} {b} (ρ-named (val a)) (ρ-val b) n<b)) hb)

      U⇔ : ∀ a → InU a ⇔ Uγ (val a)
      U⇔ a = mk⇔
        (λ h → let (b , b<a , hb) = U-open h
               in U-up {b} {named (val a)} (lt-of {b} {named (val a)} (ρ-val b) (ρ-named (val a))
                     (lt-to {b} {a} (ρ-val b) (ρ-val a) b<a)) hb)
        (λ h → let (b , b<n , hb) = U-open h
               in U-up {b} {a} (lt-of {b} {a} (ρ-val b) (ρ-val a)
                     (lt-to {b} {named (val a)} (ρ-val b) (ρ-named (val a)) b<n)) hb)

      private
        somewhere : ∀ (V : Sub (Γ ×ᶜ Qᶜ)) →
                    Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ V) →
                    Σ[ a ∈ Setoid.Carrier Qᶜ ] ⟨ pt γ , pt a ⟩ ⊩ V
        somewhere V (c ▸ (q , h)) =
          let (δ , e) = surjective (Cover.covers c) γ
          in q ⟨$⟩ δ , at-point V (Cover.cover c) q δ e h

      isCut : IsCut Lγ Uγ
      roundedL→ : ∀ r → Lγ r → Σ[ s ∈ ℚ ] (r ℚ.< s × Lγ s)
      roundedL→ r h =
        let (b , n<b , hb) = L-open {named r} h
        in val b , lt-to {named r} {b} (ρ-named r) (ρ-val b) n<b , to (L⇔ b) hb

      roundedU→ : ∀ r → Uγ r → Σ[ s ∈ ℚ ] (s ℚ.< r × Uγ s)
      roundedU→ r h =
        let (b , b<n , hb) = U-open {named r} h
        in val b , lt-to {b} {named r} (ρ-val b) (ρ-named r) b<n , to (U⇔ b) hb

      isCut = record
        { inhabitedL = let (a , h) = somewhere L C.inhabitedL in val a , to (L⇔ a) h
        ; inhabitedU = let (a , h) = somewhere U C.inhabitedU in val a , to (U⇔ a) h
        ; roundedL   = λ r → mk⇔
            (roundedL→ r)
            (λ (s , r<s , h) → L-down {named r} {named s}
               (lt-of {named r} {named s} (ρ-named r) (ρ-named s) r<s) h)
        ; roundedU   = λ r → mk⇔
            (roundedU→ r)
            (λ (s , s<r , h) → U-up {named s} {named r}
               (lt-of {named s} {named r} (ρ-named s) (ρ-named r) s<r) h)
        ; disjoint   = λ r l u → initial⇒empty (C.disjoint (pt γ) (pt (named r)) l u) tt
        ; located    = λ {r} {s} r<s → located r s r<s
        }
        where
        located : ∀ r s → r ℚ.< s → Lγ r ⊎ Uγ s
        located r s r<s =
          let (c , l , u) = C.located (pt γ)
                (Ordered.hom-reflect isR orderedField embed {q = pt (named r)} {r = pt (named s)}
                  (from <⇔ λ _ → lt-of {named r} {named s} (ρ-named r) (ρ-named s) r<s))
          in [ (λ δ → inj₁ (⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ) (⊩-stable (pt δ) l)))
             , (λ δ → inj₂ (⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ) (⊩-stable (pt δ) u)))
             ]′ (proj₁ (surjective (BinaryCover.covers c) tt))

      value : Σ[ x ∈ ℝ ] XS.IsCutValue Lγ Uγ x
      value = XS.IsDedekindComplete.value BishopDedekind.isDedekindComplete Lγ Uγ isCut

      private
        ρ≃⌜val⌝ : ∀ a → XS.⌜ val a ⌝ ≃ ρ a
        ρ≃⌜val⌝ a = ≃-trans {XS.⌜ val a ⌝} {fromℚ (val a)} {ρ a}
          (Bishop.⌜⌝≃fromℚ (val a)) (≃-sym {ρ a} {fromℚ (val a)} (ρ-val a))

      lower⇔ : ∀ a → (γ , a) ∈ L ⇔ (ρ a A.< proj₁ value)
      lower⇔ a = mk⇔
        (λ e → <-respˡ-≃ {XS.⌜ val a ⌝} {ρ a} {proj₁ value} (ρ≃⌜val⌝ a)
          (to (XS.IsCutValue.lower (proj₂ value) (val a))
            (to (L⇔ a) (⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ) (to (∈⇔⊩ {φ = L}) e)))))
        (λ lt → from (∈⇔⊩ {φ = L}) (⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ)
          (from (L⇔ a) (from (XS.IsCutValue.lower (proj₂ value) (val a))
            (<-respˡ-≃ {ρ a} {XS.⌜ val a ⌝} {proj₁ value}
              (≃-sym {XS.⌜ val a ⌝} {ρ a} (ρ≃⌜val⌝ a)) lt)))))

      upper⇔ : ∀ a → (γ , a) ∈ U ⇔ (proj₁ value A.< ρ a)
      upper⇔ a = mk⇔
        (λ e → <-respʳ-≃ {proj₁ value} {XS.⌜ val a ⌝} {ρ a} (ρ≃⌜val⌝ a)
          (to (XS.IsCutValue.upper (proj₂ value) (val a))
            (to (U⇔ a) (⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ) (to (∈⇔⊩ {φ = U}) e)))))
        (λ lt → from (∈⇔⊩ {φ = U}) (⊩-resp-≈ (Setoid.refl Γ , Setoid.refl Qᶜ)
          (from (U⇔ a) (from (XS.IsCutValue.upper (proj₂ value) (val a))
            (<-respʳ-≃ {proj₁ value} {ρ a} {XS.⌜ val a ⌝}
              (≃-sym {XS.⌜ val a ⌝} {ρ a} (ρ≃⌜val⌝ a)) lt)))))

  ------------------------------------------------------------------------
  -- Dedekind completeness

  isDedekindComplete : S.IsDedekindComplete isR orderedField
  isDedekindComplete = record { value = λ {Γ} L U cut → discreteCover Γ ▸ (x L U cut , isValue L U cut) }
    where
    module _ {Γ : Obj} (L U : Sub (Γ ×ᶜ Qᶜ)) (cut : S.IsCut isR L U) where
      module P = Point L U cut

      k : discrete Γ ⇒ Γ
      k = Cover.cover (discreteCover Γ)

      x : discrete Γ ⇒ ℝₛ
      x = record
        { to   = λ γ → proj₁ (P.value γ)
        ; cong = λ { {γ} ≡.refl → ≃-refl {proj₁ (P.value γ)} }
        }

      isValue : S.IsCutValue isR orderedField ((k ⁂ id) ^* L) ((k ⁂ id) ^* U) x
      isValue = record
        { lower = λ {Δ} g q → mk⇔
            (λ h → from (<⇔ {x = arr embed ∘ q} {y = x ∘ g}) λ δ →
              to (P.lower⇔ (g ⟨$⟩ δ) (q ⟨$⟩ δ))
                (to (⊩⇔∈ {a = (k ⁂ id) ∘ ⟨ g , q ⟩} {φ = L})
                  (to (⊩-^* {a = ⟨ g , q ⟩} (k ⁂ id) {L}) h) δ))
            (λ lt → from (⊩-^* {a = ⟨ g , q ⟩} (k ⁂ id) {L})
              (from (⊩⇔∈ {a = (k ⁂ id) ∘ ⟨ g , q ⟩} {φ = L}) λ δ →
                from (P.lower⇔ (g ⟨$⟩ δ) (q ⟨$⟩ δ))
                  (to (<⇔ {x = arr embed ∘ q} {y = x ∘ g}) lt δ)))
        ; upper = λ {Δ} g q → mk⇔
            (λ h → from (<⇔ {x = x ∘ g} {y = arr embed ∘ q}) λ δ →
              to (P.upper⇔ (g ⟨$⟩ δ) (q ⟨$⟩ δ))
                (to (⊩⇔∈ {a = (k ⁂ id) ∘ ⟨ g , q ⟩} {φ = U})
                  (to (⊩-^* {a = ⟨ g , q ⟩} (k ⁂ id) {U}) h) δ))
            (λ lt → from (⊩-^* {a = ⟨ g , q ⟩} (k ⁂ id) {U})
              (from (⊩⇔∈ {a = (k ⁂ id) ∘ ⟨ g , q ⟩} {φ = U}) λ δ →
                from (P.upper⇔ (g ⟨$⟩ δ) (q ⟨$⟩ δ))
                  (to (<⇔ {x = x ∘ g} {y = arr embed ∘ q}) lt δ)))
        }
