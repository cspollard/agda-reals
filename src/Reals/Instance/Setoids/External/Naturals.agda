{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M13f: the naturals, the moduli 1/(n+1) and Within, pointwise.
--
-- For an external ordered Heyting field E, seen as an ordered field
-- object in Setoids (Reals.Instance.Setoids.External), the internal
-- n ↦ n · 1 and n ↦ 1/(n+1) (Categories.Object.Reals.Specification) are
-- evaluated at an element and compared with the external fromℕ and
-- 1/[1+_] (Data.Real.Abstract.{Archimedean,Complete}), and internal
-- Within is pointwise Within. Then the external IsArchimedean is the
-- internal one.
------------------------------------------------------------------------

open import Level using (Level)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

module Reals.Instance.Setoids.External.Naturals
  {ℓ : Level} (E : OrderedHeytingField ℓ ℓ ℓ ℓ) where

open import Level using (lift; lower)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic using (tt)
open import Function.Bundles using (_⟨$⟩_; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Category.BinaryProducts using (module BinaryProducts)
open import Categories.Category.Cartesian using (Cartesian)

open import Reals.Instance.Setoids.External E
open import Reals.Instance.Setoids.NaturalNumbers ℓ using (ℕₛ; Setoids-PNNO)
open import Categories.Internal.Instance.Setoids ℓ
open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)
open import Categories.Object.OrderedField (Setoids-Regular ℓ) (Setoids-Extensive ℓ) using (cartesian; CommutativeRing)
open import Categories.Object.NumberObjects cartesian Setoids-PNNO
  using (fromℕᴿ; fromℕᴿ-zero; fromℕᴿ-suc)
open import Categories.Object.NaturalNumbers.Recursion cartesian Setoids-PNNO using (s)
import Categories.Object.Reals.Specification (Setoids-Regular ℓ) (Setoids-Extensive ℓ) Setoids-PNNO as S

open import Data.Real.Abstract.Field.Properties (OrderedHeytingField.isOrderedHeytingField E) using (inverse-unique)
import Data.Real.Abstract.Archimedean (OrderedHeytingField.isOrderedHeytingField E) as XA
import Data.Real.Abstract.Complete (OrderedHeytingField.isOrderedHeytingField E) as XC

open Category 𝒮 using (Obj; _⇒_; _∘_; id; _≈_)
open BinaryProducts (Cartesian.products cartesian) using (⟨_,_⟩; _⁂_) renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)

private
  module A = OrderedHeytingField E

  variable
    Γ Δ : Obj

  -- 1/(n+1) in the ordered field, the one in the specification
  inv : Γ ⇒ ℕₛ → Γ ⇒ ℝₛ
  inv n = S.1/[1+_] orderedField n

------------------------------------------------------------------------
-- n ↦ n · 1 and 1/(n+1), pointwise

fromℕ-pt : ∀ k → fromℕᴿ ℝᴿ ⟨$⟩ lift k A.≈ XA.fromℕ k
fromℕ-pt zero = fromℕᴿ-zero {ℝᴿ} {⋆} {tt}
fromℕ-pt (suc k) =
  A.trans (fromℕᴿ-suc {ℝᴿ} (pt ℕₛ (lift k)) {tt})
    (A.trans (+-pt (fromℕᴿ ℝᴿ ∘ pt ℕₛ (lift k)) 1# tt)
      (A.trans (A.+-cong (fromℕ-pt k) A.refl) (A.+-comm (XA.fromℕ k) A.1#)))

-- Any inverse of n ↦ n + 1 is pointwise 1/(n+1).
inv-pt : ∀ (r : ℕₛ ⇒ ℝₛ) → (fromℕᴿ ℝᴿ ∘ s) · r ≈ 1# → ∀ k → r ⟨$⟩ lift k A.≈ XC.1/[1+ k ]
inv-pt r e k = inverse-unique {XA.fromℕ (suc k)} {r ⟨$⟩ lift k} {XC.1/[1+ k ]}
  (A.trans (A.*-cong (A.sym (fromℕ-pt (suc k))) A.refl)
    (A.trans (A.sym (·-pt (fromℕᴿ ℝᴿ ∘ s) r (lift k))) (e {lift k})))
  (XC.1/[1+]-inverse k)

-- The specification's 1/(n+1), at an element.
inv-at : ∀ (n : Γ ⇒ ℕₛ) γ → inv n ⟨$⟩ γ A.≈ XC.1/[1+ lower (n ⟨$⟩ γ) ]
inv-at n γ = inv-pt (proj₁ pi) (proj₂ pi) (lower (n ⟨$⟩ γ))
  where pi = S.positivesInvertible orderedField

inv+inv-at : ∀ (m n : Γ ⇒ ℕₛ) γ →
             (inv m + inv n) ⟨$⟩ γ A.≈ (XC.1/[1+ lower (m ⟨$⟩ γ) ] A.+ XC.1/[1+ lower (n ⟨$⟩ γ) ])
inv+inv-at m n γ =
  A.trans (+-pt (inv m) (inv n) γ) (A.+-cong (inv-at m γ) (inv-at n γ))

------------------------------------------------------------------------
-- Within, pointwise

within⇒ : ∀ {ε a b : Γ ⇒ ℝₛ} → S.Within orderedField ε a b →
          ∀ γ → XC.Within (ε ⟨$⟩ γ) (a ⟨$⟩ γ) (b ⟨$⟩ γ)
within⇒ {Γ} {ε} {a} {b} (S.mkWithin u l) γ = XC.mkWithin
  (A.≤-respˡ-≈ (-pt a b γ) (to (≤⇔ {Γ} {a - b} {ε}) u γ))
  (A.≤-respˡ-≈ (-pt b a γ) (to (≤⇔ {Γ} {b - a} {ε}) l γ))

⇒within : ∀ {ε a b : Γ ⇒ ℝₛ} → (∀ γ → XC.Within (ε ⟨$⟩ γ) (a ⟨$⟩ γ) (b ⟨$⟩ γ)) →
          S.Within orderedField ε a b
⇒within {Γ} {ε} {a} {b} h = S.mkWithin
  (from (≤⇔ {Γ} {a - b} {ε}) λ γ →
     A.≤-respˡ-≈ (A.sym (-pt a b γ)) (XC.Within.upper (h γ)))
  (from (≤⇔ {Γ} {b - a} {ε}) λ γ →
     A.≤-respˡ-≈ (A.sym (-pt b a γ)) (XC.Within.lower (h γ)))

------------------------------------------------------------------------
-- Archimedean

-- The natural number chosen at each point is a map out of the discrete
-- cover, so it need not respect ≈.
natₛ : ∀ (Γ : Obj) → (Setoid.Carrier Γ → ℕ) → discrete Γ ⇒ ℕₛ
natₛ Γ f = record { to = λ γ → lift (f γ) ; cong = λ { ≡.refl → ≡.refl } }

isArchimedean : XA.IsArchimedean → S.IsArchimedean orderedField
isArchimedean arch = record { archimedean = λ {Γ} x → discreteCover Γ ▸ (n Γ x , lt Γ x) }
  where
  open XA.IsArchimedean arch using (archimedean)

  n : ∀ (Γ : Obj) (x : Γ ⇒ ℝₛ) → discrete Γ ⇒ ℕₛ
  n Γ x = natₛ Γ (λ γ → proj₁ (archimedean (x ⟨$⟩ γ)))

  lt : ∀ (Γ : Obj) (x : Γ ⇒ ℝₛ) → x ∘ Cover.cover (discreteCover Γ) < S.⌜_⌝ℕ orderedField (n Γ x)
  lt Γ x = from (<⇔ {discrete Γ} {x ∘ Cover.cover (discreteCover Γ)} {S.⌜_⌝ℕ orderedField (n Γ x)}) λ γ →
    A.<-respʳ-≈ (A.sym (fromℕ-pt (proj₁ (archimedean (x ⟨$⟩ γ))))) (proj₂ (archimedean (x ⟨$⟩ γ)))
