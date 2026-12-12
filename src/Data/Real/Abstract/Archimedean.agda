{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Archimedean property of an ordered Heyting field, and the
-- embedding of ℕ that it needs: fromℕ n = n × 1# (stdlib's repeated
-- addition, Algebra.Definitions.RawSemiring), so that ℕ is the only
-- number type involved and no ℚ is.
--
--   IsArchimedean   ∀ x → Σ[ n ∈ ℕ ] x < fromℕ n
--
-- (Troelstra–van Dalen, Constructivism in Mathematics I, §5.2;
-- Bridges–Vîță, Techniques of Constructive Analysis, §2.1; HoTT book,
-- Def. 11.2.1 and §11.2.)  As in Data.Real.Abstract.Exp.Structures the
-- field is a parameter; here a module parameter, so that fromℕ and its
-- laws, which need only the field, sit beside the record.  Externally
-- fromℕ takes the field as its first argument, like IsArchimedean.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)

module Data.Real.Abstract.Archimedean
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_) where

open import Level using (_⊔_)
open import Algebra.Bundles using (RawSemiring)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product.Base using (Σ-syntax)
import Algebra.Definitions.RawSemiring as RawSemiringDefs

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F

private
  rawSemiring : RawSemiring a ℓ
  rawSemiring = record
    { Carrier = A ; _≈_ = _≈_ ; _+_ = _+_ ; _*_ = _*_ ; 0# = 0# ; 1# = 1# }

  open RawSemiringDefs rawSemiring using (_×_)

-- n · 1#, by n-fold addition: fromℕ (suc n) = 1# + fromℕ n.
fromℕ : ℕ → A
fromℕ n = n × 1#

fromℕ-zero : fromℕ 0 ≈ 0#
fromℕ-zero = refl

fromℕ-suc : ∀ n → fromℕ (suc n) ≈ (1# + fromℕ n)
fromℕ-suc n = refl

0≤fromℕ : ∀ n → 0# ≤ fromℕ n
0≤fromℕ zero    = ≤-refl
0≤fromℕ (suc n) = 0≤+0≤ (<⇒≤ 0<1) (0≤fromℕ n)

0<fromℕ-suc : ∀ n → 0# < fromℕ (suc n)
0<fromℕ-suc zero    = <-respʳ-≈ (sym (+-identityʳ 1#)) 0<1
0<fromℕ-suc (suc n) = 0<+0< 0<1 (0<fromℕ-suc n)

fromℕ-mono-≤ : ∀ {m n} → m ℕ.≤ n → fromℕ m ≤ fromℕ n
fromℕ-mono-≤ {n = n} z≤n       = 0≤fromℕ n
fromℕ-mono-≤ (s≤s m≤n)         = +-mono-≤ˡ 1# (fromℕ-mono-≤ m≤n)

fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≈ (fromℕ m + fromℕ n)
fromℕ-+ zero    n = sym (+-identityˡ (fromℕ n))
fromℕ-+ (suc m) n = trans (+-cong refl (fromℕ-+ m n)) (sym (+-assoc 1# (fromℕ m) (fromℕ n)))

record IsArchimedean : Set (a ⊔ ℓ₃) where
  field
    archimedean : ∀ x → Σ[ n ∈ ℕ ] x < fromℕ n
