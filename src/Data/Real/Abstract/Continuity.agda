{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Uniform continuity on a compact interval [ l , u ] in modulus form
-- (Bishop–Bridges, Constructive Analysis, ch. 2 §4), over an ordered
-- Heyting field with a pseudo-ordered lattice (for ∣ x ∣ = x ⊔ - x):
--
--   IsUniformlyContinuous l u f   with modulus ω : ℕ → ℕ and, for all
--       n and x y ∈ [ l , u ],
--       ∣ x - y ∣ ≤ 1/[1+ ω n ]  →  ∣ f x - f y ∣ ≤ 1/[1+ n ]
--
-- Like IsDerivative it is a definition over the field, not a structure,
-- and says nothing about f off [ l , u ].  A locally Lipschitz function
-- (IsLip of Data.Real.Abstract.Derivative.Base), in particular a
-- function with a bounded derivative (derivative⇒lip), is uniformly
-- continuous (lip⇒uc).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Continuity
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (_⊗_; 1/[1+]-⊗; shrink-ˡ; shrink-ʳ)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈; IsLip)

record IsUniformlyContinuous (l u : A) (f : A → A) : Set (a ⊔ˡ ℓ₃) where
  field
    ω   : ℕ → ℕ
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ ω n ] →
          ∣ f x - f y ∣ ≤ 1/[1+ n ]

-- A locally (K + 1)-Lipschitz function is uniformly continuous, with the
-- modulus  ω n = w + n ⊗ K.
lip⇒uc : ∀ {l u f} K → IsLip l u (suc K) (λ x y → f y - f x) → IsUniformlyContinuous l u f
lip⇒uc {l} {u} {f} K Lp = record { ω = ω′ ; est = est }
  where
  open IsLip Lp using (w)

  ω′ : ℕ → ℕ
  ω′ n = w ℕ.+ (n ⊗ K)

  est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ ω′ n ] → ∣ f x - f y ∣ ≤ 1/[1+ n ]
  est n x y x∈ y∈ h = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (f y) (f x)) (≤-trans {∣ f y - f x ∣} {fromℕ (suc K) * ∣ y - x ∣} {1/[1+ n ]} lip fin)
    where
    h₁ : ∣ x - y ∣ ≤ 1/[1+ w ]
    h₁ = shrink-ˡ w (n ⊗ K) h

    h₂ : ∣ y - x ∣ ≤ 1/[1+ n ⊗ K ]
    h₂ = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) (shrink-ʳ w (n ⊗ K) h)

    lip : ∣ f y - f x ∣ ≤ (fromℕ (suc K) * ∣ y - x ∣)
    lip = IsLip.est Lp x y x∈ y∈ h₁

    fin : (fromℕ (suc K) * ∣ y - x ∣) ≤ 1/[1+ n ]
    fin = ≤-respʳ-≈ (1/[1+]-⊗ n K) (*-mono-≤ˡ (0≤fromℕ (suc K)) h₂)
