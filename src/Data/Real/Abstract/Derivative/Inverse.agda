{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The inverse function rule for uniform derivatives (Bishop–Bridges,
-- Constructive Analysis, ch. 2 §6), over an Archimedean ordered Heyting
-- field with a pseudo-ordered lattice.  Let f be strictly increasing
-- (Data.Real.Abstract.Inverse) and differentiable on [ l , u ] with
-- f′ ≥ 1/[1+ K ] there, and let g map [ c , d ] into [ l , u ] with
-- f (g y) ≈ y.  Then g is uniformly continuous (inverse-uc), locally
-- Lipschitz, and differentiable on [ c , d ] with any derivative g′ given
-- by specification
--
--   g′ y * f′ (g y) ≈ 1#        (so g′ = 1 / (f′ ∘ g), as for the quotient rule).
--
-- The remainder of g at y₁ is  - g′ y₁  times the remainder of f at g y₁
-- evaluated at g y₂, so the o(y₂ - y₁) calculus (Derivative.Small) applies:
-- composition with the locally Lipschitz g, and a bounded multiple.
-- The Lipschitz estimate for g:  with D = g y₂ - g y₁ and the error
-- 1/[1+ K ⊗ 1 ] = half the lower bound of f′,
--   ∣ f′ (g y₁) ∣ ∣ D ∣ ≤ ∣ y₂ - y₁ ∣ + half * ∣ D ∣  gives
--   half * ∣ D ∣ ≤ ∣ y₂ - y₁ ∣,   ∣ D ∣ ≤ (2K + 2) ∣ y₂ - y₁ ∣.
-- The corollary f⁻¹-derivative is the case g = Inverse.f⁻¹, c = f l, d = f u.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Derivative.Inverse
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+]; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Small F L
open import Data.Real.Abstract.Derivative.Theorems F L using (∈-mono; div-bound)
open import Data.Real.Abstract.Continuity F L
open import Data.Real.Abstract.Inverse F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  neg-diff : ∀ x y → (- (x - y)) ≈ (y - x)
  neg-diff x y = solve 2 (λ x y → :- (x :- y) := y :- x) refl x y

strictly-increasing-mono : ∀ {l u l′ u′ f} → l′ ≤ l → u ≤ u′ → IsStrictlyIncreasing l′ u′ f →
                           IsStrictlyIncreasing l u f
strictly-increasing-mono l′≤l u≤u′ S = record
  { cong   = IsStrictlyIncreasing.cong S
  ; uc     = record
      { ω   = IsUniformlyContinuous.ω UC
      ; est = λ n x y x∈ y∈ h → IsUniformlyContinuous.est UC n x y (∈-mono l′≤l u≤u′ x∈) (∈-mono l′≤l u≤u′ y∈) h
      }
  ; ν      = IsStrictlyIncreasing.ν S
  ; strict = λ n x y x∈ y∈ h → IsStrictlyIncreasing.strict S n x y (∈-mono l′≤l u≤u′ x∈) (∈-mono l′≤l u≤u′ y∈) h
  }
  where
  UC = IsStrictlyIncreasing.uc S

-- any right inverse of f on [ c , d ] with values in [ l , u ] is uniformly continuous
inverse-uc : IsArchimedean → ∀ {l u c d f g} → IsStrictlyIncreasing l u f →
             (∀ y → y ∈[ c , d ] → g y ∈[ l , u ]) → (∀ y → y ∈[ c , d ] → f (g y) ≈ y) →
             IsUniformlyContinuous c d g
inverse-uc arch {l} {u} {c} {d} {f} {g} S gmaps ginv = record { ω = λ n → ν n ⊗ 2 ; est = est }
  where
  open IsStrictlyIncreasing S using (ν)

  val : ∀ ya yb → ya ∈[ c , d ] → yb ∈[ c , d ] → (f (g ya) - f (g yb)) ≈ (ya - yb)
  val ya yb ya∈ yb∈ = +-cong (ginv ya ya∈) (-‿cong (ginv yb yb∈))

  est : ∀ n y₁ y₂ → y₁ ∈[ c , d ] → y₂ ∈[ c , d ] → ∣ y₁ - y₂ ∣ ≤ 1/[1+ ν n ⊗ 2 ] →
        ∣ g y₁ - g y₂ ∣ ≤ 1/[1+ n ]
  est n y₁ y₂ y₁∈ y₂∈ h = ∣∣≤-intro up (≤-respˡ-≈ (sym (neg-diff (g y₁) (g y₂))) dn)
    where
    gg : A
    gg = 1/[1+ ν n ⊗ 2 ]

    0≤gg : 0# ≤ gg
    0≤gg = <⇒≤ (0<1/[1+] (ν n ⊗ 2))

    up : (g y₁ - g y₂) ≤ 1/[1+ n ]
    up = separate arch S n (gmaps y₁ y₁∈) (gmaps y₂ y₂∈)
           (≤-respˡ-≈ (sym (val y₁ y₂ y₁∈ y₂∈)) (≤-trans {y₁ - y₂} {gg} {gg + gg} (∣∣≤-lower h) (≤-addʳ 0≤gg)))

    dn : (g y₂ - g y₁) ≤ 1/[1+ n ]
    dn = separate arch S n (gmaps y₂ y₂∈) (gmaps y₁ y₁∈)
           (≤-respˡ-≈ (sym (trans (val y₂ y₁ y₂∈ y₁∈) (sym (neg-diff y₁ y₂))))
              (≤-trans { - (y₁ - y₂)} {gg} {gg + gg} (∣∣≤-upper h) (≤-addʳ 0≤gg)))

inverse-derivative : IsArchimedean → ∀ {l u c d f f′ g g′} → IsStrictlyIncreasing l u f →
                     IsDerivative l u f f′ → ∀ K → (∀ x → x ∈[ l , u ] → 1/[1+ K ] ≤ f′ x) →
                     (∀ y → y ∈[ c , d ] → g y ∈[ l , u ]) → (∀ y → y ∈[ c , d ] → f (g y) ≈ y) →
                     (∀ y → y ∈[ c , d ] → (g′ y * f′ (g y)) ≈ 1#) →
                     IsDerivative c d g g′
inverse-derivative arch {l} {u} {c} {d} {f} {f′} {g} {g′} S D K lb gmaps ginv g′spec =
  small⇒derivative (small-≈ eq (small-* {k = λ y₁ _ → - g′ y₁} (suc K) (λ y₁ _ y₁∈ _ → bdG y₁ y₁∈) S₂))
  where
  open IsDerivative D renaming (ω to ωD; est to estD)

  UCg : IsUniformlyContinuous c d g
  UCg = inverse-uc arch S gmaps ginv

  K′ n₀ w : ℕ
  K′ = suc (K ⊗ 1)
  n₀ = ωD (K ⊗ 1)
  w  = IsUniformlyContinuous.ω UCg n₀

  c₁ c₂ : A
  c₁ = 1/[1+ K ]
  c₂ = 1/[1+ K ⊗ 1 ]

  0≤c₂ : 0# ≤ c₂
  0≤c₂ = <⇒≤ (0<1/[1+] (K ⊗ 1))

  -- the Lipschitz estimate of g
  lip-est : ∀ y₁ y₂ → y₁ ∈[ c , d ] → y₂ ∈[ c , d ] → ∣ y₁ - y₂ ∣ ≤ 1/[1+ w ] →
            ∣ g y₂ - g y₁ ∣ ≤ (fromℕ K′ * ∣ y₂ - y₁ ∣)
  lip-est y₁ y₂ y₁∈ y₂∈ h = final
    where
    x₁∈ : g y₁ ∈[ l , u ]
    x₁∈ = gmaps y₁ y₁∈

    x₂∈ : g y₂ ∈[ l , u ]
    x₂∈ = gmaps y₂ y₂∈

    near : ∣ g y₁ - g y₂ ∣ ≤ 1/[1+ n₀ ]
    near = IsUniformlyContinuous.est UCg n₀ y₁ y₂ y₁∈ y₂∈ h

    Δ Dd Fv : A
    Δ  = y₂ - y₁
    Dd = g y₂ - g y₁
    Fv = f′ (g y₁)

    E : ∣ (f (g y₂) - f (g y₁)) - (Fv * Dd) ∣ ≤ (c₂ * ∣ Dd ∣)
    E = estD (K ⊗ 1) (g y₁) (g y₂) x₁∈ x₂∈ near

    E′ : ∣ Δ - (Fv * Dd) ∣ ≤ (c₂ * ∣ Dd ∣)
    E′ = ∣∣≤-resp-≈ (+-cong (+-cong (ginv y₂ y₂∈) (-‿cong (ginv y₁ y₁∈))) refl) E

    FD≤ : ∣ Fv * Dd ∣ ≤ (∣ Δ ∣ + (c₂ * ∣ Dd ∣))
    FD≤ = ∣∣≤-resp-≈ (solve 2 (λ Δ FD → Δ :- (Δ :- FD) := FD) refl Δ (Fv * Dd))
            (∣-∣≤ {Δ} {Δ - (Fv * Dd)} {∣ Δ ∣} {c₂ * ∣ Dd ∣} ≤-refl E′)

    lower : (c₁ * ∣ Dd ∣) ≤ ∣ Fv * Dd ∣
    lower = ≤-respʳ-≈ (sym (∣x*y∣≈∣x∣*∣y∣ Fv Dd))
              (*-mono-≤-nonneg (0≤∣x∣ Dd) (≤-trans {c₁} {Fv} {∣ Fv ∣} (lb (g y₁) x₁∈) (x≤∣x∣ Fv)))

    split : (c₁ * ∣ Dd ∣) ≈ ((c₂ * ∣ Dd ∣) + (c₂ * ∣ Dd ∣))
    split = trans (*-cong (sym (1/[1+]-half K)) refl) (proj₂ distrib ∣ Dd ∣ c₂ c₂)

    half : (c₂ * ∣ Dd ∣) ≤ ∣ Δ ∣
    half = +-reflects-≤ {c₂ * ∣ Dd ∣} {∣ Δ ∣} (c₂ * ∣ Dd ∣)
             (≤-respˡ-≈ split (≤-trans {c₁ * ∣ Dd ∣} {∣ Fv * Dd ∣} {∣ Δ ∣ + (c₂ * ∣ Dd ∣)} lower FD≤))

    final : ∣ Dd ∣ ≤ (fromℕ K′ * ∣ Δ ∣)
    final = ≤-trans {∣ Dd ∣} {fromℕ K′ * (c₂ * ∣ Dd ∣)} {fromℕ K′ * ∣ Δ ∣}
              (≤-reflexive (sym (trans (sym (*-assoc (fromℕ K′) c₂ ∣ Dd ∣))
                                       (trans (*-cong (1/[1+]-inverse (K ⊗ 1)) refl) (*-identityˡ ∣ Dd ∣)))))
              (*-mono-≤ˡ (0≤fromℕ K′) half)

  lipg : IsLip c d K′ (λ y₁ y₂ → g y₂ - g y₁)
  lipg = record { w = w ; est = lip-est }

  S₂ : IsSmall c d (λ y₁ y₂ → remainder f f′ (g y₁) (g y₂))
  S₂ = small-∘ {s = remainder f f′} g {K = K′} gmaps lipg (derivative⇒small D)

  -- ∣ g′ y ∣ ≤ K + 1 : g′ y * f′ (g y) = 1 and f′ (g y) ≥ 1/[1+ K ]
  bdG : ∀ y → y ∈[ c , d ] → ∣ - g′ y ∣ ≤ fromℕ (suc K)
  bdG y y∈ = ≤-respˡ-≈ (sym (∣-x∣≈∣x∣ (g′ y)))
               (≤-respʳ-≈ (*-identityʳ (fromℕ (suc K)))
                 (div-bound {∣ g′ y ∣} {∣ f′ (g y) ∣} {1#} {K} (0≤∣x∣ (g′ y))
                   (≤-trans {c₁} {f′ (g y)} {∣ f′ (g y) ∣} (lb (g y) (gmaps y y∈)) (x≤∣x∣ (f′ (g y))))
                   (≤-trans {∣ g′ y ∣ * ∣ f′ (g y) ∣} {∣ 1# ∣} {1#}
                      (≤-reflexive (trans (sym (∣x*y∣≈∣x∣*∣y∣ (g′ y) (f′ (g y)))) (∣∣-cong (g′spec y y∈))))
                      (∣∣≤-nonneg (<⇒≤ 0<1)))))

  eq : ∀ y₁ y₂ → y₁ ∈[ c , d ] → y₂ ∈[ c , d ] →
       ((- g′ y₁) * remainder f f′ (g y₁) (g y₂)) ≈ remainder g g′ y₁ y₂
  eq y₁ y₂ y₁∈ y₂∈ =
    trans (*-cong refl (+-cong (+-cong (ginv y₂ y₂∈) (-‿cong (ginv y₁ y₁∈))) refl))
      (trans (solve 5 (λ G Fv D Y₂ Y₁ → (:- G) :* ((Y₂ :- Y₁) :- Fv :* D) := ((G :* Fv) :* D) :- G :* (Y₂ :- Y₁))
                refl (g′ y₁) (f′ (g y₁)) (g y₂ - g y₁) y₂ y₁)
        (+-cong (trans (*-cong (g′spec y₁ y₁∈) refl) (*-identityˡ (g y₂ - g y₁))) refl))

module _ {l u : A} {f f′ : A → A} (arch : IsArchimedean) (C : IsCauchyComplete)
         (l≤u : l ≤ u) (S : IsStrictlyIncreasing l u f) where

  open Inverse arch C l≤u S using (f⁻¹; f⁻¹-∈; f∘f⁻¹)

  f⁻¹-derivative : IsDerivative l u f f′ → ∀ K → (∀ x → x ∈[ l , u ] → 1/[1+ K ] ≤ f′ x) →
                   ∀ g′ → (∀ y → y ∈[ f l , f u ] → (g′ y * f′ (f⁻¹ y)) ≈ 1#) →
                   IsDerivative (f l) (f u) f⁻¹ g′
  f⁻¹-derivative D K lb g′ spec =
    inverse-derivative arch S D K lb (λ y _ → f⁻¹-∈ y)
      (λ y y∈ → f∘f⁻¹ (_∈[_,_].lo y∈) (_∈[_,_].hi y∈)) spec
