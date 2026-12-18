{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The calculus of uniform o(y - x) and locally Lipschitz functions of two
-- points of [ l , u ] (IsSmall, IsLip of Data.Real.Abstract.Derivative.Base),
-- from which the differentiation rules follow by algebra:
--
--   IsSmall: closed under pointwise ≈, 0, +, - ;
--            k * r for a bounded k (∣ k x y ∣ ≤ fromℕ K);
--            u * v for locally Lipschitz u and v;
--            division: u * r ≈ s with s small and ∣ u ∣ ≥ 1/[1+ K ] gives r small;
--            composition  s (φ x) (φ y)  with s small on [ c , d ] and φ a
--            locally Lipschitz map of [ l , u ] into [ c , d ].
--   IsLip:   closed under ≈, +, -, k * u for bounded k; y - x is Lipschitz;
--            a small function is locally 1-Lipschitz.
--
-- The moduli are explicit: scaling by K + 1 replaces n by n ⊗ K
-- (Data.Real.Abstract.Field.Modulus).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Derivative.Small
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; 0≤fromℕ; 0<fromℕ-suc; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module _ {l u : A} where

  small-≈ : ∀ {r s : A → A → A} → (∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → r x y ≈ s x y) →
            IsSmall l u r → IsSmall l u s
  small-≈ eq S = record
    { ω   = IsSmall.ω S
    ; est = λ n x y x∈ y∈ h → ∣∣≤-resp-≈ (eq x y x∈ y∈) (IsSmall.est S n x y x∈ y∈ h)
    }

  small-0 : IsSmall l u (λ _ _ → 0#)
  small-0 = record { ω = λ _ → 0 ; est = est }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ 0 ] →
          ∣ 0# ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y _ _ _ = ∣∣≤-intro 0≤c (≤-respˡ-≈ (sym -0≈0) 0≤c)
      where
      0≤c : 0# ≤ (1/[1+ n ] * ∣ y - x ∣)
      0≤c = 0≤*0≤ (0≤1/[1+] n) (0≤∣x∣ (y - x))

  small-+ : ∀ {r s : A → A → A} → IsSmall l u r → IsSmall l u s →
            IsSmall l u (λ x y → r x y + s x y)
  small-+ {r} {s} S T = record
    { ω   = λ n → IsSmall.ω S (n ⊗ 1) ℕ.+ IsSmall.ω T (n ⊗ 1)
    ; est = est
    }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] →
          ∣ x - y ∣ ≤ 1/[1+ IsSmall.ω S (n ⊗ 1) ℕ.+ IsSmall.ω T (n ⊗ 1) ] →
          ∣ r x y + s x y ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y x∈ y∈ h = begin
      ∣ r x y + s x y ∣
        ≤⟨ ∣+∣≤ (IsSmall.est S (n ⊗ 1) x y x∈ y∈ (shrink-ˡ (IsSmall.ω S (n ⊗ 1)) (IsSmall.ω T (n ⊗ 1)) h)) (IsSmall.est T (n ⊗ 1) x y x∈ y∈ (shrink-ʳ (IsSmall.ω S (n ⊗ 1)) (IsSmall.ω T (n ⊗ 1)) h)) ⟩
      (1/[1+ n ⊗ 1 ] * ∣ y - x ∣) + (1/[1+ n ⊗ 1 ] * ∣ y - x ∣)
        ≈˘⟨ proj₂ distrib ∣ y - x ∣ (1/[1+ n ⊗ 1 ]) (1/[1+ n ⊗ 1 ]) ⟩
      (1/[1+ n ⊗ 1 ] + 1/[1+ n ⊗ 1 ]) * ∣ y - x ∣
        ≈⟨ *-cong (1/[1+]-half n) refl ⟩
      1/[1+ n ] * ∣ y - x ∣
        ∎

  small-neg : ∀ {r : A → A → A} → IsSmall l u r → IsSmall l u (λ x y → - r x y)
  small-neg S = record
    { ω   = IsSmall.ω S
    ; est = λ n x y x∈ y∈ h →
        ≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (IsSmall.est S n x y x∈ y∈ h)
    }

  small-* : ∀ {k r : A → A → A} K → (∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ k x y ∣ ≤ fromℕ K) →
            IsSmall l u r → IsSmall l u (λ x y → k x y * r x y)
  small-* {k} {r} K bd S = record { ω = λ n → IsSmall.ω S (n ⊗ K) ; est = est }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ IsSmall.ω S (n ⊗ K) ] →
          ∣ k x y * r x y ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y x∈ y∈ h = begin
      ∣ k x y * r x y ∣
        ≤⟨ ∣*∣≤ (bd x y x∈ y∈) (IsSmall.est S (n ⊗ K) x y x∈ y∈ h) ⟩
      fromℕ K * (1/[1+ n ⊗ K ] * ∣ y - x ∣)
        ≤⟨ *-mono-≤-nonneg (0≤*0≤ (0≤1/[1+] (n ⊗ K)) (0≤∣x∣ (y - x))) (fromℕ≤suc K) ⟩
      fromℕ (suc K) * (1/[1+ n ⊗ K ] * ∣ y - x ∣)
        ≈˘⟨ *-assoc (fromℕ (suc K)) (1/[1+ n ⊗ K ]) ∣ y - x ∣ ⟩
      (fromℕ (suc K) * 1/[1+ n ⊗ K ]) * ∣ y - x ∣
        ≈⟨ *-cong (1/[1+]-⊗ n K) refl ⟩
      1/[1+ n ] * ∣ y - x ∣
        ∎

  small-lip : ∀ {K₁ K₂ : ℕ} {r s : A → A → A} → IsLip l u K₁ r → IsLip l u K₂ s →
              IsSmall l u (λ x y → r x y * s x y)
  small-lip {K₁} {K₂} {r} {s} Lr Ls = record
    { ω   = λ n → IsLip.w Lr ℕ.+ (IsLip.w Ls ℕ.+ (n ⊗ (K₁ ℕ.* K₂)))
    ; est = est
    }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] →
          ∣ x - y ∣ ≤ 1/[1+ IsLip.w Lr ℕ.+ (IsLip.w Ls ℕ.+ (n ⊗ (K₁ ℕ.* K₂))) ] →
          ∣ r x y * s x y ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y x∈ y∈ h = begin
      ∣ r x y * s x y ∣
        ≤⟨ ∣*∣≤ (IsLip.est Lr x y x∈ y∈ (shrink-ˡ (IsLip.w Lr) (IsLip.w Ls ℕ.+ (n ⊗ K)) h)) (IsLip.est Ls x y x∈ y∈ (shrink-ˡ (IsLip.w Ls) (n ⊗ K) (shrink-ʳ (IsLip.w Lr) (IsLip.w Ls ℕ.+ (n ⊗ K)) h))) ⟩
      (fromℕ K₁ * D) * (fromℕ K₂ * D)
        ≈⟨ solve 3 (λ a b d → (a :* d) :* (b :* d) := (a :* b) :* (d :* d)) refl (fromℕ K₁) (fromℕ K₂) D ⟩
      (fromℕ K₁ * fromℕ K₂) * (D * D)
        ≈˘⟨ *-cong (fromℕ-* K₁ K₂) refl ⟩
      fromℕ K * (D * D)
        ≤⟨ *-mono-≤ˡ (0≤fromℕ K) (*-mono-≤-nonneg (0≤∣x∣ (y - x)) Dδ) ⟩
      fromℕ K * (δ * D)
        ≤⟨ *-mono-≤-nonneg (0≤*0≤ (0≤1/[1+] (n ⊗ K)) (0≤∣x∣ (y - x))) (fromℕ≤suc K) ⟩
      fromℕ (suc K) * (δ * D)
        ≈˘⟨ *-assoc (fromℕ (suc K)) δ D ⟩
      (fromℕ (suc K) * δ) * D
        ≈⟨ *-cong (1/[1+]-⊗ n K) refl ⟩
      1/[1+ n ] * D
        ∎
      where
      K : ℕ
      K = K₁ ℕ.* K₂

      D δ : A
      D = ∣ y - x ∣
      δ = 1/[1+ n ⊗ K ]

      Dδ : D ≤ δ
      Dδ = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) (shrink-ʳ (IsLip.w Ls) (n ⊗ K) (shrink-ʳ (IsLip.w Lr) (IsLip.w Ls ℕ.+ (n ⊗ K)) h))

  small-div : ∀ {r s v : A → A → A} K → (∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → 1/[1+ K ] ≤ ∣ v x y ∣) →
              (∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → (v x y * r x y) ≈ s x y) →
              IsSmall l u s → IsSmall l u r
  small-div {r} {s} {v} K lb eq S = record { ω = λ n → IsSmall.ω S (n ⊗ K) ; est = est }
    where
    est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ IsSmall.ω S (n ⊗ K) ] →
          ∣ r x y ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
    est n x y x∈ y∈ h = begin
      ∣ r x y ∣
        ≈˘⟨ eqR ⟩
      (1/[1+ K ] * ∣ r x y ∣) * fromℕ (suc K)
        ≤⟨ *-mono-≤-nonneg (<⇒≤ (0<fromℕ-suc K)) key ⟩
      (1/[1+ n ⊗ K ] * ∣ y - x ∣) * fromℕ (suc K)
        ≈⟨ solve 3 (λ e d f → (e :* d) :* f := (f :* e) :* d) refl (1/[1+ n ⊗ K ]) ∣ y - x ∣ (fromℕ (suc K)) ⟩
      (fromℕ (suc K) * 1/[1+ n ⊗ K ]) * ∣ y - x ∣
        ≈⟨ *-cong (1/[1+]-⊗ n K) refl ⟩
      1/[1+ n ] * ∣ y - x ∣
        ∎
      where
      eqR : ((1/[1+ K ] * ∣ r x y ∣) * fromℕ (suc K)) ≈ ∣ r x y ∣
      eqR = trans (solve 3 (λ e r f → (e :* r) :* f := (f :* e) :* r) refl (1/[1+ K ]) ∣ r x y ∣ (fromℕ (suc K)))
                  (trans (*-cong (1/[1+]-inverse K) refl) (*-identityˡ ∣ r x y ∣))

      key : (1/[1+ K ] * ∣ r x y ∣) ≤ (1/[1+ n ⊗ K ] * ∣ y - x ∣)
      key = begin
        1/[1+ K ] * ∣ r x y ∣
          ≤⟨ *-mono-≤-nonneg (0≤∣x∣ (r x y)) (lb x y x∈ y∈) ⟩
        ∣ v x y ∣ * ∣ r x y ∣
          ≈˘⟨ ∣x*y∣≈∣x∣*∣y∣ (v x y) (r x y) ⟩
        ∣ v x y * r x y ∣
          ≈⟨ ∣∣-cong (eq x y x∈ y∈) ⟩
        ∣ s x y ∣
          ≤⟨ IsSmall.est S (n ⊗ K) x y x∈ y∈ h ⟩
        1/[1+ n ⊗ K ] * ∣ y - x ∣
          ∎

  small⇒lip : ∀ {r : A → A → A} → IsSmall l u r → IsLip l u 1 r
  small⇒lip {r} S = record { w = IsSmall.ω S 0 ; est = est }
    where
    est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ IsSmall.ω S 0 ] →
          ∣ r x y ∣ ≤ (fromℕ 1 * ∣ y - x ∣)
    est x y x∈ y∈ h = begin
      ∣ r x y ∣
        ≤⟨ IsSmall.est S 0 x y x∈ y∈ h ⟩
      1/[1+ 0 ] * ∣ y - x ∣
        ≤⟨ *-mono-≤-nonneg (0≤∣x∣ (y - x)) (1/[1+]≤1 0) ⟩
      1# * ∣ y - x ∣
        ≈˘⟨ *-cong (+-identityʳ 1#) refl ⟩
      fromℕ 1 * ∣ y - x ∣
        ∎

  lip-≈ : ∀ {K : ℕ} {r s : A → A → A} → (∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → r x y ≈ s x y) →
          IsLip l u K r → IsLip l u K s
  lip-≈ eq Lr = record
    { w   = IsLip.w Lr
    ; est = λ x y x∈ y∈ h → ∣∣≤-resp-≈ (eq x y x∈ y∈) (IsLip.est Lr x y x∈ y∈ h)
    }

  lip-neg : ∀ {K : ℕ} {r : A → A → A} → IsLip l u K r → IsLip l u K (λ x y → - r x y)
  lip-neg Lr = record
    { w   = IsLip.w Lr
    ; est = λ x y x∈ y∈ h → ≤-respˡ-≈ (sym (∣-x∣≈∣x∣ _)) (IsLip.est Lr x y x∈ y∈ h)
    }

  lip-+ : ∀ {K₁ K₂ : ℕ} {r s : A → A → A} → IsLip l u K₁ r → IsLip l u K₂ s →
          IsLip l u (K₁ ℕ.+ K₂) (λ x y → r x y + s x y)
  lip-+ {K₁} {K₂} {r} {s} Lr Ls = record { w = IsLip.w Lr ℕ.+ IsLip.w Ls ; est = est }
    where
    est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ IsLip.w Lr ℕ.+ IsLip.w Ls ] →
          ∣ r x y + s x y ∣ ≤ (fromℕ (K₁ ℕ.+ K₂) * ∣ y - x ∣)
    est x y x∈ y∈ h = begin
      ∣ r x y + s x y ∣
        ≤⟨ ∣+∣≤ (IsLip.est Lr x y x∈ y∈ (shrink-ˡ (IsLip.w Lr) (IsLip.w Ls) h)) (IsLip.est Ls x y x∈ y∈ (shrink-ʳ (IsLip.w Lr) (IsLip.w Ls) h)) ⟩
      (fromℕ K₁ * ∣ y - x ∣) + (fromℕ K₂ * ∣ y - x ∣)
        ≈˘⟨ proj₂ distrib ∣ y - x ∣ (fromℕ K₁) (fromℕ K₂) ⟩
      (fromℕ K₁ + fromℕ K₂) * ∣ y - x ∣
        ≈˘⟨ *-cong (fromℕ-+ K₁ K₂) refl ⟩
      fromℕ (K₁ ℕ.+ K₂) * ∣ y - x ∣
        ∎

  lip-* : ∀ {K₁ K₂ : ℕ} {k r : A → A → A} → (∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ k x y ∣ ≤ fromℕ K₁) →
          IsLip l u K₂ r → IsLip l u (K₁ ℕ.* K₂) (λ x y → k x y * r x y)
  lip-* {K₁} {K₂} {k} {r} bd Lr = record { w = IsLip.w Lr ; est = est }
    where
    est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ IsLip.w Lr ] →
          ∣ k x y * r x y ∣ ≤ (fromℕ (K₁ ℕ.* K₂) * ∣ y - x ∣)
    est x y x∈ y∈ h = begin
      ∣ k x y * r x y ∣
        ≤⟨ ∣*∣≤ (bd x y x∈ y∈) (IsLip.est Lr x y x∈ y∈ h) ⟩
      fromℕ K₁ * (fromℕ K₂ * ∣ y - x ∣)
        ≈˘⟨ *-assoc (fromℕ K₁) (fromℕ K₂) ∣ y - x ∣ ⟩
      (fromℕ K₁ * fromℕ K₂) * ∣ y - x ∣
        ≈˘⟨ *-cong (fromℕ-* K₁ K₂) refl ⟩
      fromℕ (K₁ ℕ.* K₂) * ∣ y - x ∣
        ∎

  lip-id : IsLip l u 1 (λ x y → y - x)
  lip-id = record { w = 0 ; est = est }
    where
    est : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ 0 ] →
          ∣ y - x ∣ ≤ (fromℕ 1 * ∣ y - x ∣)
    est x y _ _ _ = ≤-respʳ-≈ (sym (trans (*-cong (+-identityʳ 1#) refl) (*-identityˡ ∣ y - x ∣))) ≤-refl

-- Composition: s small on [ c , d ], φ maps [ l , u ] into [ c , d ] and is
-- locally K-Lipschitz.
small-∘ : ∀ {l u c d : A} {s : A → A → A} {φ : A → A} {K : ℕ} →
          (∀ x → x ∈[ l , u ] → φ x ∈[ c , d ]) →
          IsLip l u K (λ x y → φ y - φ x) → IsSmall c d s →
          IsSmall l u (λ x y → s (φ x) (φ y))
small-∘ {l} {u} {c} {d} {s} {φ} {K} maps Lφ S = record
  { ω   = λ n → IsLip.w Lφ ℕ.+ (IsSmall.ω S (n ⊗ K) ⊗ K)
  ; est = est
  }
  where
  est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] →
        ∣ x - y ∣ ≤ 1/[1+ IsLip.w Lφ ℕ.+ (IsSmall.ω S (n ⊗ K) ⊗ K) ] →
        ∣ s (φ x) (φ y) ∣ ≤ (1/[1+ n ] * ∣ y - x ∣)
  est n x y x∈ y∈ h = begin
    ∣ s (φ x) (φ y) ∣
      ≤⟨ IsSmall.est S (n ⊗ K) (φ x) (φ y) (maps x x∈) (maps y y∈) near ⟩
    1/[1+ n ⊗ K ] * ∣ φ y - φ x ∣
      ≤⟨ *-mono-≤ˡ (0≤1/[1+] (n ⊗ K)) lipB ⟩
    1/[1+ n ⊗ K ] * (fromℕ K * ∣ y - x ∣)
      ≤⟨ *-mono-≤ˡ (0≤1/[1+] (n ⊗ K)) (*-mono-≤-nonneg (0≤∣x∣ (y - x)) (fromℕ≤suc K)) ⟩
    1/[1+ n ⊗ K ] * (fromℕ (suc K) * ∣ y - x ∣)
      ≈⟨ solve 3 (λ e f d → e :* (f :* d) := (f :* e) :* d) refl (1/[1+ n ⊗ K ]) (fromℕ (suc K)) ∣ y - x ∣ ⟩
    (fromℕ (suc K) * 1/[1+ n ⊗ K ]) * ∣ y - x ∣
      ≈⟨ *-cong (1/[1+]-⊗ n K) refl ⟩
    1/[1+ n ] * ∣ y - x ∣
      ∎
    where
    lipB : ∣ φ y - φ x ∣ ≤ (fromℕ K * ∣ y - x ∣)
    lipB = IsLip.est Lφ x y x∈ y∈ (shrink-ˡ (IsLip.w Lφ) (IsSmall.ω S (n ⊗ K) ⊗ K) h)

    Dj : ∣ y - x ∣ ≤ 1/[1+ IsSmall.ω S (n ⊗ K) ⊗ K ]
    Dj = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) (shrink-ʳ (IsLip.w Lφ) (IsSmall.ω S (n ⊗ K) ⊗ K) h)

    near : ∣ φ x - φ y ∣ ≤ 1/[1+ IsSmall.ω S (n ⊗ K) ]
    near = begin
      ∣ φ x - φ y ∣
        ≈⟨ ∣x-y∣≈∣y-x∣ (φ x) (φ y) ⟩
      ∣ φ y - φ x ∣
        ≤⟨ lipB ⟩
      fromℕ K * ∣ y - x ∣
        ≤⟨ *-mono-≤-nonneg (0≤∣x∣ (y - x)) (fromℕ≤suc K) ⟩
      fromℕ (suc K) * ∣ y - x ∣
        ≤⟨ *-mono-≤ˡ (<⇒≤ (0<fromℕ-suc K)) Dj ⟩
      fromℕ (suc K) * 1/[1+ IsSmall.ω S (n ⊗ K) ⊗ K ]
        ≈⟨ 1/[1+]-⊗ (IsSmall.ω S (n ⊗ K)) K ⟩
      1/[1+ IsSmall.ω S (n ⊗ K) ]
        ∎
