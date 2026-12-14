{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Power series, step 1 (PLAN.md M18a).
-- A total sum operator on absolutely summable series, with its algebra.
--
--   Σ∞ S      the chosen sum of  f  given  S : IsAbsSummable f
--             (sum-exists applied to  C : IsCauchyComplete)
--
-- so that statements about sums no longer carry "let l be the sum" and a
-- Converges-unique call.  Σ∞ S depends on S only up to ≈ (Σ∞-cong).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.PowerSeries.Sum
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; ⌈_/2⌉)
import Relation.Binary.PropositionalEquality.Core as ≡
import Data.Nat.Properties as ℕP
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Bundles using (Poset)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (IsCauchyComplete; 1/[1+_])
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]-half; _⊗_; 1/[1+]-⊗; bound-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣; ∣x+y∣≤∣x∣+∣y∣; ∣x*y∣≈∣x∣*∣y∣; x≤∣x∣; ∣∣≤-intro; -0≈0; ∣∣≤-resp-≈)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; abs; Σ-cong; Σ-*ˡ; Σ-abs-mono; Σ-split)
open import Data.Real.Abstract.Field.Abs F L using (∣-x∣≈∣x∣)
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Series.Convergence F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

module Sums (arch : IsArchimedean) (C : IsCauchyComplete) where

  Σ∞ : ∀ {f} → IsAbsSummable f → A
  Σ∞ S = proj₁ (sum-exists S C)

  Σ∞-conv : ∀ {f} (S : IsAbsSummable f) → Converges f (Σ∞ S)
  Σ∞-conv S = proj₂ (sum-exists S C)

  -- the sum is whatever the series converges to
  Σ∞-≈ : ∀ {f l} (S : IsAbsSummable f) → Converges f l → Σ∞ S ≈ l
  Σ∞-≈ S c = Converges-unique arch (Σ∞-conv S) c

  -- independent of the summability witness and of f up to pointwise ≈
  Σ∞-cong : ∀ {f g} (S : IsAbsSummable f) (T : IsAbsSummable g) →
            (∀ i → f i ≈ g i) → Σ∞ S ≈ Σ∞ T
  Σ∞-cong S T h = Σ∞-≈ S (Converges-resp-≈ (λ i → sym (h i)) refl (Σ∞-conv T))

  -- summability is closed under the operations (the witnesses)
  summable-+     : ∀ {f g} → IsAbsSummable f → IsAbsSummable g → IsAbsSummable (λ i → f i + g i)
  summable-+ {f} {g} S U = record
    { M = M ; T = T ; N = N ; M≤N = M≤N ; T-anti = T-anti ; T-small = T-small ; tail = tail }
    where
    module Sf = IsAbsSummable S
    module Sg = IsAbsSummable U
    M : ℕ
    M = Sf.M ℕ.⊔ Sg.M
    Mf≤ : ∀ {m} → M ℕ.≤ m → Sf.M ℕ.≤ m
    Mf≤ M≤m = ℕP.≤-trans (ℕP.m≤m⊔n _ _) M≤m
    Mg≤ : ∀ {m} → M ℕ.≤ m → Sg.M ℕ.≤ m
    Mg≤ M≤m = ℕP.≤-trans (ℕP.m≤n⊔m _ _) M≤m
    T : ℕ → A
    T m = Sf.T m + Sg.T m
    N : ℕ → ℕ
    N k = Sf.N (k ⊗ 1) ℕ.⊔ Sg.N (k ⊗ 1)
    M≤N : ∀ k → M ℕ.≤ N k
    M≤N k = ℕP.⊔-mono-≤ (Sf.M≤N (k ⊗ 1)) (Sg.M≤N (k ⊗ 1))
    T-anti : ∀ {m n} → M ℕ.≤ m → m ℕ.≤ n → T n ≤ T m
    T-anti M≤m m≤n = +-mono-≤-≤ (Sf.T-anti (Mf≤ M≤m) m≤n) (Sg.T-anti (Mg≤ M≤m) m≤n)
    T-small : ∀ k → T (N k) ≤ 1/[1+ k ]
    T-small k = ≤-respʳ-≈ (1/[1+]-half k) (+-mono-≤-≤
      (≤-trans {Sf.T (N k)} {Sf.T (Sf.N (k ⊗ 1))} {1/[1+ k ⊗ 1 ]}
         (Sf.T-anti (Sf.M≤N (k ⊗ 1)) (ℕP.m≤m⊔n _ _)) (Sf.T-small (k ⊗ 1)))
      (≤-trans {Sg.T (N k)} {Sg.T (Sg.N (k ⊗ 1))} {1/[1+ k ⊗ 1 ]}
         (Sg.T-anti (Sg.M≤N (k ⊗ 1)) (ℕP.m≤n⊔m _ _)) (Sg.T-small (k ⊗ 1))))

    x-x : ∀ x → (x - x) ≈ 0#
    x-x x = solve 1 (λ x → x :- x := con (+ 0)) refl x

    cmp : ∀ {m p} → m ℕ.≤′ p →
          ((Σ[< p ] abs (λ i → f i + g i)) - (Σ[< m ] abs (λ i → f i + g i)))
            ≤ (((Σ[< p ] abs f) - (Σ[< m ] abs f)) + ((Σ[< p ] abs g) - (Σ[< m ] abs g)))
    cmp {m} ℕ.≤′-refl = ≤-respˡ-≈ (sym (x-x _)) (≤-respʳ-≈ (sym (trans (+-cong (x-x _) (x-x _)) (+-identityˡ 0#))) ≤-refl)
    cmp {m} {suc p} (ℕ.≤′-step lt) = begin
      ((Σ[< p ] abs (λ i → f i + g i)) + ∣ f p + g p ∣) - (Σ[< m ] abs (λ i → f i + g i))
        ≈⟨ solve 3 (λ S Sm x → (S :+ x) :- Sm := (S :- Sm) :+ x) refl (Σ[< p ] abs (λ i → f i + g i)) (Σ[< m ] abs (λ i → f i + g i)) ∣ f p + g p ∣ ⟩
      ((Σ[< p ] abs (λ i → f i + g i)) - (Σ[< m ] abs (λ i → f i + g i))) + ∣ f p + g p ∣
        ≤⟨ +-mono-≤-≤ (cmp lt) (∣x+y∣≤∣x∣+∣y∣ (f p) (g p)) ⟩
      (((Σ[< p ] abs f) - (Σ[< m ] abs f)) + ((Σ[< p ] abs g) - (Σ[< m ] abs g))) + (∣ f p ∣ + ∣ g p ∣)
        ≈⟨ solve 6 (λ a b c d x y → (a :- b) :+ (c :- d) :+ (x :+ y) := ((a :+ x) :- b) :+ ((c :+ y) :- d)) refl
             (Σ[< p ] abs f) (Σ[< m ] abs f) (Σ[< p ] abs g) (Σ[< m ] abs g) ∣ f p ∣ ∣ g p ∣ ⟩
      (((Σ[< p ] abs f) + ∣ f p ∣) - (Σ[< m ] abs f)) + (((Σ[< p ] abs g) + ∣ g p ∣) - (Σ[< m ] abs g))
        ∎

    tail : ∀ {m p} → M ℕ.≤ m → m ℕ.≤ p →
           ((Σ[< p ] abs (λ i → f i + g i)) - (Σ[< m ] abs (λ i → f i + g i))) ≤ T m
    tail M≤m m≤p = ≤-trans (cmp (ℕP.≤⇒≤′ m≤p)) (+-mono-≤-≤ (Sf.tail (Mf≤ M≤m) m≤p) (Sg.tail (Mg≤ M≤m) m≤p))
  summable-scale : ∀ {f} (c : A) → IsAbsSummable f → IsAbsSummable (λ i → c * f i)
  summable-scale {f} c S = record
    { M = Sf.M ; T = T ; N = N ; M≤N = λ k → Sf.M≤N (k ⊗ q) ; T-anti = T-anti ; T-small = T-small ; tail = tail }
    where
    module Sf = IsAbsSummable S
    q : ℕ
    q = proj₁ (bound-ℕ arch ∣ c ∣)
    Q : A
    Q = fromℕ (suc q)
    c≤ : ∣ c ∣ ≤ Q
    c≤ = ≤-trans {∣ c ∣} {fromℕ q} {Q} (proj₂ (bound-ℕ arch ∣ c ∣)) (fromℕ≤suc q)
    0≤Q : 0# ≤ Q
    0≤Q = 0≤fromℕ (suc q)
    T : ℕ → A
    T m = Sf.T m * Q
    N : ℕ → ℕ
    N k = Sf.N (k ⊗ q)

    T-anti : ∀ {m n} → Sf.M ℕ.≤ m → m ℕ.≤ n → T n ≤ T m
    T-anti M≤m m≤n = *-mono-≤-nonneg {Sf.T _} {Sf.T _} {Q} 0≤Q (Sf.T-anti M≤m m≤n)

    T-small : ∀ k → T (N k) ≤ 1/[1+ k ]
    T-small k = begin
      Sf.T (Sf.N (k ⊗ q)) * Q
        ≤⟨ *-mono-≤-nonneg {Sf.T _} {1/[1+ k ⊗ q ]} {Q} 0≤Q (Sf.T-small (k ⊗ q)) ⟩
      1/[1+ k ⊗ q ] * Q
        ≈⟨ *-comm _ _ ⟩
      Q * 1/[1+ k ⊗ q ]
        ≈⟨ 1/[1+]-⊗ k q ⟩
      1/[1+ k ]
        ∎

    x-x : ∀ x → (x - x) ≈ 0#
    x-x x = solve 1 (λ x → x :- x := con (+ 0)) refl x

    sa : ℕ → A
    sa n = Σ[< n ] abs f

    E : ∀ n → (Σ[< n ] abs (λ i → c * f i)) ≈ (∣ c ∣ * sa n)
    E n = trans (Σ-cong n (λ i → ∣x*y∣≈∣x∣*∣y∣ c (f i))) (Σ-*ˡ ∣ c ∣ (abs f) n)

    tail : ∀ {m p} → Sf.M ℕ.≤ m → m ℕ.≤ p →
           ((Σ[< p ] abs (λ i → c * f i)) - (Σ[< m ] abs (λ i → c * f i))) ≤ T m
    tail {m} {p} M≤m m≤p = begin
      (Σ[< p ] abs (λ i → c * f i)) - (Σ[< m ] abs (λ i → c * f i))
        ≈⟨ +-cong (E p) (-‿cong (E m)) ⟩
      (∣ c ∣ * sa p) - (∣ c ∣ * sa m)
        ≈⟨ solve 3 (λ x y z → x :* y :- x :* z := x :* (y :- z)) refl ∣ c ∣ (sa p) (sa m) ⟩
      ∣ c ∣ * (sa p - sa m)
        ≤⟨ *-mono-≤-nonneg {∣ c ∣} {Q} {sa p - sa m} 0≤D c≤ ⟩
      Q * (sa p - sa m)
        ≈⟨ *-comm Q _ ⟩
      (sa p - sa m) * Q
        ≤⟨ *-mono-≤-nonneg {sa p - sa m} {Sf.T m} {Q} 0≤Q (Sf.tail M≤m m≤p) ⟩
      Sf.T m * Q
        ∎
      where
      0≤D : 0# ≤ (sa p - sa m)
      0≤D = ≤-respˡ-≈ (x-x (sa m)) (+-mono-≤-≤ (Σ-abs-mono f m≤p) (≤-refl { - sa m }))

  summable-neg   : ∀ {f} → IsAbsSummable f → IsAbsSummable (λ i → - f i)
  summable-neg {f} S = record
    { M = M ; T = T ; N = N ; M≤N = M≤N ; T-anti = T-anti ; T-small = T-small
    ; tail = λ {m} {p} M≤m m≤p →
        ≤-respˡ-≈ (+-cong (Σ-cong p (λ i → sym (∣-x∣≈∣x∣ (f i)))) (-‿cong (Σ-cong m (λ i → sym (∣-x∣≈∣x∣ (f i))))))
                  (tail M≤m m≤p)
    }
    where open IsAbsSummable S

  -- the algebra of sums
  Σ∞-+     : ∀ {f g} (S : IsAbsSummable f) (T : IsAbsSummable g) →
             Σ∞ (summable-+ S T) ≈ (Σ∞ S + Σ∞ T)
  Σ∞-+ S T = Σ∞-≈ (summable-+ S T) (Converges-+ (Σ∞-conv S) (Σ∞-conv T))
  Σ∞-scale : ∀ {f} (c : A) (S : IsAbsSummable f) → Σ∞ (summable-scale c S) ≈ (c * Σ∞ S)
  Σ∞-scale c S = Σ∞-≈ (summable-scale c S) (Converges-*ˡ arch c (Σ∞-conv S))
  Σ∞-neg   : ∀ {f} (S : IsAbsSummable f) → Σ∞ (summable-neg S) ≈ (- Σ∞ S)
  Σ∞-neg S = Σ∞-≈ (summable-neg S) (Converges-neg (Σ∞-conv S))

  -- reindexing:  the series with zeros interleaved has the same sum
  interleave : (ℕ → A) → ℕ → A          -- g (2k) = f k, g (2k+1) = 0
  interleave f zero          = f 0
  interleave f (suc zero)    = 0#
  interleave f (suc (suc n)) = interleave (λ i → f (suc i)) n

  -- partial sums of the interleaved series
  interleave-sum : ∀ f n → (Σ[< n ] interleave f) ≈ (Σ[< ⌈ n /2⌉ ] f)
  interleave-sum f zero          = refl
  interleave-sum f (suc zero)    = refl
  interleave-sum f (suc (suc n)) =
    trans (Σ-split (interleave f) 2 n)
      (trans (+-cong (+-identityʳ (0# + f 0)) (interleave-sum (λ i → f (suc i)) n))
             (sym (Σ-split f 1 ⌈ n /2⌉)))

  ∣0∣≈0 : ∣ 0# ∣ ≈ 0#
  ∣0∣≈0 = ≤-antisym (∣∣≤-intro (≤-refl {0#}) (≤-respˡ-≈ (sym -0≈0) (≤-refl {0#}))) (x≤∣x∣ 0#)

  interleave-abs : ∀ f n → ∣ interleave f n ∣ ≈ interleave (abs f) n
  interleave-abs f zero          = refl
  interleave-abs f (suc zero)    = ∣0∣≈0
  interleave-abs f (suc (suc n)) = interleave-abs (λ i → f (suc i)) n

  -- K + K ≤ n  gives  K ≤ ⌈ n /2⌉
  half-ge : ∀ K n → (K ℕ.+ K) ℕ.≤ n → K ℕ.≤ ⌈ n /2⌉
  half-ge K n h = ℕP.≮⇒≥ λ c<K → ℕP.<⇒≱ (cc<KK c<K) (ℕP.≤-trans h n≤cc)
    where
    c : ℕ
    c = ⌈ n /2⌉
    n≤cc : n ℕ.≤ (c ℕ.+ c)
    n≤cc = ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (ℕP.⌊n/2⌋+⌈n/2⌉≡n n))) (ℕP.+-monoˡ-≤ c (ℕP.⌊n/2⌋≤⌈n/2⌉ n))
    cc<KK : c ℕ.< K → (c ℕ.+ c) ℕ.< (K ℕ.+ K)
    cc<KK c<K = ℕP.<-≤-trans (ℕP.+-mono-<-≤ c<K (ℕP.≤-refl {c})) (ℕP.+-monoʳ-≤ K (ℕP.<⇒≤ c<K))

  summable-interleave : ∀ {f} → IsAbsSummable f → IsAbsSummable (interleave f)
  summable-interleave {f} S = record
    { M = M ; T = T ; N = N ; M≤N = M≤N ; T-anti = T-anti ; T-small = T-small ; tail = tail }
    where
    module Sf = IsAbsSummable S
    M : ℕ
    M = Sf.M ℕ.+ Sf.M
    T : ℕ → A
    T m = Sf.T ⌈ m /2⌉
    N : ℕ → ℕ
    N k = Sf.N k ℕ.+ Sf.N k
    M≤N : ∀ k → M ℕ.≤ N k
    M≤N k = ℕP.+-mono-≤ (Sf.M≤N k) (Sf.M≤N k)
    M≤half : ∀ {m} → M ℕ.≤ m → Sf.M ℕ.≤ ⌈ m /2⌉
    M≤half {m} M≤m = half-ge Sf.M m M≤m
    T-anti : ∀ {m n} → M ℕ.≤ m → m ℕ.≤ n → T n ≤ T m
    T-anti M≤m m≤n = Sf.T-anti (M≤half M≤m) (ℕP.⌈n/2⌉-mono m≤n)
    T-small : ∀ k → T (N k) ≤ 1/[1+ k ]
    T-small k = ≤-trans {T (N k)} {Sf.T (Sf.N k)} {1/[1+ k ]}
      (Sf.T-anti (Sf.M≤N k) (half-ge (Sf.N k) (N k) ℕP.≤-refl)) (Sf.T-small k)
    sums : ∀ n → (Σ[< n ] abs (interleave f)) ≈ (Σ[< ⌈ n /2⌉ ] abs f)
    sums n = trans (Σ-cong n (interleave-abs f)) (interleave-sum (abs f) n)
    tail : ∀ {m p} → M ℕ.≤ m → m ℕ.≤ p →
           ((Σ[< p ] abs (interleave f)) - (Σ[< m ] abs (interleave f))) ≤ T m
    tail {m} {p} M≤m m≤p =
      ≤-respˡ-≈ (sym (+-cong (sums p) (-‿cong (sums m)))) (Sf.tail (M≤half M≤m) (ℕP.⌈n/2⌉-mono m≤p))

  -- convergence is preserved
  Converges-interleave : ∀ {f l} → Converges f l → Converges (interleave f) l
  Converges-interleave {f} {l} C k = (proj₁ (C k) ℕ.+ proj₁ (C k)) , λ n K≤n →
    ∣∣≤-resp-≈ (+-cong (sym (interleave-sum f n)) refl) (proj₂ (C k) ⌈ n /2⌉ (half-ge (proj₁ (C k)) n K≤n))

  Σ∞-interleave : ∀ {f} (S : IsAbsSummable f) → Σ∞ (summable-interleave S) ≈ Σ∞ S
  Σ∞-interleave S = Σ∞-≈ (summable-interleave S) (Converges-interleave (Σ∞-conv S))
