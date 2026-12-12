{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The approximate intermediate value theorem by bisection
-- (Bishop–Bridges, Constructive Analysis, ch. 2 §4, 2.4.8 in its
-- approximate form), over an Archimedean ordered Heyting field with a
-- pseudo-ordered lattice.
--
-- For f uniformly continuous on [ l , u ] (Data.Real.Abstract.Continuity),
-- l ≤ u and  f l ≤ c ≤ f u,  every  n  gives a point  x ∈ [ l , u ]  with
-- ∣ f x - c ∣ ≤ 1/[1+ n ]  (approx-ivt).  The exact theorem fails
-- constructively; it needs the modulus of strict increase of
-- Data.Real.Abstract.Inverse.
--
-- The bisection keeps, for a fixed ε > 0, an interval [ p , q ] ⊆ [ l , u ]
-- of width at most  (K + 1) * 1/[1+ idx k ]  at stage k, with
--     f p < c + ε     and     c - ε < f q.
-- Stage k + 1 splits at the midpoint m = p + 1/2 * (q - p): by
-- cotransitivity of  c < c + ε  either  c < f m  (keep [ p , m ]) or
-- f m < c + ε  (keep [ m , q ]).  No decidable comparison is needed and
-- ε does not shrink: it is added to the error of continuity at the end.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Inverse.Approx
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ; 0<fromℕ-suc)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

------------------------------------------------------------------------
-- The widths 1/[1+ idx k ] = 1/2^k, and the midpoint 1/[1+ 1 ] = 1/2

idx : ℕ → ℕ
idx zero    = 0
idx (suc k) = idx k ⊗ 1

k≤idx : ∀ k → k ℕ.≤ idx k
k≤idx zero    = ℕ.z≤n
k≤idx (suc k) = ℕ.s≤s (ℕP.≤-trans (k≤idx k) (ℕP.m≤m*n (idx k) 2))

1/[1+0]≈1 : 1/[1+ 0 ] ≈ 1#
1/[1+0]≈1 = trans (sym (*-identityˡ 1/[1+ 0 ]))
              (trans (sym (*-cong (+-identityʳ 1#) refl)) (1/[1+]-inverse 0))

half : A
half = 1/[1+ 1 ]

half+half : (half + half) ≈ 1#
half+half = trans (1/[1+]-half 0) 1/[1+0]≈1

0≤half : 0# ≤ half
0≤half = <⇒≤ (0<1/[1+] 1)

half-split : ∀ d → ((half * d) + (half * d)) ≈ d
half-split d = trans (solve 2 (λ h d → h :* d :+ h :* d := (h :+ h) :* d) refl half d)
                     (trans (*-cong half+half refl) (*-identityˡ d))

half-idx : ∀ k → (half * 1/[1+ idx k ]) ≈ 1/[1+ idx (suc k) ]
half-idx k = trans (*-cong refl (sym (1/[1+]-half (idx k))))
               (trans (solve 2 (λ h x → h :* (x :+ x) := (h :+ h) :* x) refl half 1/[1+ idx k ⊗ 1 ])
                 (trans (*-cong half+half refl) (*-identityˡ 1/[1+ idx k ⊗ 1 ])))

private
  sub≤ : ∀ {x y z} → x ≤ (y + z) → (x - y) ≤ z
  sub≤ {x} {y} {z} h = ≤-respʳ-≈ (solve 2 (λ y z → (y :+ z) :- y := z) refl y z) (+-mono-≤ (- y) h)

  add≤ : ∀ {x y z} → (x - y) ≤ z → x ≤ (y + z)
  add≤ {x} {y} {z} h = ≤-respʳ-≈ (+-comm z y) (≤-respˡ-≈ (x-y+y≈x x y) (+-mono-≤ y h))

------------------------------------------------------------------------
-- The bisection

module _ {l u : A} {f : A → A} (c ε : A) (K : ℕ) where

  record Stage (k : ℕ) : Set (a ⊔ˡ ℓ₃) where
    field
      p q : A
      l≤p : l ≤ p
      p≤q : p ≤ q
      q≤u : q ≤ u
      wid : (q - p) ≤ (fromℕ (suc K) * 1/[1+ idx k ])
      fp  : f p < (c + ε)
      fq  : (c - ε) < f q

  module _ (0<ε : 0# < ε) (l≤u : l ≤ u) (K≥ : (u - l) ≤ fromℕ (suc K))
           (fl : f l < (c + ε)) (fu : (c - ε) < f u) where

    private
      c<c+ε : c < (c + ε)
      c<c+ε = <-respˡ-≈ (+-identityʳ c) (+-mono-<ˡ c 0<ε)

      c-ε<c : (c - ε) < c
      c-ε<c = <-respʳ-≈ (+-identityʳ c) (+-mono-<ˡ c (0<⇒-<0 0<ε))

      step : ∀ {k} → Stage k → Stage (suc k)
      step {k} S = [ left , right ]′ (cotrans c<c+ε (f m))
        where
        open Stage S

        K′ : A
        K′ = fromℕ (suc K)

        t m : A
        t = half * (q - p)
        m = p + t

        0≤t : 0# ≤ t
        0≤t = 0≤*0≤ 0≤half (≤⇒0≤- p≤q)

        m-p : (m - p) ≈ t
        m-p = solve 2 (λ p t → (p :+ t) :- p := t) refl p t

        q-m : (q - m) ≈ t
        q-m = trans (solve 3 (λ q p t → q :- (p :+ t) := (q :- p) :- t) refl q p t)
                (trans (+-cong (sym (half-split (q - p))) refl) (x+y-y≈x t t))

        p≤m : p ≤ m
        p≤m = 0≤-⇒≤ {p} {m} (≤-respʳ-≈ (sym m-p) 0≤t)

        m≤q : m ≤ q
        m≤q = 0≤-⇒≤ {m} {q} (≤-respʳ-≈ (sym q-m) 0≤t)

        t≤W : t ≤ (K′ * 1/[1+ idx (suc k) ])
        t≤W = ≤-respʳ-≈ (trans (solve 3 (λ h K x → h :* (K :* x) := K :* (h :* x)) refl half K′ 1/[1+ idx k ])
                                (*-cong refl (half-idx k)))
                        (*-mono-≤ˡ 0≤half wid)

        left : c < f m → Stage (suc k)
        left c<fm = record
          { p = p ; q = m ; l≤p = l≤p ; p≤q = p≤m ; q≤u = ≤-trans {m} {q} {u} m≤q q≤u
          ; wid = ≤-respˡ-≈ (sym m-p) t≤W
          ; fp = fp ; fq = <-trans c-ε<c c<fm }

        right : f m < (c + ε) → Stage (suc k)
        right fm<c+ε = record
          { p = m ; q = q ; l≤p = ≤-trans {l} {p} {m} l≤p p≤m ; p≤q = m≤q ; q≤u = q≤u
          ; wid = ≤-respˡ-≈ (sym q-m) t≤W
          ; fp = fm<c+ε ; fq = fq }

    stage : ∀ k → Stage k
    stage zero    = record
      { p = l ; q = u ; l≤p = ≤-refl ; p≤q = l≤u ; q≤u = ≤-refl
      ; wid = ≤-respʳ-≈ (sym (trans (*-cong refl 1/[1+0]≈1) (*-identityʳ (fromℕ (suc K))))) K≥
      ; fp = fl ; fq = fu }
    stage (suc k) = step (stage k)

module _ {l u : A} {f : A → A} (arch : IsArchimedean) (UC : IsUniformlyContinuous l u f) where

  open IsUniformlyContinuous UC

  approx-ivt : l ≤ u → ∀ {c} → f l ≤ c → c ≤ f u → ∀ n →
               Σ[ x ∈ A ] (x ∈[ l , u ] × (∣ f x - c ∣ ≤ 1/[1+ n ]))
  approx-ivt l≤u {c} fl≤c c≤fu n = p , p∈ , final
    where
    b : Σ[ K ∈ ℕ ] ((u - l) ≤ fromℕ K)
    b = bound-ℕ arch (u - l)

    K : ℕ
    K = proj₁ b

    K≥ : (u - l) ≤ fromℕ (suc K)
    K≥ = ≤-trans {u - l} {fromℕ K} {fromℕ (suc K)} (proj₂ b) (fromℕ≤suc K)

    ε : A
    ε = 1/[1+ n ⊗ 1 ]

    0<ε : 0# < ε
    0<ε = 0<1/[1+] (n ⊗ 1)

    c<c+ε : c < (c + ε)
    c<c+ε = <-respˡ-≈ (+-identityʳ c) (+-mono-<ˡ c 0<ε)

    c-ε<c : (c - ε) < c
    c-ε<c = <-respʳ-≈ (+-identityʳ c) (+-mono-<ˡ c (0<⇒-<0 0<ε))

    fl< : f l < (c + ε)
    fl< = [ (λ c<fl → ⊥-elim (fl≤c c<fl)) , (λ x → x) ]′ (cotrans c<c+ε (f l))

    fu< : (c - ε) < f u
    fu< = [ (λ x → x) , (λ fu<c → ⊥-elim (c≤fu fu<c)) ]′ (cotrans c-ε<c (f u))

    j k₀ : ℕ
    j  = ω (n ⊗ 1)
    k₀ = j ⊗ K

    S : Stage {l} {u} {f} c ε K k₀
    S = stage {l} {u} {f} c ε K 0<ε l≤u K≥ fl< fu< k₀

    open Stage S

    0≤q-p : 0# ≤ (q - p)
    0≤q-p = ≤⇒0≤- p≤q

    q-p≤δ : (q - p) ≤ 1/[1+ j ]
    q-p≤δ = ≤-trans {q - p} {fromℕ (suc K) * 1/[1+ idx k₀ ]} {1/[1+ j ]} wid
              (≤-respʳ-≈ (1/[1+]-⊗ j K)
                (*-mono-≤ˡ (0≤fromℕ (suc K)) (1/[1+]-anti {j ⊗ K} {idx k₀} (k≤idx k₀))))

    near : ∣ p - q ∣ ≤ 1/[1+ j ]
    near = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ q p) (≤-trans {∣ q - p ∣} {q - p} {1/[1+ j ]} (∣∣≤-nonneg 0≤q-p) q-p≤δ)

    p∈ : p ∈[ l , u ]
    p∈ = mk∈ l≤p (≤-trans {p} {q} {u} p≤q q≤u)

    q∈ : q ∈[ l , u ]
    q∈ = mk∈ (≤-trans {l} {p} {q} l≤p p≤q) q≤u

    cont : ∣ f p - f q ∣ ≤ ε
    cont = est (n ⊗ 1) p q p∈ q∈ near

    hup : (f p - c) ≤ ε
    hup = sub≤ {f p} {c} {ε} (<⇒≤ fp)

    c≤fq+ε : c ≤ (f q + ε)
    c≤fq+ε = ≤-respʳ-≈ (+-comm ε (f q)) (add≤ {c} {ε} {f q} (<⇒≤ fq))

    hlo₁ : (c - f q) ≤ ε
    hlo₁ = sub≤ {c} {f q} {ε} c≤fq+ε

    hlo₂ : (f q - f p) ≤ ε
    hlo₂ = ≤-respˡ-≈ (solve 2 (λ x y → :- (x :- y) := y :- x) refl (f p) (f q)) (∣∣≤-upper cont)

    hlo : (c - f p) ≤ (ε + ε)
    hlo = ≤-respˡ-≈ (solve 3 (λ c x y → (c :- y) :+ (y :- x) := c :- x) refl c (f p) (f q))
            (+-mono-≤-≤ hlo₁ hlo₂)

    ε≤ε+ε : ε ≤ (ε + ε)
    ε≤ε+ε = ≤-respˡ-≈ (+-identityʳ ε) (+-mono-≤ˡ ε (<⇒≤ 0<ε))

    final : ∣ f p - c ∣ ≤ 1/[1+ n ]
    final = ≤-respʳ-≈ (1/[1+]-half n)
              (∣∣≤-intro (≤-trans {f p - c} {ε} {ε + ε} hup ε≤ε+ε)
                         (≤-respˡ-≈ (solve 2 (λ x c → c :- x := :- (x :- c)) refl (f p) c) hlo))
