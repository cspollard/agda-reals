{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Convergence of series over an Archimedean Cauchy-complete ordered
-- Heyting field with a pseudo-ordered lattice (PLAN.md M17a), with the
-- moduli 1/[1+ n ] of Data.Real.Abstract.Complete and no ℚ.
--
--   Converges f l      Σ[< n ] f → l:  for every k there is K with
--                      ∣ Σ[< n ] f - l ∣ ≤ 1/[1+ k ] for all n ≥ K
--   IsAbsSummable f    explicit data for the absolute convergence of f:
--                      an index M, a tail bound T and a modulus N, with
--                      Σ[m ≤ i < p] ∣ f i ∣ ≤ T m for M ≤ m ≤ p, T antitone
--                      from M on, and T (N k) ≤ 1/[1+ k ]
--
-- Results: uniqueness of the limit; the limit laws (zero, sums,
-- negatives, scalar multiples, and  l ≤ m  from  f ≤ g); every
-- IsAbsSummable series converges (sum-exists, by IsCauchyComplete applied
-- to  k ↦ Σ[< N k ] f), with the tail estimate
-- ∣ l - Σ[< n ] f ∣ ≤ T n  (Converges-tail) and  ∣ l ∣ ≤ Σ[< M ] ∣ f ∣ + T M.
-- The tests that produce IsAbsSummable data are in Series.Ratio and
-- Series.Standard (Bishop–Bridges, Constructive Analysis, ch. 2 §5;
-- Bridges–Vîță, Techniques of Constructive Analysis, §2.3).
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Series.Convergence
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; IsCauchyComplete; IsRegular; IsLimit; Within; mkWithin; Within-resp-≈; small-modulus)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Series.Base F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

record IsAbsSummable (f : ℕ → A) : Set (a ⊔ˡ ℓ₃) where
  field
    M       : ℕ
    T       : ℕ → A
    N       : ℕ → ℕ
    M≤N     : ∀ k → M ℕ.≤ N k
    tail    : ∀ {m p} → M ℕ.≤ m → m ℕ.≤ p → ((Σ[< p ] abs f) - (Σ[< m ] abs f)) ≤ T m
    T-anti  : ∀ {m n} → M ℕ.≤ m → m ℕ.≤ n → T n ≤ T m
    T-small : ∀ k → T (N k) ≤ 1/[1+ k ]

Converges : (ℕ → A) → A → Set ℓ₃
Converges f l = ∀ k → Σ[ K ∈ ℕ ] (∀ n → K ℕ.≤ n → ∣ (Σ[< n ] f) - l ∣ ≤ 1/[1+ k ])

-- x ≤ c + 1/(k+1) for every k gives x ≤ c
arch-≤ : IsArchimedean → ∀ {x c} → (∀ k → x ≤ (c + 1/[1+ k ])) → x ≤ c
arch-≤ arch {x} {c} h c<x = h n (Equivalence.from (x<y⇔0<y-x {c + 1/[1+ n ]} {x}) pos)
  where
  r : Σ[ n ∈ ℕ ] (1/[1+ n ] + 1/[1+ n ]) < (x - c)
  r = small-modulus arch (Equivalence.to x<y⇔0<y-x c<x)

  n : ℕ
  n = proj₁ r

  δ<x-c : 1/[1+ n ] < (x - c)
  δ<x-c = ≤-<-trans {1/[1+ n ]} {1/[1+ n ] + 1/[1+ n ]} {x - c}
            (≤-respˡ-≈ (+-identityʳ (1/[1+ n ])) (+-mono-≤ˡ (1/[1+ n ]) (0≤1/[1+] n))) (proj₂ r)

  pos : 0# < (x - (c + 1/[1+ n ]))
  pos = <-respʳ-≈ (solve 3 (λ x c d → (x :- c) :- d := x :- (c :+ d)) refl x c (1/[1+ n ]))
          (Equivalence.to x<y⇔0<y-x δ<x-c)

private
  -- ∣ x ∣ ≤ c from x ≈ 0
  ∣∣≤-zero : ∀ {x c} → x ≈ 0# → 0# ≤ c → ∣ x ∣ ≤ c
  ∣∣≤-zero x≈0 0≤c = ∣∣≤-intro (≤-respˡ-≈ (sym x≈0) 0≤c) (≤-respˡ-≈ (sym (trans (-‿cong x≈0) -0≈0)) 0≤c)

  -- two convergent series, a common index
  both : ∀ {f g l m} → Converges f l → Converges g m → ∀ k →
         Σ[ K ∈ ℕ ] (∀ n → K ℕ.≤ n → (∣ (Σ[< n ] f) - l ∣ ≤ 1/[1+ k ]) × (∣ (Σ[< n ] g) - m ∣ ≤ 1/[1+ k ]))
  both cf cg k = (proj₁ (cf k) ℕ.⊔ proj₁ (cg k)) ,
    (λ n K≤n → proj₂ (cf k) n (ℕP.≤-trans (ℕP.m≤m⊔n _ _) K≤n) , proj₂ (cg k) n (ℕP.≤-trans (ℕP.m≤n⊔m _ _) K≤n))

  -- the pair at the index itself
  both-at : ∀ {f g l m} (cf : Converges f l) (cg : Converges g m) k →
            (∣ (Σ[< proj₁ (both cf cg k) ] f) - l ∣ ≤ 1/[1+ k ]) × (∣ (Σ[< proj₁ (both cf cg k) ] g) - m ∣ ≤ 1/[1+ k ])
  both-at cf cg k = proj₂ (both cf cg k) (proj₁ (both cf cg k)) ℕP.≤-refl

Converges-unique : IsArchimedean → ∀ {f l l′} → Converges f l → Converges f l′ → l ≈ l′
Converges-unique arch {f} {l} {l′} cl cl′ = sub-zero (≤-antisym x≤0 0≤x)
  where
  sub-zero : ∀ {x y} → (x - y) ≈ 0# → x ≈ y
  sub-zero {x} {y} e = trans (sym (x-y+y≈x x y)) (trans (+-cong e refl) (+-identityˡ y))

  close : ∀ k → ∣ l - l′ ∣ ≤ 1/[1+ k ]
  close k = ≤-respʳ-≈ (1/[1+]-half k) (∣∣≤-resp-≈ e (∣-∣≤ (proj₂ pq) (proj₁ pq)))
    where
    n : ℕ
    n = proj₁ (both cl cl′ (k ⊗ 1))

    pq : (∣ (Σ[< n ] f) - l ∣ ≤ 1/[1+ k ⊗ 1 ]) × (∣ (Σ[< n ] f) - l′ ∣ ≤ 1/[1+ k ⊗ 1 ])
    pq = both-at cl cl′ (k ⊗ 1)

    e : (((Σ[< n ] f) - l′) - ((Σ[< n ] f) - l)) ≈ (l - l′)
    e = solve 3 (λ S l l′ → (S :- l′) :- (S :- l) := l :- l′) refl (Σ[< n ] f) l l′

  z : ∣ l - l′ ∣ ≤ 0#
  z = arch-≤ arch (λ k → ≤-respʳ-≈ (sym (+-identityˡ (1/[1+ k ]))) (close k))

  x≤0 : (l - l′) ≤ 0#
  x≤0 = ∣∣≤-lower z

  0≤x : 0# ≤ (l - l′)
  0≤x = ≤-respˡ-≈ -0≈0 (proj₁ (Equivalence.to ∣∣≤⇔ z))

Converges-resp-≈ : ∀ {f g l l′} → (∀ i → f i ≈ g i) → l ≈ l′ → Converges f l → Converges g l′
Converges-resp-≈ {f} {g} h e cf k =
  proj₁ (cf k) , λ n K≤n → ∣∣≤-resp-≈ (+-cong (Σ-cong n h) (-‿cong e)) (proj₂ (cf k) n K≤n)

Converges-zero : Converges (λ _ → 0#) 0#
Converges-zero k = 0 , λ n _ → ∣∣≤-zero (trans (+-cong (Σ-zero n) (-‿cong refl)) (trans (+-cong refl -0≈0) (+-identityˡ 0#))) (0≤1/[1+] k)

Converges-+ : ∀ {f g l m} → Converges f l → Converges g m → Converges (λ i → f i + g i) (l + m)
Converges-+ {f} {g} {l} {m} cf cg k = proj₁ b , λ n K≤n →
  ≤-respʳ-≈ (1/[1+]-half k) (∣∣≤-resp-≈ (e n) (∣+∣≤ (proj₁ (proj₂ b n K≤n)) (proj₂ (proj₂ b n K≤n))))
  where
  b : Σ[ K ∈ ℕ ] (∀ n → K ℕ.≤ n → (∣ (Σ[< n ] f) - l ∣ ≤ 1/[1+ k ⊗ 1 ]) × (∣ (Σ[< n ] g) - m ∣ ≤ 1/[1+ k ⊗ 1 ]))
  b = both cf cg (k ⊗ 1)

  e : ∀ n → (((Σ[< n ] f) - l) + ((Σ[< n ] g) - m)) ≈ ((Σ[< n ] (λ i → f i + g i)) - (l + m))
  e n = trans (solve 4 (λ S T l m → (S :- l) :+ (T :- m) := (S :+ T) :- (l :+ m)) refl (Σ[< n ] f) (Σ[< n ] g) l m)
              (+-cong (sym (Σ-+ f g n)) refl)

Converges-neg : ∀ {f l} → Converges f l → Converges (λ i → - f i) (- l)
Converges-neg {f} {l} cf k = proj₁ (cf k) , λ n K≤n →
  ∣∣≤-resp-≈ (e n) (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ ((Σ[< n ] f) - l))) (proj₂ (cf k) n K≤n))
  where
  e : ∀ n → (- ((Σ[< n ] f) - l)) ≈ ((Σ[< n ] (λ i → - f i)) - (- l))
  e n = trans (solve 2 (λ S l → :- (S :- l) := :- S :- :- l) refl (Σ[< n ] f) l)
              (+-cong (sym (Σ-neg f n)) refl)

Converges-*ˡ : IsArchimedean → ∀ c {f l} → Converges f l → Converges (λ i → c * f i) (c * l)
Converges-*ˡ arch c {f} {l} cf k = proj₁ (cf κ) , λ n K≤n →
  ≤-respʳ-≈ (1/[1+]-⊗ k q) (∣∣≤-resp-≈ (e n) (∣*∣≤ {c} {(Σ[< n ] f) - l} {fromℕ (suc q)} {1/[1+ κ ]} c≤ (proj₂ (cf κ) n K≤n)))
  where
  q : ℕ
  q = proj₁ (bound-ℕ arch ∣ c ∣)

  κ : ℕ
  κ = k ⊗ q

  c≤ : ∣ c ∣ ≤ fromℕ (suc q)
  c≤ = ≤-trans {∣ c ∣} {fromℕ q} {fromℕ (suc q)} (proj₂ (bound-ℕ arch ∣ c ∣)) (fromℕ≤suc q)

  e : ∀ n → (c * ((Σ[< n ] f) - l)) ≈ ((Σ[< n ] (λ i → c * f i)) - (c * l))
  e n = trans (solve 3 (λ c S l → c :* (S :- l) := c :* S :- c :* l) refl c (Σ[< n ] f) l)
              (+-cong (sym (Σ-*ˡ c f n)) refl)

limit-≤ : IsArchimedean → ∀ {f g l m} → Converges f l → Converges g m → (∀ i → f i ≤ g i) → l ≤ m
limit-≤ arch {f} {g} {l} {m} cf cg h = arch-≤ arch step
  where
  step : ∀ k → l ≤ (m + 1/[1+ k ])
  step k = begin
    l
      ≈˘⟨ x-y+y≈x l (Σ[< n ] f) ⟩
    (l - (Σ[< n ] f)) + (Σ[< n ] f)
      ≤⟨ +-mono-≤-≤ lf fg ⟩
    δ + (Σ[< n ] g)
      ≈˘⟨ +-cong refl (x-y+y≈x (Σ[< n ] g) m) ⟩
    δ + (((Σ[< n ] g) - m) + m)
      ≤⟨ +-mono-≤ˡ δ (+-mono-≤-≤ gm (≤-refl {m})) ⟩
    δ + (δ + m)
      ≈⟨ solve 2 (λ d m → d :+ (d :+ m) := m :+ (d :+ d)) refl δ m ⟩
    m + (δ + δ)
      ≈⟨ +-cong refl (1/[1+]-half k) ⟩
    m + 1/[1+ k ]
      ∎
    where
    δ : A
    δ = 1/[1+ k ⊗ 1 ]

    n : ℕ
    n = proj₁ (both cf cg (k ⊗ 1))

    pq : (∣ (Σ[< n ] f) - l ∣ ≤ δ) × (∣ (Σ[< n ] g) - m ∣ ≤ δ)
    pq = both-at cf cg (k ⊗ 1)

    lf : (l - (Σ[< n ] f)) ≤ δ
    lf = ≤-respˡ-≈ (solve 2 (λ S l → :- (S :- l) := l :- S) refl (Σ[< n ] f) l) (∣∣≤-upper (proj₁ pq))

    gm : ((Σ[< n ] g) - m) ≤ δ
    gm = ∣∣≤-lower (proj₂ pq)

    fg : (Σ[< n ] f) ≤ (Σ[< n ] g)
    fg = Σ-mono< n (λ i _ → h i)

limit-nonneg : IsArchimedean → ∀ {f l} → Converges f l → (∀ i → 0# ≤ f i) → 0# ≤ l
limit-nonneg arch {f} {l} cf h = limit-≤ arch {λ _ → 0#} {f} Converges-zero cf h

module _ {f : ℕ → A} (S : IsAbsSummable f) where
  open IsAbsSummable S

  0≤T : ∀ {m} → M ℕ.≤ m → 0# ≤ T m
  0≤T {m} M≤m = ≤-trans {0#} {(Σ[< m ] abs f) - (Σ[< m ] abs f)} {T m}
                  (≤-respʳ-≈ (sym (solve 1 (λ x → x :- x := con (+ 0)) refl (Σ[< m ] abs f))) ≤-refl)
                  (tail M≤m ℕP.≤-refl)

  partial-bound : ∀ n → (Σ[< n ] abs f) ≤ ((Σ[< M ] abs f) + T M)
  partial-bound n with ℕP.≤-total n M
  ... | inj₁ n≤M = ≤-trans {Σ[< n ] abs f} {Σ[< M ] abs f} {(Σ[< M ] abs f) + T M}
                     (Σ-abs-mono f n≤M)
                     (≤-respˡ-≈ (+-identityʳ (Σ[< M ] abs f)) (+-mono-≤ˡ (Σ[< M ] abs f) (0≤T ℕP.≤-refl)))
  ... | inj₂ M≤n = begin
      Σ[< n ] abs f
        ≈˘⟨ x-y+y≈x (Σ[< n ] abs f) (Σ[< M ] abs f) ⟩
      ((Σ[< n ] abs f) - (Σ[< M ] abs f)) + (Σ[< M ] abs f)
        ≤⟨ +-mono-≤ (Σ[< M ] abs f) (tail ℕP.≤-refl M≤n) ⟩
      T M + (Σ[< M ] abs f)
        ≈⟨ +-comm (T M) (Σ[< M ] abs f) ⟩
      (Σ[< M ] abs f) + T M
        ∎

  -- Within bounds for the partial sums of two indices
  tail-∣∣ : ∀ {m p} → M ℕ.≤ m → m ℕ.≤ p → ∣ (Σ[< p ] f) - (Σ[< m ] f) ∣ ≤ T m
  tail-∣∣ {m} {p} M≤m m≤p = ≤-trans {∣ (Σ[< p ] f) - (Σ[< m ] f) ∣} {(Σ[< p ] abs f) - (Σ[< m ] abs f)} {T m}
                              (Σ-tail-∣∣≤ f m≤p) (tail M≤m m≤p)

  sum-exists : IsCauchyComplete → Σ[ l ∈ A ] Converges f l
  sum-exists C = l , conv
    where
    x : ℕ → A
    x k = Σ[< N k ] f

    ε≤ : ∀ {m n} → ∣ x n - x m ∣ ≤ 1/[1+ m ] → Within (1/[1+ m ] + 1/[1+ n ]) (x m) (x n)
    ε≤ {m} {n} h = mkWithin (≤-respˡ-≈ (solve 2 (λ a b → :- (b :- a) := a :- b) refl (x m) (x n)) (∣∣≤-upper h′))
                            (∣∣≤-lower h′)
      where
      h′ : ∣ x n - x m ∣ ≤ (1/[1+ m ] + 1/[1+ n ])
      h′ = ≤-trans {∣ x n - x m ∣} {1/[1+ m ]} {1/[1+ m ] + 1/[1+ n ]} h
             (≤-respˡ-≈ (+-identityʳ (1/[1+ m ])) (+-mono-≤ˡ (1/[1+ m ]) (0≤1/[1+] n)))

    reg : IsRegular x
    reg m n with ℕP.≤-total (N m) (N n)
    ... | inj₁ Nm≤Nn = ε≤ (≤-trans {∣ x n - x m ∣} {T (N m)} {1/[1+ m ]} (tail-∣∣ (M≤N m) Nm≤Nn) (T-small m))
    ... | inj₂ Nn≤Nm = Within-resp-≈ (+-comm (1/[1+ n ]) (1/[1+ m ])) refl refl (Within-sym (ε≤ {n} {m} (≤-trans {∣ x m - x n ∣} {T (N n)} {1/[1+ n ]} (tail-∣∣ (M≤N n) Nn≤Nm) (T-small n))))
      where
      Within-sym : ∀ {e u v} → Within e u v → Within e v u
      Within-sym w = mkWithin (Within.lower w) (Within.upper w)

    lim : Σ[ l ∈ A ] IsLimit x l
    lim = IsCauchyComplete.limit C x reg

    l : A
    l = proj₁ lim

    xl : ∀ n → ∣ x n - l ∣ ≤ 1/[1+ n ]
    xl n = ∣∣≤-intro (Within.upper w) (≤-respˡ-≈ (solve 2 (λ a b → b :- a := :- (a :- b)) refl (x n) l) (Within.lower w))
      where w = proj₂ lim n

    conv : Converges f l
    conv k = N κ , λ n K≤n →
      ≤-respʳ-≈ (1/[1+]-half k)
        (∣∣≤-resp-≈ (solve 3 (λ S Sk l → (S :- Sk) :+ (Sk :- l) := S :- l) refl (Σ[< n ] f) (x κ) l)
          (∣+∣≤ (≤-trans {∣ (Σ[< n ] f) - x κ ∣} {T (N κ)} {1/[1+ κ ]} (tail-∣∣ (M≤N κ) K≤n) (T-small κ)) (xl κ)))
      where
      κ : ℕ
      κ = k ⊗ 1

  Converges-tail : IsArchimedean → ∀ {l} → Converges f l → ∀ {n} → M ℕ.≤ n → ∣ l - (Σ[< n ] f) ∣ ≤ T n
  Converges-tail arch {l} cf {n} M≤n = arch-≤ arch step
    where
    step : ∀ k → ∣ l - (Σ[< n ] f) ∣ ≤ (T n + 1/[1+ k ])
    step k = ≤-respˡ-≈ (∣∣-cong e)
               (≤-respʳ-≈ (+-comm (1/[1+ k ]) (T n)) (∣+∣≤ (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ (Σ[< p ] f) l) (proj₂ (cf k) p (ℕP.m≤n⊔m n K))) (tail-∣∣ M≤n (ℕP.m≤m⊔n n K))))
      where
      K : ℕ
      K = proj₁ (cf k)

      p : ℕ
      p = n ℕ.⊔ K

      e : ((l - (Σ[< p ] f)) + ((Σ[< p ] f) - (Σ[< n ] f))) ≈ (l - (Σ[< n ] f))
      e = solve 3 (λ l Sp Sn → (l :- Sp) :+ (Sp :- Sn) := l :- Sn) refl l (Σ[< p ] f) (Σ[< n ] f)

  Converges-bound : IsArchimedean → ∀ {l} → Converges f l → ∣ l ∣ ≤ ((Σ[< M ] abs f) + T M)
  Converges-bound arch {l} cf =
    ≤-respʳ-≈ (+-comm (T M) (Σ[< M ] abs f))
      (∣∣≤-resp-≈ (solve 2 (λ l S → (l :- S) :+ S := l) refl l (Σ[< M ] f))
        (∣+∣≤ (Converges-tail arch cf ℕP.≤-refl) (Σ-∣∣≤ f M)))
