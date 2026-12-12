{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Exact inverses of strictly increasing functions on a compact interval
-- (Bishop–Bridges, Constructive Analysis, ch. 2 §4, 2.4.8–2.4.9;
-- Bridges–Vîță, Techniques of Constructive Analysis, §2.4), over an
-- Archimedean Cauchy-complete ordered Heyting field with a
-- pseudo-ordered lattice.
--
--   IsStrictlyIncreasing l u f   f is congruent, uniformly continuous on
--       [ l , u ] (Data.Real.Abstract.Continuity) and has a modulus
--       ν : ℕ → ℕ of strict increase: for x y ∈ [ l , u ],
--       1/[1+ n ] ≤ y - x  →  1/[1+ ν n ] ≤ f y - f x.
--
--   exact-ivt   f l ≤ c ≤ f u  gives  x ∈ [ l , u ]  with  f x ≈ c.
--       The approximate theorem (Inverse.Approx, bisection with
--       cotransitivity at each stage) gives, for every n, a point
--       y n  with  ∣ f (y n) - c ∣ ≤ 1/[1+ N n ].  The modulus of strict
--       increase makes  y  regular, completeness gives its limit, and
--       uniform continuity shows that the limit solves f x ≈ c.
--
--   Inverse.f⁻¹   the inverse, total by clamping c to [ f l , f u ]:
--       f⁻¹ c = the solution for  (c ⊔ f l) ⊓ f u.  It is congruent,
--       f (f⁻¹ c) ≈ c on [ f l , f u ], f⁻¹ (f x) ≈ x on [ l , u ], and it
--       is itself strictly increasing on [ f l , f u ].
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Inverse
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤′_; ≤′-refl; ≤′-step)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Bundles using (Poset)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean)
open import Data.Real.Abstract.Complete F
  using (1/[1+_]; 0<1/[1+]; small-modulus; Within; mkWithin; IsRegular; IsLimit; IsCauchyComplete)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity F L
open import Data.Real.Abstract.Inverse.Approx F L using (approx-ivt)
open import Data.Real.Abstract.Lattice.Properties L using (⊓-glb; ⊔-lub)
open IsPseudoOrderedLattice L using (⊓-cong; ⊔-cong; x≤x⊔y; y≤x⊔y; x⊓y≤x; x⊓y≤y)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

record IsStrictlyIncreasing (l u : A) (f : A → A) : Set (a ⊔ˡ ℓ ⊔ˡ ℓ₃) where
  field
    cong   : ∀ {x y} → x ≈ y → f x ≈ f y
    uc     : IsUniformlyContinuous l u f
    ν      : ℕ → ℕ
    strict : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → 1/[1+ n ] ≤ (y - x) →
             1/[1+ ν n ] ≤ (f y - f x)

------------------------------------------------------------------------
-- Small order lemmas

private
  no-double : ∀ {e} → 0# < e → (e + e) ≤ e → ⊥
  no-double {e} 0<e h = h (<-respˡ-≈ (+-identityʳ e) (+-mono-<ˡ e 0<e))

  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  ≤-addˡ : ∀ {x b} → 0# ≤ b → x ≤ (b + x)
  ≤-addˡ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityˡ x) (+-mono-≤ x 0≤b)

  -- three copies of 1/[1+ ν m ⊗ 2 ] make 1/[1+ ν m ]
  3g : ∀ m → (((1/[1+ m ⊗ 2 ] + 1/[1+ m ⊗ 2 ]) + 1/[1+ m ⊗ 2 ])) ≈ 1/[1+ m ]
  3g m = trans (solve 1 (λ x → (x :+ x) :+ x := (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0)))) :* x) refl 1/[1+ m ⊗ 2 ])
               (1/[1+]-⊗ m 2)

  neg-diff : ∀ x y → (- (x - y)) ≈ (y - x)
  neg-diff x y = solve 2 (λ x y → :- (x :- y) := y :- x) refl x y

-- ∣ d ∣ small for every n makes d ≤ 0
≤0-approx : IsArchimedean → ∀ {d} → (∀ n → d ≤ 1/[1+ n ]) → d ≤ 0#
≤0-approx arch {d} h 0<d = ≤-trans {d} {1/[1+ proj₁ m ]} {1/[1+ proj₁ m ] + 1/[1+ proj₁ m ]}
                             (h (proj₁ m)) (≤-addʳ (<⇒≤ (0<1/[1+] (proj₁ m)))) (proj₂ m)
  where
  m = small-modulus arch 0<d

------------------------------------------------------------------------
-- Consequences of strict increase

module _ {l u : A} {f : A → A} (arch : IsArchimedean) (S : IsStrictlyIncreasing l u f) where

  open IsStrictlyIncreasing S
  open IsUniformlyContinuous uc renaming (est to uc-est)

  strict-< : ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] → y < x → f y < f x
  strict-< {x} {y} x∈ y∈ y<x = Equivalence.from (y<x⇔0<x-y {f x} {f y})
                                 (<-≤-trans {0#} {1/[1+ ν (proj₁ K) ]} {f x - f y} (0<1/[1+] (ν (proj₁ K)))
                                   (strict (proj₁ K) y x y∈ x∈ (proj₂ K)))
    where
    K : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ (x - y))
    K = small-ℕ arch (Equivalence.to (y<x⇔0<x-y {x} {y}) y<x)

  -- the quantitative converse of strict increase: a gap in the values is a gap in the arguments
  reflect-gap : ∀ n {x y} → x ∈[ l , u ] → y ∈[ l , u ] → 1/[1+ n ] ≤ (f x - f y) →
                1/[1+ ω (n ⊗ 1) ] ≤ (x - y)
  reflect-gap n {x} {y} x∈ y∈ h lt = [ case₁ , case₂ ]′ (cotrans (0<1/[1+] (ω (n ⊗ 1))) (y - x))
    where
    0<d : 0# < (f x - f y)
    0<d = <-≤-trans {0#} {1/[1+ n ]} {f x - f y} (0<1/[1+] n) h

    -- x < y would make f x < f y
    case₁ : 0# < (y - x) → ⊥
    case₁ p = asym (strict-< y∈ x∈ (Equivalence.from (x<y⇔0<y-x {x} {y}) p))
                   (Equivalence.from (y<x⇔0<x-y {f x} {f y}) 0<d)

    case₂ : (y - x) < 1/[1+ ω (n ⊗ 1) ] → ⊥
    case₂ q = no-double {1/[1+ n ⊗ 1 ]} (0<1/[1+] (n ⊗ 1))
                (≤-respˡ-≈ (sym (1/[1+]-half n))
                  (≤-trans {1/[1+ n ]} {f x - f y} {1/[1+ n ⊗ 1 ]} h
                    (≤-trans {f x - f y} {∣ f x - f y ∣} {1/[1+ n ⊗ 1 ]} (x≤∣x∣ (f x - f y))
                      (uc-est (n ⊗ 1) x y x∈ y∈ near))))
      where
      near : ∣ x - y ∣ ≤ 1/[1+ ω (n ⊗ 1) ]
      near = ∣∣≤-intro (<⇒≤ lt) (≤-respˡ-≈ (sym (neg-diff x y)) (<⇒≤ q))

  -- a small difference of values is a small difference of arguments
  separate : ∀ m {x y} → x ∈[ l , u ] → y ∈[ l , u ] →
             (f x - f y) ≤ (1/[1+ ν m ⊗ 2 ] + 1/[1+ ν m ⊗ 2 ]) → (x - y) ≤ 1/[1+ m ]
  separate m {x} {y} x∈ y∈ h gap =
    ≤-trans {1/[1+ ν m ]} {f x - f y} {g + g} (strict m y x y∈ x∈ (<⇒≤ gap)) h lt
    where
    g : A
    g = 1/[1+ ν m ⊗ 2 ]

    lt : (g + g) < 1/[1+ ν m ]
    lt = <-respˡ-≈ (+-identityʳ (g + g)) (<-respʳ-≈ (3g (ν m)) (+-mono-<ˡ (g + g) (0<1/[1+] (ν m ⊗ 2))))

  reflect-< : ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] → f y < f x → y < x
  reflect-< {x} {y} x∈ y∈ p = Equivalence.from (y<x⇔0<x-y {x} {y})
                                (<-≤-trans {0#} {1/[1+ ω (proj₁ K ⊗ 1) ]} {x - y} (0<1/[1+] (ω (proj₁ K ⊗ 1)))
                                  (reflect-gap (proj₁ K) x∈ y∈ (proj₂ K)))
    where
    K : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ (f x - f y))
    K = small-ℕ arch (Equivalence.to (y<x⇔0<x-y {f x} {f y}) p)

  mono : ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] → x ≤ y → f x ≤ f y
  mono x∈ y∈ p fy<fx = p (reflect-< x∈ y∈ fy<fx)

  injective : ∀ {x y} → x ∈[ l , u ] → y ∈[ l , u ] → f x ≈ f y → x ≈ y
  injective x∈ y∈ e = ≤-antisym (λ y<x → irrefl (sym e) (strict-< x∈ y∈ y<x))
                                (λ x<y → irrefl e (strict-< y∈ x∈ x<y))

  ----------------------------------------------------------------------
  -- Exact intermediate values

  private
    -- the precision of the n-th approximate solution: monotone, at least n and ν j ⊗ 2 for j ≤ n
    N : ℕ → ℕ
    N zero    = ν 0 ⊗ 2
    N (suc k) = suc (N k ℕ.+ (ν (suc k) ⊗ 2))

    N-ν : ∀ j → (ν j ⊗ 2) ℕ.≤ N j
    N-ν zero    = ℕP.≤-refl
    N-ν (suc j) = ℕP.≤-trans (ℕP.m≤n+m (ν (suc j) ⊗ 2) (N j)) (ℕP.n≤1+n _)

    N-suc : ∀ k → N k ℕ.≤ N (suc k)
    N-suc k = ℕP.≤-trans (ℕP.m≤m+n (N k) (ν (suc k) ⊗ 2)) (ℕP.n≤1+n _)

    N-mono′ : ∀ {m n} → m ≤′ n → N m ℕ.≤ N n
    N-mono′ ≤′-refl       = ℕP.≤-refl
    N-mono′ (≤′-step m≤n) = ℕP.≤-trans (N-mono′ m≤n) (N-suc _)

    N-mono : ∀ {m n} → m ℕ.≤ n → N m ℕ.≤ N n
    N-mono m≤n = N-mono′ (ℕP.≤⇒≤′ m≤n)

    k≤N : ∀ k → k ℕ.≤ N k
    k≤N zero    = ℕ.z≤n
    k≤N (suc k) = ℕ.s≤s (ℕP.≤-trans (k≤N k) (ℕP.m≤m+n (N k) (ν (suc k) ⊗ 2)))

  exact-ivt : IsCauchyComplete → l ≤ u → ∀ {c} → f l ≤ c → c ≤ f u →
              Σ[ x ∈ A ] (x ∈[ l , u ] × (f x ≈ c))
  exact-ivt C l≤u {c} fl≤c c≤fu = z , z∈ , fz≈c
    where
    sol : ∀ k → Σ[ x ∈ A ] (x ∈[ l , u ] × (∣ f x - c ∣ ≤ 1/[1+ N k ]))
    sol k = approx-ivt arch uc l≤u fl≤c c≤fu (N k)

    y : ℕ → A
    y k = proj₁ (sol k)

    y∈ : ∀ k → y k ∈[ l , u ]
    y∈ k = proj₁ (proj₂ (sol k))

    y-near : ∀ k → ∣ f (y k) - c ∣ ≤ 1/[1+ N k ]
    y-near k = proj₂ (proj₂ (sol k))

    g : ℕ → A
    g m = 1/[1+ ν m ⊗ 2 ]

    e≤g : ∀ {j k} → j ℕ.≤ k → 1/[1+ N k ] ≤ g j
    e≤g {j} {k} j≤k = 1/[1+]-anti {ν j ⊗ 2} {N k} (ℕP.≤-trans (N-ν j) (N-mono j≤k))

    diff-bound : ∀ i j m → m ℕ.≤ i → m ℕ.≤ j → (f (y i) - f (y j)) ≤ (g m + g m)
    diff-bound i j m m≤i m≤j =
      ≤-respˡ-≈ (solve 3 (λ x c w → (x :- c) :+ (c :- w) := x :- w) refl (f (y i)) c (f (y j)))
        (+-mono-≤-≤ up lo)
      where
      up : (f (y i) - c) ≤ g m
      up = ≤-trans {f (y i) - c} {1/[1+ N i ]} {g m} (∣∣≤-lower (y-near i)) (e≤g m≤i)

      lo : (c - f (y j)) ≤ g m
      lo = ≤-trans {c - f (y j)} {1/[1+ N j ]} {g m}
             (≤-respˡ-≈ (neg-diff (f (y j)) c) (∣∣≤-upper (y-near j))) (e≤g m≤j)

    bound-ij : ∀ i j m → m ℕ.≤ i → m ℕ.≤ j → (y i - y j) ≤ 1/[1+ m ]
    bound-ij i j m m≤i m≤j = separate m (y∈ i) (y∈ j) (diff-bound i j m m≤i m≤j)

    reg : IsRegular y
    reg m n = [ (λ m≤n → mkWithin
                  (≤-trans {y m - y n} {1/[1+ m ]} {1/[1+ m ] + 1/[1+ n ]} (bound-ij m n m ℕP.≤-refl m≤n) (≤-addʳ (<⇒≤ (0<1/[1+] n))))
                  (≤-trans {y n - y m} {1/[1+ m ]} {1/[1+ m ] + 1/[1+ n ]} (bound-ij n m m m≤n ℕP.≤-refl) (≤-addʳ (<⇒≤ (0<1/[1+] n)))))
              , (λ n≤m → mkWithin
                  (≤-trans {y m - y n} {1/[1+ n ]} {1/[1+ m ] + 1/[1+ n ]} (bound-ij m n n n≤m ℕP.≤-refl) (≤-addˡ (<⇒≤ (0<1/[1+] m))))
                  (≤-trans {y n - y m} {1/[1+ n ]} {1/[1+ m ] + 1/[1+ n ]} (bound-ij n m n ℕP.≤-refl n≤m) (≤-addˡ (<⇒≤ (0<1/[1+] m))))) ]′
              (ℕP.≤-total m n)

    lm : Σ[ z ∈ A ] IsLimit y z
    lm = IsCauchyComplete.limit C y reg

    z : A
    z = proj₁ lm

    lim : IsLimit y z
    lim = proj₂ lm

    l≤z : l ≤ z
    l≤z z<l = ≤0-approx arch {l - z}
                (λ n → ≤-trans {l - z} {y n - z} {1/[1+ n ]} (+-mono-≤ (- z) (_∈[_,_].lo (y∈ n))) (Within.upper (lim n)))
                (Equivalence.to (y<x⇔0<x-y {l} {z}) z<l)

    z≤u : z ≤ u
    z≤u u<z = ≤0-approx arch {z - u}
                (λ n → ≤-trans {z - u} {z - y n} {1/[1+ n ]} (+-mono-≤ˡ z (-‿anti-≤ (_∈[_,_].hi (y∈ n)))) (Within.lower (lim n)))
                (Equivalence.to (y<x⇔0<x-y {z} {u}) u<z)

    z∈ : z ∈[ l , u ]
    z∈ = mk∈ l≤z z≤u

    -- ∣ f z - c ∣ ≤ 1/(n+1) for every n
    fz-near : ∀ n → ∣ f z - c ∣ ≤ 1/[1+ n ]
    fz-near n = ≤-respʳ-≈ (1/[1+]-half n) (∣∣≤-resp-≈ e (∣+∣≤ {f z - f (y k)} {f (y k) - c} {ε} {ε} ucE yk))
      where
      n′ k : ℕ
      n′ = n ⊗ 1
      k  = ω n′ ℕ.+ n′

      ε : A
      ε = 1/[1+ n′ ]

      zk : ∣ z - y k ∣ ≤ 1/[1+ ω n′ ]
      zk = ∣∣≤-intro (shrink-ˡ (ω n′) n′ (Within.lower (lim k)))
                     (≤-respˡ-≈ (sym (neg-diff z (y k))) (shrink-ˡ (ω n′) n′ (Within.upper (lim k))))

      ucE : ∣ f z - f (y k) ∣ ≤ ε
      ucE = uc-est n′ z (y k) z∈ (y∈ k) zk

      yk : ∣ f (y k) - c ∣ ≤ ε
      yk = ≤-trans {∣ f (y k) - c ∣} {1/[1+ N k ]} {ε} (y-near k)
             (1/[1+]-anti {n′} {N k} (ℕP.≤-trans (ℕP.m≤n+m n′ (ω n′)) (k≤N k)))

      e : ((f z - f (y k)) + (f (y k) - c)) ≈ (f z - c)
      e = solve 3 (λ x w c → (x :- w) :+ (w :- c) := x :- c) refl (f z) (f (y k)) c

    fz≈c : f z ≈ c
    fz≈c = ≤-antisym
      (λ c<fz → ≤0-approx arch {f z - c} (λ n → ∣∣≤-lower (fz-near n)) (Equivalence.to (y<x⇔0<x-y {f z} {c}) c<fz))
      (λ fz<c → ≤0-approx arch {c - f z} (λ n → ≤-respˡ-≈ (neg-diff (f z) c) (∣∣≤-upper (fz-near n)))
                  (Equivalence.to (y<x⇔0<x-y {c} {f z}) fz<c))

------------------------------------------------------------------------
-- The inverse, total by clamping

module Inverse {l u : A} {f : A → A} (arch : IsArchimedean) (C : IsCauchyComplete)
               (l≤u : l ≤ u) (S : IsStrictlyIncreasing l u f) where

  open IsStrictlyIncreasing S using (ν)
  open IsUniformlyContinuous (IsStrictlyIncreasing.uc S) using (ω)

  l∈ : l ∈[ l , u ]
  l∈ = mk∈ ≤-refl l≤u

  u∈ : u ∈[ l , u ]
  u∈ = mk∈ l≤u ≤-refl

  fl≤fu : f l ≤ f u
  fl≤fu = mono arch S l∈ u∈ l≤u

  clamp : A → A
  clamp c = (c ⊔ f l) ⊓ f u

  clamp-cong : ∀ {c d} → c ≈ d → clamp c ≈ clamp d
  clamp-cong p = ⊓-cong (⊔-cong p refl) refl

  pre₁ : ∀ c → f l ≤ clamp c
  pre₁ c = ⊓-glb {c ⊔ f l} {f u} {f l} (y≤x⊔y c (f l)) fl≤fu

  pre₂ : ∀ c → clamp c ≤ f u
  pre₂ c = x⊓y≤y (c ⊔ f l) (f u)

  private
    sol : ∀ c → Σ[ x ∈ A ] (x ∈[ l , u ] × (f x ≈ clamp c))
    sol c = exact-ivt arch S C l≤u (pre₁ c) (pre₂ c)

  f⁻¹ : A → A
  f⁻¹ c = proj₁ (sol c)

  f⁻¹-∈ : ∀ c → f⁻¹ c ∈[ l , u ]
  f⁻¹-∈ c = proj₁ (proj₂ (sol c))

  f∘f⁻¹-clamp : ∀ c → f (f⁻¹ c) ≈ clamp c
  f∘f⁻¹-clamp c = proj₂ (proj₂ (sol c))

  clamp-id : ∀ {c} → f l ≤ c → c ≤ f u → clamp c ≈ c
  clamp-id {c} fl≤c c≤fu = trans (⊓-cong j refl) m
    where
    j : (c ⊔ f l) ≈ c
    j = ≤-antisym (⊔-lub {c} {f l} {c} ≤-refl fl≤c) (x≤x⊔y c (f l))

    m : (c ⊓ f u) ≈ c
    m = ≤-antisym (x⊓y≤x c (f u)) (⊓-glb {c} {f u} {c} ≤-refl c≤fu)

  f∘f⁻¹ : ∀ {c} → f l ≤ c → c ≤ f u → f (f⁻¹ c) ≈ c
  f∘f⁻¹ {c} fl≤c c≤fu = trans (f∘f⁻¹-clamp c) (clamp-id fl≤c c≤fu)

  f⁻¹-cong : ∀ {c d} → c ≈ d → f⁻¹ c ≈ f⁻¹ d
  f⁻¹-cong {c} {d} p = injective arch S (f⁻¹-∈ c) (f⁻¹-∈ d)
                         (trans (f∘f⁻¹-clamp c) (trans (clamp-cong p) (sym (f∘f⁻¹-clamp d))))

  f⁻¹∘f : ∀ {x} → x ∈[ l , u ] → f⁻¹ (f x) ≈ x
  f⁻¹∘f {x} x∈ = injective arch S (f⁻¹-∈ (f x)) x∈
                   (f∘f⁻¹ (mono arch S l∈ x∈ (_∈[_,_].lo x∈)) (mono arch S x∈ u∈ (_∈[_,_].hi x∈)))

  private
    val-diff : ∀ {c d} → c ∈[ f l , f u ] → d ∈[ f l , f u ] → (f (f⁻¹ c) - f (f⁻¹ d)) ≈ (c - d)
    val-diff c∈ d∈ = +-cong (f∘f⁻¹ (_∈[_,_].lo c∈) (_∈[_,_].hi c∈)) (-‿cong (f∘f⁻¹ (_∈[_,_].lo d∈) (_∈[_,_].hi d∈)))

  f⁻¹-strictly-increasing : IsStrictlyIncreasing (f l) (f u) f⁻¹
  f⁻¹-strictly-increasing = record
    { cong = f⁻¹-cong
    ; uc   = record { ω = λ n → ν n ⊗ 2 ; est = est }
    ; ν    = λ n → ω (n ⊗ 1)
    ; strict = strict′
    }
    where
    est : ∀ n c d → c ∈[ f l , f u ] → d ∈[ f l , f u ] → ∣ c - d ∣ ≤ 1/[1+ ν n ⊗ 2 ] →
          ∣ f⁻¹ c - f⁻¹ d ∣ ≤ 1/[1+ n ]
    est n c d c∈ d∈ h = ∣∣≤-intro up (≤-respˡ-≈ (sym (neg-diff (f⁻¹ c) (f⁻¹ d))) dn)
      where
      g : A
      g = 1/[1+ ν n ⊗ 2 ]

      0≤g : 0# ≤ g
      0≤g = <⇒≤ (0<1/[1+] (ν n ⊗ 2))

      up : (f⁻¹ c - f⁻¹ d) ≤ 1/[1+ n ]
      up = separate arch S n (f⁻¹-∈ c) (f⁻¹-∈ d)
             (≤-respˡ-≈ (sym (val-diff c∈ d∈)) (≤-trans {c - d} {g} {g + g} (∣∣≤-lower h) (≤-addʳ 0≤g)))

      dn : (f⁻¹ d - f⁻¹ c) ≤ 1/[1+ n ]
      dn = separate arch S n (f⁻¹-∈ d) (f⁻¹-∈ c)
             (≤-respˡ-≈ (sym (trans (val-diff d∈ c∈) (sym (neg-diff c d))))
                (≤-trans { - (c - d)} {g} {g + g} (∣∣≤-upper h) (≤-addʳ 0≤g)))

    strict′ : ∀ n c d → c ∈[ f l , f u ] → d ∈[ f l , f u ] → 1/[1+ n ] ≤ (d - c) →
              1/[1+ ω (n ⊗ 1) ] ≤ (f⁻¹ d - f⁻¹ c)
    strict′ n c d c∈ d∈ h = reflect-gap arch S n (f⁻¹-∈ d) (f⁻¹-∈ c) (≤-respʳ-≈ (sym (val-diff d∈ c∈)) h)
