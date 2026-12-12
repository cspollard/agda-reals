{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's theorems on uniform derivatives (Bishop–Bridges, Constructive
-- Analysis, ch. 2 §6), over an Archimedean ordered Heyting field with a
-- pseudo-ordered lattice, on an interval [ l , u ] with l < u:
--
--   derivative⇒uc′      f′ is uniformly continuous on [ l , u ]
--   derivative⇒bounded  f′ is bounded by a natural number there
--   derivative⇒uc       f is uniformly continuous on [ l , u ]
--   derivative⇒bounded-f  f is bounded by a natural number there
--   derivative-mono     a derivative on [ l′ , u′ ] is one on a subinterval
--
-- For  x, y, z ∈ [ l , u ]  the three remainders at (x,z), (x,y), (y,z) satisfy
--
--   (f′ x - f′ y) * (z - y) = r(x,y) + r(y,z) - r(x,z) ,
--
-- so  ∣ f′ x - f′ y ∣ * ∣ z - y ∣ ≤ ε (∣ y - x ∣ + ∣ z - y ∣ + ∣ z - x ∣).
-- Choose z with ∣ z - y ∣ = h exactly (this is where l < u is used: the
-- step h is a fixed fraction of u - l, and z = y ± h by cotransitivity of
-- l + h < u - h at y).  For ∣ x - y ∣ ≤ h/2 the right side is at most
-- 3 ε h, so  ∣ f′ x - f′ y ∣ ≤ 3 ε.  Boundedness of f′ is boundedness of a
-- uniformly continuous function (Data.Real.Abstract.Continuity.Bounded);
-- uniform continuity of f is then  derivative⇒lip  and  lip⇒uc.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Derivative.Theorems
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Bundles using (module Equivalence)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ; IsArchimedean; 0≤fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Continuity F L
open import Data.Real.Abstract.Continuity.Bounded F L using (uc⇒bounded)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

∈-mono : ∀ {l u l′ u′ x} → l′ ≤ l → u ≤ u′ → x ∈[ l , u ] → x ∈[ l′ , u′ ]
∈-mono l′≤l u≤u′ x∈ = mk∈ (≤-trans l′≤l (_∈[_,_].lo x∈)) (≤-trans (_∈[_,_].hi x∈) u≤u′)

derivative-mono : ∀ {l u l′ u′ f f′} → l′ ≤ l → u ≤ u′ → IsDerivative l′ u′ f f′ → IsDerivative l u f f′
derivative-mono l′≤l u≤u′ D = record
  { ω   = IsDerivative.ω D
  ; est = λ n x y x∈ y∈ h → IsDerivative.est D n x y (∈-mono l′≤l u≤u′ x∈) (∈-mono l′≤l u≤u′ y∈) h
  }

private
  abs-≈ : ∀ {h} → 0# ≤ h → ∣ h ∣ ≈ h
  abs-≈ {h} 0≤h = ≤-antisym (∣∣≤-nonneg 0≤h) (x≤∣x∣ h)

  ≤-addʳ : ∀ {x b} → 0# ≤ b → x ≤ (x + b)
  ≤-addʳ {x} {b} 0≤b = ≤-respˡ-≈ (+-identityʳ x) (+-mono-≤ˡ x 0≤b)

  cancel-≤ : ∀ {t c d} → 0# < d → (t * d) ≤ (c * d) → t ≤ c
  cancel-≤ {t} {c} {d} 0<d h c<t = h (*-mono-<-pos 0<d c<t)

  -- the final bookkeeping:  D h ≤ ε p + ε h + ε (h + p)  and  p + p ≤ h  give  D ≤ 3 ε
  finish : ∀ {D h p ε} → 0# < h → 0# ≤ ε → (p + p) ≤ h →
           (D * h) ≤ (((ε * p) + (ε * h)) + (ε * (h + p))) → D ≤ (fromℕ 3 * ε)
  finish {D} {h} {p} {ε} 0<h 0≤ε pp bd = cancel-≤ 0<h
    (≤-trans {D * h} {((ε * p) + (ε * h)) + (ε * (h + p))} {(fromℕ 3 * ε) * h} bd
      (≤-trans {((ε * p) + (ε * h)) + (ε * (h + p))} {ε * ((p + p) + (h + h))} {(fromℕ 3 * ε) * h}
        (≤-reflexive (solve 3 (λ ε p h → (ε :* p :+ ε :* h) :+ ε :* (h :+ p) := ε :* ((p :+ p) :+ (h :+ h))) refl ε p h))
        (≤-trans {ε * ((p + p) + (h + h))} {ε * (h + (h + h))} {(fromℕ 3 * ε) * h}
          (*-mono-≤ˡ 0≤ε (+-mono-≤ (h + h) pp))
          (≤-reflexive (solve 2 (λ ε h → ε :* (h :+ (h :+ h)) := ((con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0)))) :* ε) :* h) refl ε h)))))

-- 1/[1+ K ] ≤ s and  t * s ≤ B  give  t ≤ (K + 1) * B  for t ≥ 0
div-bound : ∀ {t s B K} → 0# ≤ t → 1/[1+ K ] ≤ s → (t * s) ≤ B → t ≤ (fromℕ (suc K) * B)
div-bound {t} {s} {B} {K} 0≤t c≤s ts≤B =
  ≤-trans {t} {fromℕ (suc K) * (1/[1+ K ] * t)} {fromℕ (suc K) * B}
    (≤-reflexive (sym (trans (sym (*-assoc (fromℕ (suc K)) 1/[1+ K ] t)) (trans (*-cong (1/[1+]-inverse K) refl) (*-identityˡ t)))))
    (*-mono-≤ˡ (0≤fromℕ (suc K))
       (≤-trans {1/[1+ K ] * t} {s * t} {B} (*-mono-≤-nonneg 0≤t c≤s) (≤-respˡ-≈ (*-comm t s) ts≤B)))

module _ {l u : A} where

  -- a point of [ l , u ] at distance exactly h from y
  point : ∀ {h y} → 0# < h → (l + h) < (u - h) → y ∈[ l , u ] →
          Σ[ z ∈ A ] (z ∈[ l , u ] × (∣ z - y ∣ ≈ h))
  point {h} {y} 0<h lu y∈ = [ left , right ]′ (cotrans lu y)
    where
    0≤h : 0# ≤ h
    0≤h = <⇒≤ 0<h

    left : (l + h) < y → Σ[ z ∈ A ] (z ∈[ l , u ] × (∣ z - y ∣ ≈ h))
    left p = (y - h) , mk∈ lo hi , trans (∣∣-cong e) (trans (∣-x∣≈∣x∣ h) (abs-≈ 0≤h))
      where
      e : ((y - h) - y) ≈ (- h)
      e = solve 2 (λ y h → (y :- h) :- y := :- h) refl y h

      lo : l ≤ (y - h)
      lo = 0≤-⇒≤ {l} {y - h} (≤-respʳ-≈ (solve 3 (λ y l h → y :- (l :+ h) := (y :- h) :- l) refl y l h)
                                 (<⇒≤ (Equivalence.to y<x⇔0<x-y p)))

      hi : (y - h) ≤ u
      hi = ≤-trans {y - h} {y} {u} (0≤-⇒≤ {y - h} {y} (≤-respʳ-≈ (solve 2 (λ y h → h := y :- (y :- h)) refl y h) 0≤h))
             (_∈[_,_].hi y∈)

    right : y < (u - h) → Σ[ z ∈ A ] (z ∈[ l , u ] × (∣ z - y ∣ ≈ h))
    right p = (y + h) , mk∈ lo hi , trans (∣∣-cong e) (abs-≈ 0≤h)
      where
      e : ((y + h) - y) ≈ h
      e = solve 2 (λ y h → (y :+ h) :- y := h) refl y h

      lo : l ≤ (y + h)
      lo = ≤-trans {l} {y} {y + h} (_∈[_,_].lo y∈) (≤-addʳ 0≤h)

      hi : (y + h) ≤ u
      hi = 0≤-⇒≤ {y + h} {u} (≤-respʳ-≈ (solve 3 (λ u h y → (u :- h) :- y := u :- (y :+ h)) refl u h y)
                                (<⇒≤ (Equivalence.to y<x⇔0<x-y p)))

derivative⇒uc′ : IsArchimedean → ∀ {l u f f′} → l < u → IsDerivative l u f f′ → IsUniformlyContinuous l u f′
derivative⇒uc′ arch {l} {u} {f} {f′} l<u D = record { ω = λ n → M n ⊗ 1 ; est = est }
  where
  open IsDerivative D renaming (ω to ωD; est to estD)

  Kb : Σ[ K ∈ ℕ ] (1/[1+ K ] ≤ (u - l))
  Kb = small-ℕ arch (Equivalence.to y<x⇔0<x-y l<u)

  K : ℕ
  K = proj₁ Kb

  M : ℕ → ℕ
  M n = (K ⊗ 2) ℕ.+ (ωD (n ⊗ 2) ⊗ 1)

  est : ∀ n x y → x ∈[ l , u ] → y ∈[ l , u ] → ∣ x - y ∣ ≤ 1/[1+ M n ⊗ 1 ] →
        ∣ f′ x - f′ y ∣ ≤ 1/[1+ n ]
  est n x y x∈ y∈ hxy = ≤-respʳ-≈ (1/[1+]-⊗ n 2) (go (proj₁ pt) (proj₁ (proj₂ pt)) (proj₂ (proj₂ pt)))
    where
    m : ℕ
    m = n ⊗ 2

    ε h τ τ₂ e : A
    ε  = 1/[1+ m ]
    h  = 1/[1+ M n ]
    τ  = 1/[1+ M n ⊗ 1 ]
    τ₂ = 1/[1+ ωD m ⊗ 1 ]
    e  = 1/[1+ ωD m ]

    0<h : 0# < h
    0<h = 0<1/[1+] (M n)

    0≤h : 0# ≤ h
    0≤h = <⇒≤ 0<h

    0≤ε : 0# ≤ ε
    0≤ε = <⇒≤ (0<1/[1+] m)

    p : A
    p = ∣ y - x ∣

    0≤p : 0# ≤ p
    0≤p = 0≤∣x∣ (y - x)

    pτ : p ≤ τ
    pτ = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x y) hxy

    pp : (p + p) ≤ h
    pp = ≤-respʳ-≈ (1/[1+]-half (M n)) (+-mono-≤-≤ pτ pτ)

    p≤h : p ≤ h
    p≤h = ≤-trans {p} {p + p} {h} (≤-addʳ 0≤p) pp

    h≤τ₂ : h ≤ τ₂
    h≤τ₂ = shrink-ʳ (K ⊗ 2) (ωD m ⊗ 1) {h} ≤-refl

    τ₂≤e : τ₂ ≤ e
    τ₂≤e = ≤-trans {τ₂} {τ₂ + τ₂} {e} (≤-addʳ (<⇒≤ (0<1/[1+] (ωD m ⊗ 1)))) (≤-reflexive (1/[1+]-half (ωD m)))

    h≤1/K : h ≤ 1/[1+ K ⊗ 2 ]
    h≤1/K = shrink-ˡ (K ⊗ 2) (ωD m ⊗ 1) {h} ≤-refl

    h3≤K : ((h + h) + h) ≤ 1/[1+ K ]
    h3≤K = ≤-trans {(h + h) + h} {fromℕ 3 * 1/[1+ K ⊗ 2 ]} {1/[1+ K ]}
             (≤-trans {(h + h) + h} {fromℕ 3 * h} {fromℕ 3 * 1/[1+ K ⊗ 2 ]}
               (≤-reflexive (solve 1 (λ h → (h :+ h) :+ h := (con (+ 1) :+ (con (+ 1) :+ (con (+ 1) :+ con (+ 0)))) :* h) refl h))
               (*-mono-≤ˡ (0≤fromℕ 3) h≤1/K))
             (≤-reflexive (1/[1+]-⊗ K 2))

    h3≤ : ((h + h) + h) ≤ (u - l)
    h3≤ = ≤-trans {(h + h) + h} {1/[1+ K ]} {u - l} h3≤K (proj₂ Kb)

    h≤gap : h ≤ ((u - l) - (h + h))
    h≤gap = 0≤-⇒≤ {h} {(u - l) - (h + h)}
              (≤-respʳ-≈ (solve 3 (λ u l h → (u :- l) :- ((h :+ h) :+ h) := ((u :- l) :- (h :+ h)) :- h) refl u l h)
                         (≤⇒0≤- h3≤))

    -- 3 h ≤ u - l, so  l + h < u - h
    lu : (l + h) < (u - h)
    lu = Equivalence.from (y<x⇔0<x-y {u - h} {l + h})
           (<-≤-trans {0#} {h} {(u - h) - (l + h)} 0<h
              (≤-trans {h} {(u - l) - (h + h)} {(u - h) - (l + h)} h≤gap
                (≤-reflexive (solve 3 (λ u l h → (u :- l) :- (h :+ h) := (u :- h) :- (l :+ h)) refl u l h))))

    go : ∀ z → z ∈[ l , u ] → ∣ z - y ∣ ≈ h → ∣ f′ x - f′ y ∣ ≤ (fromℕ 3 * ε)
    go z z∈ zy = finish {∣ f′ x - f′ y ∣} {h} {p} {ε} 0<h 0≤ε pp bound
      where
      Pb : ∣ z - x ∣ ≤ (h + p)
      Pb = ∣∣≤-resp-≈ (solve 3 (λ z y x → (z :- y) :+ (y :- x) := z :- x) refl z y x)
             (∣+∣≤ {z - y} {y - x} {h} {p} (≤-reflexive zy) ≤-refl)

      -- the three closeness conditions
      n₁ : ∣ x - z ∣ ≤ e
      n₁ = ≤-trans {∣ x - z ∣} {τ₂ + τ₂} {e}
             (≤-trans {∣ x - z ∣} {h + h} {τ₂ + τ₂}
               (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ z x) (≤-trans {∣ z - x ∣} {h + p} {h + h} Pb (+-mono-≤ˡ h p≤h)))
               (+-mono-≤-≤ h≤τ₂ h≤τ₂))
             (≤-reflexive (1/[1+]-half (ωD m)))

      n₂ : ∣ x - y ∣ ≤ e
      n₂ = ≤-trans {∣ x - y ∣} {τ₂} {e}
             (≤-trans {∣ x - y ∣} {h} {τ₂} (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ y x) p≤h) h≤τ₂) τ₂≤e

      n₃ : ∣ y - z ∣ ≤ e
      n₃ = ≤-trans {∣ y - z ∣} {τ₂} {e}
             (≤-trans {∣ y - z ∣} {h} {τ₂} (≤-reflexive (trans (∣x-y∣≈∣y-x∣ y z) zy)) h≤τ₂) τ₂≤e

      E1 : ∣ (f z - f x) - (f′ x * (z - x)) ∣ ≤ (ε * ∣ z - x ∣)
      E1 = estD m x z x∈ z∈ n₁

      E3 : ∣ (f y - f x) - (f′ x * (y - x)) ∣ ≤ (ε * p)
      E3 = estD m x y x∈ y∈ n₂

      E2 : ∣ (f z - f y) - (f′ y * (z - y)) ∣ ≤ (ε * ∣ z - y ∣)
      E2 = estD m y z y∈ z∈ n₃

      comb : ∣ (f′ x - f′ y) * (z - y) ∣ ≤ (((ε * p) + (ε * ∣ z - y ∣)) + (ε * ∣ z - x ∣))
      comb = ∣∣≤-resp-≈
               (solve 8 (λ fy fx fz px py y x z →
                           (((fy :- fx) :- px :* (y :- x)) :+ ((fz :- fy) :- py :* (z :- y))) :- ((fz :- fx) :- px :* (z :- x))
                           := (px :- py) :* (z :- y))
                  refl (f y) (f x) (f z) (f′ x) (f′ y) y x z)
               (∣-∣≤ (∣+∣≤ E3 E2) E1)

      bound : (∣ f′ x - f′ y ∣ * h) ≤ (((ε * p) + (ε * h)) + (ε * (h + p)))
      bound = ≤-trans {∣ f′ x - f′ y ∣ * h} {((ε * p) + (ε * ∣ z - y ∣)) + (ε * ∣ z - x ∣)} {((ε * p) + (ε * h)) + (ε * (h + p))}
                (≤-trans {∣ f′ x - f′ y ∣ * h} {∣ (f′ x - f′ y) * (z - y) ∣} {((ε * p) + (ε * ∣ z - y ∣)) + (ε * ∣ z - x ∣)}
                   (≤-reflexive (trans (*-cong refl (sym zy)) (sym (∣x*y∣≈∣x∣*∣y∣ (f′ x - f′ y) (z - y)))))
                   comb)
                (+-mono-≤-≤ (+-mono-≤ˡ (ε * p) (*-mono-≤ˡ 0≤ε (≤-reflexive zy))) (*-mono-≤ˡ 0≤ε Pb))

    pt : Σ[ z ∈ A ] (z ∈[ l , u ] × (∣ z - y ∣ ≈ h))
    pt = point 0<h lu y∈

derivative⇒bounded : IsArchimedean → ∀ {l u f f′} → l < u → IsDerivative l u f f′ →
                     Σ[ K ∈ ℕ ] (∀ x → x ∈[ l , u ] → ∣ f′ x ∣ ≤ fromℕ K)
derivative⇒bounded arch l<u D = uc⇒bounded arch (<⇒≤ l<u) (derivative⇒uc′ arch l<u D)

derivative⇒uc : IsArchimedean → ∀ {l u f f′} → l < u → IsDerivative l u f f′ → IsUniformlyContinuous l u f
derivative⇒uc arch l<u D =
  lip⇒uc (proj₁ (derivative⇒bounded arch l<u D))
         (derivative⇒lip (proj₁ (derivative⇒bounded arch l<u D)) D (proj₂ (derivative⇒bounded arch l<u D)))

derivative⇒bounded-f : IsArchimedean → ∀ {l u f f′} → l < u → IsDerivative l u f f′ →
                       Σ[ K ∈ ℕ ] (∀ x → x ∈[ l , u ] → ∣ f x ∣ ≤ fromℕ K)
derivative⇒bounded-f arch l<u D = uc⇒bounded arch (<⇒≤ l<u) (derivative⇒uc arch l<u D)
