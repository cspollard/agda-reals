{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cauchy's functional equation G (x + y) = G x + G y on a box, for a
-- uniformly continuous G (Cauchy 1821, Cours d'analyse, ch. V; Aczél,
-- Lectures on Functional Equations and Their Applications, 1966, ch. 2),
-- over an Archimedean ordered Heyting field: G is linear on the box.
--
--   additive⇒linear₁   in one variable, on [ - r , r ] with 0 < r:
--                      G x = (r⁻¹ · G r) · x
--   additive⇒linear    in d variables, on [ - r , r ]ᵈ:
--                      G x = Σᵢ<d (r⁻¹ · G (r eᵢ)) · xᵢ
--
-- Additivity is only assumed where x, y and x + y are all in the box.
-- As G is uniformly continuous it respects ≈ on the box (in d variables,
-- ≈ on the first d coordinates).  In one variable G (k·h) = (r⁻¹·G r)·k·h
-- at the grid points h = r/(n+1), and every x is within h of one of them;
-- the split is made under a double negation, inside a ≤ goal, so no
-- constructive floor is needed.  In d variables x is split into its
-- coordinates; the partial sums stay in the box.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Continuity.Additive
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (DoubleNegation)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; 0≤fromℕ; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F
  using (_⊗_; 0≤1/[1+]; 1/[1+]-⊗; 1/[1+]-half; shrink-ˡ; shrink-ʳ; bound-ℕ; fromℕ≤suc)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-cong<; Σ-zero; Σ-δ; δ; δ-refl; δ-≢)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_]; mk∈)
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Continuity.Box F L using (Point; _∈ᴮ[_,_]; Close; IsUniformlyContinuousᴮ)
open import Data.Real.Abstract.Inverse F L using (≤0-approx)
open import Data.Real.Abstract.Order.Properties using (≤⊎>-¬¬; ¬¬-≤)

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

------------------------------------------------------------------------
-- Preliminaries

private
  -- Equality is stable, since it is tight.
  ≈-stable : ∀ {u v} → DoubleNegation (u ≈ v) → u ≈ v
  ≈-stable h = ≤-antisym′ (¬¬-≤ isPseudoOrder h ≤-reflexive)
                          (¬¬-≤ isPseudoOrder h (λ e → ≤-reflexive (sym e)))

  -- In an Archimedean field, u within every 1/(n+1) of v is v.
  close⇒≈ : IsArchimedean → ∀ {u v} → (∀ n → ∣ u - v ∣ ≤ 1/[1+ n ]) → u ≈ v
  close⇒≈ arch {u} {v} h =
    ≤-antisym′ (below u v (∣∣≤-lower d≤0))
               (below v u (≤-respˡ-≈ (solve 2 (λ u v → :- (u :- v) := v :- u) refl u v) (∣∣≤-upper d≤0)))
    where
    d≤0 : ∣ u - v ∣ ≤ 0#
    d≤0 = ≤0-approx arch h

    below : ∀ s t → (s - t) ≤ 0# → s ≤ t
    below s t h = +-reflects-≤ (- t) (≤-respʳ-≈ (sym (-‿inverseʳ t)) h)

  ≈⇒close : ∀ {u v ε} → u ≈ v → 0# ≤ ε → ∣ u - v ∣ ≤ ε
  ≈⇒close {u} {v} e = ≈0⇒∣∣≤ (trans (+-cong e refl) (-‿inverseʳ v))

  ∈-resp : ∀ {x y l u} → x ≈ y → x ∈[ l , u ] → y ∈[ l , u ]
  ∈-resp e x∈ = mk∈ (≤-respʳ-≈ e (_∈[_,_].lo x∈)) (≤-respˡ-≈ e (_∈[_,_].hi x∈))

  0∈ : ∀ {r} → 0# < r → 0# ∈[ - r , r ]
  0∈ {r} 0<r = mk∈ (≤-respʳ-≈ -0≈0 (-‿anti-≤ (<⇒≤ 0<r))) (<⇒≤ 0<r)

  r∈ : ∀ {r} → 0# < r → r ∈[ - r , r ]
  r∈ 0<r = mk∈ (≤-trans (_∈[_,_].lo (0∈ 0<r)) (<⇒≤ 0<r)) ≤-refl

  x≈x+x⇒x≈0 : ∀ {x} → x ≈ (x + x) → x ≈ 0#
  x≈x+x⇒x≈0 {x} e =
    trans (sym (x+y-y≈x x x)) (trans (+-cong (sym e) refl) (-‿inverseʳ x))

------------------------------------------------------------------------
-- One variable

private
  module One {r} (0<r : 0# < r) (arch : IsArchimedean) (G : A → A)
             (uc : IsUniformlyContinuous (- r) r G)
             (add : ∀ x y → x ∈[ - r , r ] → y ∈[ - r , r ] → (x + y) ∈[ - r , r ] →
                    G (x + y) ≈ (G x + G y)) where

    open IsUniformlyContinuous uc

    ri c : A
    ri = r ⁻¹[ 0<⇒#0 0<r ]
    c  = ri * G r

    resp : ∀ {x y} → x ∈[ - r , r ] → y ∈[ - r , r ] → x ≈ y → G x ≈ G y
    resp x∈ y∈ e = close⇒≈ arch (λ n → est n _ _ x∈ y∈ (≈⇒close e (0≤1/[1+] (ω n))))

    G0 : G 0# ≈ 0#
    G0 = x≈x+x⇒x≈0
      (trans (resp (0∈ 0<r) 0+0∈ (sym (+-identityˡ 0#)))
             (add 0# 0# (0∈ 0<r) (0∈ 0<r) 0+0∈))
      where
      0+0∈ : (0# + 0#) ∈[ - r , r ]
      0+0∈ = ∈-resp (sym (+-identityˡ 0#)) (0∈ 0<r)

    neg∈ : ∀ {x} → x ∈[ - r , r ] → (- x) ∈[ - r , r ]
    neg∈ x∈ = mk∈ (-‿anti-≤ (_∈[_,_].hi x∈))
                  (≤-respʳ-≈ (-‿involutive r) (-‿anti-≤ (_∈[_,_].lo x∈)))

    G-neg : ∀ {x} → x ∈[ - r , r ] → G (- x) ≈ (- G x)
    G-neg {x} x∈ =
      trans (solve 2 (λ a b → b := (a :+ b) :- a) refl (G x) (G (- x)))
      (trans (+-cong sum≈0 refl) (+-identityˡ (- G x)))
      where
      x-x∈ : (x + (- x)) ∈[ - r , r ]
      x-x∈ = ∈-resp (sym (-‿inverseʳ x)) (0∈ 0<r)

      sum≈0 : (G x + G (- x)) ≈ 0#
      sum≈0 = trans (sym (add x (- x) x∈ (neg∈ x∈) x-x∈))
                    (trans (resp x-x∈ (0∈ 0<r) (-‿inverseʳ x)) G0)

    nonneg∈ : ∀ {x} → 0# ≤ x → x ≤ r → x ∈[ - r , r ]
    nonneg∈ 0≤x x≤r = mk∈ (≤-trans (_∈[_,_].lo (0∈ 0<r)) 0≤x) x≤r

    -- Additivity along the multiples of h that stay in the box.
    G-mult : ∀ {h} → 0# ≤ h → ∀ k → (fromℕ k * h) ≤ r → G (fromℕ k * h) ≈ (fromℕ k * G h)
    G-mult {h} 0≤h zero    le =
      trans (resp (nonneg∈ (0≤*0≤ (0≤fromℕ 0) 0≤h) le) (0∈ 0<r) (zeroˡ h))
            (trans G0 (sym (zeroˡ (G h))))
    G-mult {h} 0≤h (suc k) le =
      trans (resp sk∈ sum∈ split)
      (trans (add h (fromℕ k * h) h∈ k∈ sum∈)
      (trans (+-cong refl (G-mult 0≤h k k≤r))
             (solve 2 (λ N g → g :+ (N :* g) := (con (+ 1) :+ N) :* g) refl (fromℕ k) (G h))))
      where
      0≤kh : 0# ≤ (fromℕ k * h)
      0≤kh = 0≤*0≤ (0≤fromℕ k) 0≤h

      split : (fromℕ (suc k) * h) ≈ (h + (fromℕ k * h))
      split = solve 2 (λ N h → (con (+ 1) :+ N) :* h := h :+ (N :* h)) refl (fromℕ k) h

      k≤r : (fromℕ k * h) ≤ r
      k≤r = ≤-trans (*-mono-≤-nonneg 0≤h (fromℕ≤suc k)) le

      h≤r : h ≤ r
      h≤r = ≤-trans (x≤x+y 0≤kh) (≤-respˡ-≈ split le)

      sk∈ : (fromℕ (suc k) * h) ∈[ - r , r ]
      sk∈ = nonneg∈ (0≤*0≤ (0≤fromℕ (suc k)) 0≤h) le

      sum∈ : (h + (fromℕ k * h)) ∈[ - r , r ]
      sum∈ = ∈-resp split sk∈

      h∈ : h ∈[ - r , r ]
      h∈ = nonneg∈ 0≤h h≤r

      k∈ : (fromℕ k * h) ∈[ - r , r ]
      k∈ = nonneg∈ 0≤kh k≤r

    -- The grid of step r/(N+1).
    step : ℕ → A
    step N = r * 1/[1+ N ]

    0≤step : ∀ N → 0# ≤ step N
    0≤step N = 0≤*0≤ (<⇒≤ 0<r) (0≤1/[1+] N)

    top : ∀ N → (fromℕ (suc N) * step N) ≈ r
    top N =
      trans (solve 3 (λ n r i → n :* (r :* i) := r :* (n :* i)) refl (fromℕ (suc N)) r (1/[1+ N ]))
            (trans (*-cong refl (1/[1+]-inverse N)) (*-identityʳ r))

    grid≤r : ∀ N k → k ℕ.≤ suc N → (fromℕ k * step N) ≤ r
    grid≤r N k k≤ = ≤-respʳ-≈ (top N) (*-mono-≤-nonneg (0≤step N) (fromℕ-mono-≤ k≤))

    grid∈ : ∀ N k → k ℕ.≤ suc N → (fromℕ k * step N) ∈[ - r , r ]
    grid∈ N k k≤ = nonneg∈ (0≤*0≤ (0≤fromℕ k) (0≤step N)) (grid≤r N k k≤)

    grid-val : ∀ N k → k ℕ.≤ suc N → G (fromℕ k * step N) ≈ (c * (fromℕ k * step N))
    grid-val N k k≤ = trans (G-mult (0≤step N) k (grid≤r N k k≤)) (sym value)
      where
      h n i K Gh : A
      h  = step N
      n  = fromℕ (suc N)
      i  = 1/[1+ N ]
      K  = fromℕ k
      Gh = G h

      Gr≈ : G r ≈ (n * Gh)
      Gr≈ = trans (resp (r∈ 0<r) (grid∈ N (suc N) ℕP.≤-refl) (sym (top N)))
                  (G-mult (0≤step N) (suc N) (grid≤r N (suc N) ℕP.≤-refl))

      value : (c * (K * h)) ≈ (K * Gh)
      value = trans (*-cong (*-cong refl Gr≈) refl)
        (trans (solve 6 (λ ri n g K r i → (ri :* (n :* g)) :* (K :* (r :* i))
                                        := (ri :* r) :* ((n :* i) :* (K :* g)))
                        refl ri n Gh K r i)
        (trans (*-cong (⁻¹-inverseˡ (0<⇒#0 0<r)) (*-cong (1/[1+]-inverse N) refl))
               (trans (*-identityˡ (1# * (K * Gh))) (*-identityˡ (K * Gh)))))

    -- x ∈ [0, K·h] is within h of one of 0, h, …, K·h (under ¬¬).
    locate : ∀ {h x} → 0# ≤ h → 0# ≤ x → ∀ K → x ≤ (fromℕ K * h) →
             DoubleNegation (Σ[ k ∈ ℕ ] (k ℕ.≤ K × ∣ x - (fromℕ k * h) ∣ ≤ h))
    locate {h} {x} 0≤h 0≤x zero x≤ esc =
      esc (0 , z≤n , ∣∣≤-resp-≈ (sym x-0h) (∣∣≤-intro (≤-trans x≤0 0≤h) (≤-trans -x≤0 0≤h)))
      where
      x≤0 : x ≤ 0#
      x≤0 = ≤-respʳ-≈ (zeroˡ h) x≤

      -x≤0 : (- x) ≤ 0#
      -x≤0 = ≤-respʳ-≈ -0≈0 (-‿anti-≤ 0≤x)

      x-0h : (x - (fromℕ 0 * h)) ≈ x
      x-0h = solve 2 (λ x h → x :- (con (+ 0) :* h) := x) refl x h
    locate {h} {x} 0≤h 0≤x (suc K) x≤ esc =
      ≤⊎>-¬¬ isPseudoOrder x (fromℕ K * h) λ
        { (inj₁ x≤Kh) → locate 0≤h 0≤x K x≤Kh
                          (λ { (k , k≤ , d) → esc (k , ℕP.m≤n⇒m≤1+n k≤ , d) })
        ; (inj₂ Kh<x) → esc (K , ℕP.n≤1+n K , ∣∣≤-intro upper (lower Kh<x)) }
      where
      upper : (x - (fromℕ K * h)) ≤ h
      upper = ≤-shift⁻¹ (≤-respʳ-≈ (solve 2 (λ N h → (con (+ 1) :+ N) :* h := (N :* h) :+ h)
                                            refl (fromℕ K) h) x≤)

      lower : (fromℕ K * h) < x → (- (x - (fromℕ K * h))) ≤ h
      lower Kh<x = ≤-respˡ-≈ (solve 2 (λ x t → t :- x := :- (x :- t)) refl x (fromℕ K * h))
                             (≤-trans (≤⇒-≤0 (<⇒≤ Kh<x)) 0≤h)

    linear-nonneg : ∀ {x} → 0# ≤ x → x ≤ r → G x ≈ (c * x)
    linear-nonneg {x} 0≤x x≤r = close⇒≈ arch near
      where
      near : ∀ m → ∣ G x - (c * x) ∣ ≤ 1/[1+ m ]
      near m = ¬¬-≤ isPseudoOrder (locate (0≤step N) 0≤x (suc N) x≤top) go
        where
        m′ B R j N : ℕ
        m′ = m ⊗ 1
        B  = proj₁ (bound-ℕ arch ∣ c ∣)
        R  = proj₁ (bound-ℕ arch r)
        j  = ω m′ ℕ.+ (m′ ⊗ B)
        N  = j ⊗ R

        h : A
        h = step N

        x≤top : x ≤ (fromℕ (suc N) * h)
        x≤top = ≤-respʳ-≈ (sym (top N)) x≤r

        r≤R : r ≤ fromℕ (suc R)
        r≤R = ≤-trans (proj₂ (bound-ℕ arch r)) (fromℕ≤suc R)

        h≤j : h ≤ 1/[1+ j ]
        h≤j = ≤-respʳ-≈ (1/[1+]-⊗ j R) (*-mono-≤-nonneg (0≤1/[1+] N) r≤R)

        c≤B : ∣ c ∣ ≤ fromℕ (suc B)
        c≤B = ≤-trans (proj₂ (bound-ℕ arch ∣ c ∣)) (fromℕ≤suc B)

        ch≤ : (∣ c ∣ * h) ≤ 1/[1+ m′ ]
        ch≤ = ≤-trans (*-mono-≤-nonneg (0≤step N) c≤B)
                (≤-respʳ-≈ (1/[1+]-⊗ m′ B)
                  (*-mono-≤ˡ (0≤fromℕ (suc B)) (shrink-ʳ (ω m′) (m′ ⊗ B) h≤j)))

        go : Σ[ k ∈ ℕ ] (k ℕ.≤ suc N × ∣ x - (fromℕ k * h) ∣ ≤ h) →
             ∣ G x - (c * x) ∣ ≤ 1/[1+ m ]
        go (k , k≤ , d) = ≤-respʳ-≈ (1/[1+]-half m) (∣-∣-tri first second)
          where
          t : A
          t = fromℕ k * h

          first : ∣ G x - G t ∣ ≤ 1/[1+ m′ ]
          first = est m′ x t (nonneg∈ 0≤x x≤r) (grid∈ N k k≤)
                      (≤-trans d (shrink-ˡ (ω m′) (m′ ⊗ B) h≤j))

          factor : (c * (t - x)) ≈ (G t - (c * x))
          factor = trans (solve 3 (λ c t x → c :* (t :- x) := (c :* t) :- (c :* x)) refl c t x)
                         (+-cong (sym (grid-val N k k≤)) refl)

          second : ∣ G t - (c * x) ∣ ≤ 1/[1+ m′ ]
          second = ∣∣≤-resp-≈ factor
            (≤-trans (∣*∣≤ (≤-refl {∣ c ∣}) (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ x t) d)) ch≤)

    linear : ∀ x → x ∈[ - r , r ] → G x ≈ (c * x)
    linear x x∈ = ≈-stable (λ esc →
      ≤⊎>-¬¬ isPseudoOrder x 0# λ
        { (inj₁ x≤0) → esc (negative x≤0)
        ; (inj₂ 0<x) → esc (linear-nonneg (<⇒≤ 0<x) (_∈[_,_].hi x∈)) })
      where
      negative : x ≤ 0# → G x ≈ (c * x)
      negative x≤0 =
        trans (resp x∈ (neg∈ (neg∈ x∈)) (sym (-‿involutive x)))
        (trans (G-neg (neg∈ x∈))
        (trans (-‿cong (linear-nonneg (≤-respˡ-≈ -0≈0 (-‿anti-≤ x≤0))
                                      (_∈[_,_].hi (neg∈ x∈))))
               (solve 2 (λ c x → :- (c :* (:- x)) := c :* x) refl c x)))

additive⇒linear₁ :
  ∀ {r} (0<r : 0# < r) → IsArchimedean → (G : A → A) → IsUniformlyContinuous (- r) r G →
  (∀ x y → x ∈[ - r , r ] → y ∈[ - r , r ] → (x + y) ∈[ - r , r ] → G (x + y) ≈ (G x + G y)) →
  ∀ x → x ∈[ - r , r ] → G x ≈ (((r ⁻¹[ 0<⇒#0 0<r ]) * G r) * x)

additive⇒linear₁ 0<r arch G uc add = One.linear 0<r arch G uc add

------------------------------------------------------------------------
-- Several variables

private
  δ-sym : ∀ i j → δ i j ≈ δ j i
  δ-sym zero    zero    = refl
  δ-sym zero    (suc j) = refl
  δ-sym (suc i) zero    = refl
  δ-sym (suc i) (suc j) = δ-sym i j

  module Many {r} (0<r : 0# < r) (arch : IsArchimedean) (d : ℕ) (G : Point → A)
              (uc : IsUniformlyContinuousᴮ d (λ _ → - r) (λ _ → r) G)
              (add : ∀ x y → _∈ᴮ[_,_] {d} x (λ _ → - r) (λ _ → r) →
                     _∈ᴮ[_,_] {d} y (λ _ → - r) (λ _ → r) →
                     _∈ᴮ[_,_] {d} (λ i → x i + y i) (λ _ → - r) (λ _ → r) →
                     G (λ i → x i + y i) ≈ (G x + G y)) where

    open IsUniformlyContinuousᴮ uc

    Box : Point → Set ℓ₃
    Box x = _∈ᴮ[_,_] {d} x (λ _ → - r) (λ _ → r)

    Box-resp : ∀ {x y} → (∀ i → x i ≈ y i) → Box x → Box y
    Box-resp e x∈ i i<d = ∈-resp (e i) (x∈ i i<d)

    -- G sees only the first d coordinates, up to ≈.
    resp : ∀ {x y} → Box x → Box y → (∀ i → i ℕ.< d → x i ≈ y i) → G x ≈ G y
    resp x∈ y∈ e =
      close⇒≈ arch (λ n → est n _ _ x∈ y∈ (λ i i<d → ≈⇒close (e i i<d) (0≤1/[1+] (ω n))))

    zero∈ : Box (λ _ → 0#)
    zero∈ i _ = 0∈ 0<r

    G0 : G (λ _ → 0#) ≈ 0#
    G0 = x≈x+x⇒x≈0
      (trans (resp zero∈ 0+0∈ (λ _ _ → sym (+-identityˡ 0#)))
             (add (λ _ → 0#) (λ _ → 0#) zero∈ zero∈ 0+0∈))
      where
      0+0∈ : Box (λ _ → 0# + 0#)
      0+0∈ = Box-resp (λ _ → sym (+-identityˡ 0#)) zero∈

    -- t times the i-th unit vector.
    axis : ℕ → A → Point
    axis i t j = δ j i * t

    axis-cases : ∀ i j → (∀ t → axis i t j ≈ t) ⊎ (∀ t → axis i t j ≈ 0#)
    axis-cases i j with j ℕP.≟ i
    ... | yes ≡.refl = inj₁ (λ t → trans (*-cong (δ-refl j) refl) (*-identityˡ t))
    ... | no  j≢i    = inj₂ (λ t → trans (*-cong (δ-≢ j≢i) refl) (zeroˡ t))

    axis∈ : ∀ i {t} → t ∈[ - r , r ] → Box (axis i t)
    axis∈ i {t} t∈ j _ with axis-cases i j
    ... | inj₁ e = ∈-resp (sym (e t)) t∈
    ... | inj₂ e = ∈-resp (sym (e t)) (0∈ 0<r)

    axis-close : ∀ i {s t ε} → ∣ s - t ∣ ≤ ε → ∀ j → ∣ axis i s j - axis i t j ∣ ≤ ε
    axis-close i {s} {t} h j with axis-cases i j
    ... | inj₁ e = ∣∣≤-resp-≈ (+-cong (sym (e s)) (-‿cong (sym (e t)))) h
    ... | inj₂ e = ≈⇒close (trans (e s) (sym (e t))) (0≤bound h)

    along : ℕ → A → A
    along i t = G (axis i t)

    along-uc : ∀ i → IsUniformlyContinuous (- r) r (along i)
    along-uc i = record
      { ω   = ω
      ; est = λ n s t s∈ t∈ h →
          est n (axis i s) (axis i t) (axis∈ i s∈) (axis∈ i t∈) (λ j _ → axis-close i h j)
      }

    along-add : ∀ i s t → s ∈[ - r , r ] → t ∈[ - r , r ] → (s + t) ∈[ - r , r ] →
                along i (s + t) ≈ (along i s + along i t)
    along-add i s t s∈ t∈ st∈ =
      trans (resp (axis∈ i st∈) sum∈ (λ j _ → distribˡ (δ j i) s t))
            (add (axis i s) (axis i t) (axis∈ i s∈) (axis∈ i t∈) sum∈)
      where
      sum∈ : Box (λ j → axis i s j + axis i t j)
      sum∈ = Box-resp (λ j → distribˡ (δ j i) s t) (axis∈ i st∈)

    ri : A
    ri = r ⁻¹[ 0<⇒#0 0<r ]

    along-linear : ∀ i t → t ∈[ - r , r ] → along i t ≈ ((ri * along i r) * t)
    along-linear i = One.linear 0<r arch (along i) (along-uc i) (along-add i)

    linear : ∀ x → Box x →
             G x ≈ (Σ[< d ] (λ i → (ri * G (λ j → r * δ i j)) * x i))
    linear x x∈ =
      trans (resp x∈ (partial∈ d) (λ j j<d → sym (below d j j<d)))
      (trans (partial-sum d ℕP.≤-refl) (Σ-cong< d term))
      where
      -- The first k coordinates of x.
      partial : ℕ → Point
      partial k j = Σ[< k ] (λ i → δ j i * x i)

      below : ∀ k j → j ℕ.< k → partial k j ≈ x j
      below k j j<k = Σ-δ k j x j<k

      above : ∀ k j → k ℕ.≤ j → partial k j ≈ 0#
      above k j k≤j =
        trans (Σ-cong< k (λ i i<k → trans (*-cong (δ-≢ (j≢ i<k)) refl) (zeroˡ (x i)))) (Σ-zero k)
        where
        j≢ : ∀ {i} → i ℕ.< k → j ≡.≢ i
        j≢ i<k e = ℕP.<⇒≢ (ℕP.<-≤-trans i<k k≤j) (≡.sym e)

      partial∈ : ∀ k → Box (partial k)
      partial∈ k j j<d with j ℕP.<? k
      ... | yes j<k = ∈-resp (sym (below k j j<k)) (x∈ j j<d)
      ... | no  j≮k = ∈-resp (sym (above k j (ℕP.≮⇒≥ j≮k))) (0∈ 0<r)

      partial-sum : ∀ k → k ℕ.≤ d → G (partial k) ≈ (Σ[< k ] (λ i → along i (x i)))
      partial-sum zero    _   = G0
      partial-sum (suc k) k<d =
        trans (add (partial k) (axis k (x k)) (partial∈ k) (axis∈ k (x∈ k k<d)) (partial∈ (suc k)))
              (+-cong (partial-sum k (ℕP.<⇒≤ k<d)) refl)

      term : ∀ i → i ℕ.< d → along i (x i) ≈ ((ri * G (λ j → r * δ i j)) * x i)
      term i i<d = trans (along-linear i (x i) (x∈ i i<d)) (*-cong (*-cong refl unit) refl)
        where
        flip : ∀ j → axis i r j ≈ (r * δ i j)
        flip j = trans (*-comm (δ j i) r) (*-cong refl (δ-sym j i))

        unit : along i r ≈ G (λ j → r * δ i j)
        unit = resp (axis∈ i (r∈ 0<r)) (Box-resp flip (axis∈ i (r∈ 0<r))) (λ j _ → flip j)

additive⇒linear :
  ∀ {r} (0<r : 0# < r) → IsArchimedean → ∀ d (G : Point → A) →
  IsUniformlyContinuousᴮ d (λ _ → - r) (λ _ → r) G →
  (∀ x y → _∈ᴮ[_,_] {d} x (λ _ → - r) (λ _ → r) → _∈ᴮ[_,_] {d} y (λ _ → - r) (λ _ → r) →
           _∈ᴮ[_,_] {d} (λ i → x i + y i) (λ _ → - r) (λ _ → r) →
           G (λ i → x i + y i) ≈ (G x + G y)) →
  ∀ x → _∈ᴮ[_,_] {d} x (λ _ → - r) (λ _ → r) →
  G x ≈ (Σ[< d ] (λ i → ((r ⁻¹[ 0<⇒#0 0<r ]) * G (λ j → r * δ i j)) * x i))
additive⇒linear 0<r arch d G uc add = Many.linear 0<r arch d G uc add
