{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Cauchy product of absolutely convergent series:
--
--   cauchy f g n = Σ[ i ≤ n ] f i * g (n - i)
--
--   cauchy-product   IsAbsSummable f, IsAbsSummable g, Converges f l,
--                    Converges g m  give  Converges (cauchy f g) (l * m)
--
-- (Bishop–Bridges, Constructive Analysis, ch. 2 §5; Mertens/Cauchy.)
-- This is the one tool the addition formulas of the exponential, sine and
-- cosine need: the coefficient of the product series of two terms
-- sequences is a finite sum, and no double sum is ever manipulated.
--
-- Proof.  Let P N = Σ[< N ] f * Σ[< N ] g and C N = Σ[< N ] cauchy f g.
--   cauchy-partial   C N ≈ Σ[ i < N ] f i * Σ[< N ∸ i ] g        (induction on N)
--   hence            P N - C N ≈ Σ[ i < N ] f i * (Σ[< N ] g - Σ[< N ∸ i ] g).
-- For N = h + m with M ≤ h ≤ m split the sum at h.  For i < h,
-- N ∸ i ≥ h, so the second factor is at most T_g h in absolute value;
-- for i ≥ h it is at most B (a bound of Σ ∣ g ∣) while Σ[h ≤ i < N] ∣ f i ∣ ≤ T_f h:
--   ∣ P N - C N ∣ ≤ A * T_g h + T_f h * B.
-- Then ∣ P N - l * m ∣ ≤ T_f N * B + A * T_g N, and the moduli are combined
-- through a natural bound of A + A + B + B.
--
-- Also exports the generic weight/scaling helpers (cauchy-scaleˡ,
-- cauchy-scaleʳ, cauchy-weight, cancel) used to prove binomial identities
-- for the exp, sin and cos series.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Series.Product
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)
import Relation.Binary.PropositionalEquality.Core as ≡
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F hiding (x-y≤x)
open import Data.Real.Abstract.Archimedean F using (fromℕ; fromℕ-zero; fromℕ-+; IsArchimedean)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Series.Base F L
open import Data.Real.Abstract.Series.Convergence F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

  module EQ = SetoidReasoning setoid

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

cauchy : (ℕ → A) → (ℕ → A) → ℕ → A
cauchy f g n = Σ[< suc n ] (λ i → f i * g (n ℕ.∸ i))

cauchy-partial : ∀ f g N → (Σ[< N ] cauchy f g) ≈ (Σ[< N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g)))
cauchy-partial f g zero    = refl
cauchy-partial f g (suc N) = trans (+-cong (trans (cauchy-partial f g N) (sym h2)) refl) (sym h1)
  where
  pointwise : ∀ i → i ℕ.< suc N →
              (f i * (Σ[< suc N ℕ.∸ i ] g)) ≈ ((f i * (Σ[< N ℕ.∸ i ] g)) + (f i * g (N ℕ.∸ i)))
  pointwise i i<sN = trans (*-cong refl (Σ-≡ g (ℕP.+-∸-assoc 1 (ℕP.≤-pred i<sN))))
                           (proj₁ distrib (f i) (Σ[< N ℕ.∸ i ] g) (g (N ℕ.∸ i)))

  h1 : (Σ[< suc N ] (λ i → f i * (Σ[< suc N ℕ.∸ i ] g))) ≈
       ((Σ[< suc N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g))) + (Σ[< suc N ] (λ i → f i * g (N ℕ.∸ i))))
  h1 = trans (Σ-cong< (suc N) pointwise)
             (Σ-+ (λ i → f i * (Σ[< N ℕ.∸ i ] g)) (λ i → f i * g (N ℕ.∸ i)) (suc N))

  h2 : (Σ[< suc N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g))) ≈ (Σ[< N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g)))
  h2 = trans (+-cong refl (trans (*-cong refl (Σ-≡ g (ℕP.n∸n≡0 N))) (zeroʳ (f N))))
             (+-identityʳ (Σ[< N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g))))

cauchy-error : ∀ f g N →
  (((Σ[< N ] f) * (Σ[< N ] g)) - (Σ[< N ] cauchy f g)) ≈
  (Σ[< N ] (λ i → f i * ((Σ[< N ] g) - (Σ[< N ℕ.∸ i ] g))))
cauchy-error f g N = EQ.begin
  ((Σ[< N ] f) * (Σ[< N ] g)) - (Σ[< N ] cauchy f g)
    EQ.≈⟨ +-cong refl (-‿cong (cauchy-partial f g N)) ⟩
  ((Σ[< N ] f) * (Σ[< N ] g)) - (Σ[< N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g)))
    EQ.≈˘⟨ +-cong (Σ-*ʳ (Σ[< N ] g) f N) refl ⟩
  (Σ[< N ] (λ i → f i * (Σ[< N ] g))) - (Σ[< N ] (λ i → f i * (Σ[< N ℕ.∸ i ] g)))
    EQ.≈˘⟨ Σ-- (λ i → f i * (Σ[< N ] g)) (λ i → f i * (Σ[< N ℕ.∸ i ] g)) N ⟩
  Σ[< N ] (λ i → (f i * (Σ[< N ] g)) - (f i * (Σ[< N ℕ.∸ i ] g)))
    EQ.≈˘⟨ Σ-cong N (λ i → solve 3 (λ x y z → x :* (y :- z) := x :* y :- x :* z) refl (f i) (Σ[< N ] g) (Σ[< N ℕ.∸ i ] g)) ⟩
  Σ[< N ] (λ i → f i * ((Σ[< N ] g) - (Σ[< N ℕ.∸ i ] g)))
    EQ.∎

private
  module Est {f g : ℕ → A} (S : IsAbsSummable f) (R : IsAbsSummable g) where
    module SF = IsAbsSummable S
    module SG = IsAbsSummable R

    Af Bg : A
    Af = (Σ[< SF.M ] abs f) + SF.T SF.M
    Bg = (Σ[< SG.M ] abs g) + SG.T SG.M

    0≤Af : 0# ≤ Af
    0≤Af = 0≤+0≤ (0≤Σ-abs f SF.M) (0≤T S ℕP.≤-refl)

    0≤Bg : 0# ≤ Bg
    0≤Bg = 0≤+0≤ (0≤Σ-abs g SG.M) (0≤T R ℕP.≤-refl)

    x-y≤x : ∀ {x y} → 0# ≤ y → (x - y) ≤ x
    x-y≤x {x} {y} 0≤y = ≤-trans {x - y} {x - 0#} {x}
      (+-mono-≤ˡ x (-‿anti-≤ 0≤y))
      (≤-respʳ-≈ (trans (+-cong refl -0≈0) (+-identityʳ x)) ≤-refl)

    -- ∣ Σ[< N ] g - Σ[< N ∸ i ] g ∣ ≤ Bg
    w≤B : ∀ N i → ∣ (Σ[< N ] g) - (Σ[< N ℕ.∸ i ] g) ∣ ≤ Bg
    w≤B N i = ≤-trans {_} {(Σ[< N ] abs g) - (Σ[< N ℕ.∸ i ] abs g)} {Bg}
                (Σ-tail-∣∣≤ g {N ℕ.∸ i} {N} (ℕP.m∸n≤m N i))
                (≤-trans {_} {Σ[< N ] abs g} {Bg} (x-y≤x (0≤Σ-abs g (N ℕ.∸ i))) (partial-bound R N))

    -- ∣ Σ[< N ] g - Σ[< N ∸ i ] g ∣ ≤ T h  when i < h ≤ m, N = h + m
    w≤T : ∀ {h m i} → SG.M ℕ.≤ h → h ℕ.≤ m → i ℕ.< h →
          ∣ (Σ[< h ℕ.+ m ] g) - (Σ[< (h ℕ.+ m) ℕ.∸ i ] g) ∣ ≤ SG.T h
    w≤T {h} {m} {i} Mg≤h h≤m i<h =
      ≤-trans {_} {(Σ[< h ℕ.+ m ] abs g) - (Σ[< (h ℕ.+ m) ℕ.∸ i ] abs g)} {SG.T h}
        (Σ-tail-∣∣≤ g {(h ℕ.+ m) ℕ.∸ i} {h ℕ.+ m} (ℕP.m∸n≤m (h ℕ.+ m) i))
        (≤-trans {_} {SG.T ((h ℕ.+ m) ℕ.∸ i)} {SG.T h}
          (SG.tail (ℕP.≤-trans Mg≤h h≤N′) (ℕP.m∸n≤m (h ℕ.+ m) i))
          (SG.T-anti Mg≤h h≤N′))
      where
      h≤N′ : h ℕ.≤ ((h ℕ.+ m) ℕ.∸ i)
      h≤N′ = ℕP.≤-trans h≤m
               (ℕP.≤-trans (ℕP.≤-reflexive (≡.sym (ℕP.m+n∸m≡n h m)))
                           (ℕP.∸-monoʳ-≤ (h ℕ.+ m) (ℕP.<⇒≤ i<h)))

    core : ∀ h m → SF.M ℕ.≤ h → SG.M ℕ.≤ h → h ℕ.≤ m →
           ∣ (((Σ[< h ℕ.+ m ] f) * (Σ[< h ℕ.+ m ] g)) - (Σ[< h ℕ.+ m ] cauchy f g)) ∣ ≤
           ((Af * SG.T h) + (SF.T h * Bg))
    core h m Mf≤h Mg≤h h≤m = begin
      ∣ (((Σ[< N ] f) * (Σ[< N ] g)) - (Σ[< N ] cauchy f g)) ∣
        ≈⟨ ∣∣-cong (cauchy-error f g N) ⟩
      ∣ Σ[< N ] φ ∣
        ≤⟨ Σ-∣∣≤ φ N ⟩
      Σ[< N ] abs φ
        ≈⟨ Σ-cong N (λ i → ∣x*y∣≈∣x∣*∣y∣ (f i) ((Σ[< N ] g) - (Σ[< N ℕ.∸ i ] g))) ⟩
      Σ[< N ] ψ
        ≈⟨ Σ-split ψ h m ⟩
      (Σ[< h ] ψ) + (Σ[< m ] (λ j → ψ (h ℕ.+ j)))
        ≤⟨ +-mono-≤-≤ part1 part2 ⟩
      (Af * SG.T h) + (SF.T h * Bg)
        ∎
      where
      N : ℕ
      N = h ℕ.+ m

      φ ψ : ℕ → A
      φ i = f i * ((Σ[< N ] g) - (Σ[< N ℕ.∸ i ] g))
      ψ i = ∣ f i ∣ * ∣ (Σ[< N ] g) - (Σ[< N ℕ.∸ i ] g) ∣

      0≤Tg : 0# ≤ SG.T h
      0≤Tg = 0≤T R Mg≤h

      part1 : (Σ[< h ] ψ) ≤ (Af * SG.T h)
      part1 = begin
        Σ[< h ] ψ
          ≤⟨ Σ-mono< {ψ} {λ i → ∣ f i ∣ * SG.T h} h (λ i i<h → *-mono-≤ˡ (0≤∣x∣ (f i)) (w≤T Mg≤h h≤m i<h)) ⟩
        Σ[< h ] (λ i → ∣ f i ∣ * SG.T h)
          ≈⟨ Σ-*ʳ (SG.T h) (abs f) h ⟩
        (Σ[< h ] abs f) * SG.T h
          ≤⟨ *-mono-≤-nonneg 0≤Tg (partial-bound S h) ⟩
        Af * SG.T h
          ∎

      tail-part : (Σ[< m ] (λ j → ∣ f (h ℕ.+ j) ∣)) ≤ SF.T h
      tail-part = ≤-respˡ-≈ eq (SF.tail Mf≤h (ℕP.m≤m+n h m))
        where
        eq : ((Σ[< N ] abs f) - (Σ[< h ] abs f)) ≈ (Σ[< m ] (λ j → ∣ f (h ℕ.+ j) ∣))
        eq = trans (+-cong (Σ-split (abs f) h m) refl)
                   (solve 2 (λ x y → (x :+ y) :- x := y) refl (Σ[< h ] abs f) (Σ[< m ] (λ j → ∣ f (h ℕ.+ j) ∣)))

      part2 : (Σ[< m ] (λ j → ψ (h ℕ.+ j))) ≤ (SF.T h * Bg)
      part2 = begin
        Σ[< m ] (λ j → ψ (h ℕ.+ j))
          ≤⟨ Σ-mono< {λ j → ψ (h ℕ.+ j)} {λ j → ∣ f (h ℕ.+ j) ∣ * Bg} m (λ j _ → *-mono-≤ˡ (0≤∣x∣ (f (h ℕ.+ j))) (w≤B N (h ℕ.+ j))) ⟩
        Σ[< m ] (λ j → ∣ f (h ℕ.+ j) ∣ * Bg)
          ≈⟨ Σ-*ʳ Bg (λ j → ∣ f (h ℕ.+ j) ∣) m ⟩
        (Σ[< m ] (λ j → ∣ f (h ℕ.+ j) ∣)) * Bg
          ≤⟨ *-mono-≤-nonneg 0≤Bg tail-part ⟩
        SF.T h * Bg
          ∎

cauchy-estimate : ∀ {f g} (S : IsAbsSummable f) (R : IsAbsSummable g) h m →
  IsAbsSummable.M S ℕ.≤ h → IsAbsSummable.M R ℕ.≤ h → h ℕ.≤ m →
  ∣ (((Σ[< h ℕ.+ m ] f) * (Σ[< h ℕ.+ m ] g)) - (Σ[< h ℕ.+ m ] cauchy f g)) ∣ ≤
  ((((Σ[< IsAbsSummable.M S ] abs f) + IsAbsSummable.T S (IsAbsSummable.M S)) * IsAbsSummable.T R h) +
   (IsAbsSummable.T S h * ((Σ[< IsAbsSummable.M R ] abs g) + IsAbsSummable.T R (IsAbsSummable.M R))))
cauchy-estimate S R h m Mf≤h Mg≤h h≤m = Est.core S R h m Mf≤h Mg≤h h≤m

cauchy-product : IsArchimedean → ∀ {f g l m} → IsAbsSummable f → IsAbsSummable g →
                 Converges f l → Converges g m → Converges (cauchy f g) (l * m)
cauchy-product arch {f} {g} {l} {m} S R cf cg k = n₀ , go
  where
  module E = Est S R
  module SF = IsAbsSummable S
  module SG = IsAbsSummable R

  Af Bg : A
  Af = E.Af
  Bg = E.Bg

  Λ : A
  Λ = (Af + Af) + (Bg + Bg)

  b : Σ[ K ∈ ℕ ] (Λ ≤ fromℕ K)
  b = bound-ℕ arch Λ

  q : ℕ
  q = proj₁ b

  Λ≤ : Λ ≤ fromℕ (suc q)
  Λ≤ = ≤-trans {Λ} {fromℕ q} {fromℕ (suc q)} (proj₂ b) (fromℕ≤suc q)

  κ : ℕ
  κ = k ⊗ q

  x₀ : A
  x₀ = 1/[1+ κ ]

  0≤x₀ : 0# ≤ x₀
  0≤x₀ = 0≤1/[1+] κ

  h : ℕ
  h = SF.N κ ℕ.⊔ SG.N κ

  n₀ : ℕ
  n₀ = h ℕ.+ h

  Mf≤h : SF.M ℕ.≤ h
  Mf≤h = ℕP.≤-trans (SF.M≤N κ) (ℕP.m≤m⊔n _ _)

  Mg≤h : SG.M ℕ.≤ h
  Mg≤h = ℕP.≤-trans (SG.M≤N κ) (ℕP.m≤n⊔m _ _)

  Tf≤ : ∀ {n} → h ℕ.≤ n → SF.T n ≤ x₀
  Tf≤ {n} h≤n = ≤-trans {SF.T n} {SF.T (SF.N κ)} {x₀}
                  (SF.T-anti (SF.M≤N κ) (ℕP.≤-trans (ℕP.m≤m⊔n _ _) h≤n)) (SF.T-small κ)

  Tg≤ : ∀ {n} → h ℕ.≤ n → SG.T n ≤ x₀
  Tg≤ {n} h≤n = ≤-trans {SG.T n} {SG.T (SG.N κ)} {x₀}
                  (SG.T-anti (SG.M≤N κ) (ℕP.≤-trans (ℕP.m≤n⊔m _ _) h≤n)) (SG.T-small κ)

  go : ∀ n → n₀ ℕ.≤ n → ∣ (Σ[< n ] cauchy f g) - (l * m) ∣ ≤ 1/[1+ k ]
  go n n₀≤n = begin
    ∣ (Σ[< n ] cauchy f g) - (l * m) ∣
      ≈˘⟨ ∣∣-cong (solve 4 (λ P C lm z → (P :- lm) :- (P :- C) := C :- lm) refl
                       ((Σ[< n ] f) * (Σ[< n ] g)) (Σ[< n ] cauchy f g) (l * m) 0#) ⟩
    ∣ ((((Σ[< n ] f) * (Σ[< n ] g)) - (l * m)) - (((Σ[< n ] f) * (Σ[< n ] g)) - (Σ[< n ] cauchy f g))) ∣
      ≤⟨ ∣-∣≤ e₂ est ⟩
    ((SF.T n * Bg) + (Af * SG.T n)) + ((Af * SG.T h) + (SF.T h * Bg))
      ≤⟨ +-mono-≤-≤ (+-mono-≤-≤ (*-mono-≤-nonneg E.0≤Bg (Tf≤ h≤n)) (*-mono-≤ˡ E.0≤Af (Tg≤ h≤n)))
                    (+-mono-≤-≤ (*-mono-≤ˡ E.0≤Af (Tg≤ (ℕP.≤-refl {h}))) (*-mono-≤-nonneg E.0≤Bg (Tf≤ (ℕP.≤-refl {h})))) ⟩
    ((x₀ * Bg) + (Af * x₀)) + ((Af * x₀) + (x₀ * Bg))
      ≈⟨ solve 3 (λ x₀ A B → ((x₀ :* B) :+ (A :* x₀)) :+ ((A :* x₀) :+ (x₀ :* B)) := ((A :+ A) :+ (B :+ B)) :* x₀) refl x₀ Af Bg ⟩
    Λ * x₀
      ≤⟨ *-mono-≤-nonneg 0≤x₀ Λ≤ ⟩
    fromℕ (suc q) * x₀
      ≈⟨ 1/[1+]-⊗ k q ⟩
    1/[1+ k ]
      ∎
    where
    h≤n : h ℕ.≤ n
    h≤n = ℕP.m+n≤o⇒m≤o h n₀≤n

    mm : ℕ
    mm = n ℕ.∸ h

    h≤mm : h ℕ.≤ mm
    h≤mm = ℕP.m+n≤o⇒m≤o∸n h n₀≤n

    eq : (h ℕ.+ mm) ≡ n
    eq = ℕP.m+[n∸m]≡n h≤n

    est : ∣ (((Σ[< n ] f) * (Σ[< n ] g)) - (Σ[< n ] cauchy f g)) ∣ ≤ ((Af * SG.T h) + (SF.T h * Bg))
    est = subst (λ N → ∣ (((Σ[< N ] f) * (Σ[< N ] g)) - (Σ[< N ] cauchy f g)) ∣ ≤ ((Af * SG.T h) + (SF.T h * Bg)))
                eq (cauchy-estimate S R h mm Mf≤h Mg≤h h≤mm)

    M≤n : SF.M ℕ.≤ n
    M≤n = ℕP.≤-trans Mf≤h h≤n

    Mg≤n : SG.M ℕ.≤ n
    Mg≤n = ℕP.≤-trans Mg≤h h≤n

    tf : ∣ (Σ[< n ] f) - l ∣ ≤ SF.T n
    tf = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ l (Σ[< n ] f)) (Converges-tail S arch cf M≤n)

    tg : ∣ (Σ[< n ] g) - m ∣ ≤ SG.T n
    tg = ≤-respˡ-≈ (∣x-y∣≈∣y-x∣ m (Σ[< n ] g)) (Converges-tail R arch cg Mg≤n)

    sg : ∣ Σ[< n ] g ∣ ≤ Bg
    sg = ≤-trans {∣ Σ[< n ] g ∣} {Σ[< n ] abs g} {Bg} (Σ-∣∣≤ g n) (partial-bound R n)

    lb : ∣ l ∣ ≤ Af
    lb = Converges-bound S arch cf

    e₂ : ∣ (((Σ[< n ] f) * (Σ[< n ] g)) - (l * m)) ∣ ≤ ((SF.T n * Bg) + (Af * SG.T n))
    e₂ = ∣∣≤-resp-≈ (solve 4 (λ Sf l Sg m → ((Sf :- l) :* Sg) :+ (l :* (Sg :- m)) := (Sf :* Sg) :- (l :* m)) refl
                         (Σ[< n ] f) l (Σ[< n ] g) m)
           (∣+∣≤ (∣*∣≤ {(Σ[< n ] f) - l} {Σ[< n ] g} {SF.T n} {Bg} tf sg)
                 (∣*∣≤ {l} {(Σ[< n ] g) - m} {Af} {SG.T n} lb tg))

-- Σ[< suc m ] G = G 0 + Σ[< m ] (G ∘ suc)
Σ-shift : ∀ (G : ℕ → A) m → (Σ[< suc m ] G) ≈ (G 0 + (Σ[< m ] (λ j → G (suc j))))
Σ-shift G m = trans (Σ-split G 1 m) (+-cong (+-identityˡ (G 0)) refl)

cauchy-scaleˡ : ∀ k (f g : ℕ → A) n → cauchy (λ i → k * f i) g n ≈ (k * cauchy f g n)
cauchy-scaleˡ k f g n =
  trans (Σ-cong (suc n) (λ i → *-assoc k (f i) (g (n ℕ.∸ i)))) (Σ-*ˡ k (λ i → f i * g (n ℕ.∸ i)) (suc n))

cauchy-scaleʳ : ∀ k (f g : ℕ → A) n → cauchy f (λ i → k * g i) n ≈ (k * cauchy f g n)
cauchy-scaleʳ k f g n =
  trans (Σ-cong (suc n) (λ i → solve 3 (λ a k b → a :* (k :* b) := k :* (a :* b)) refl (f i) k (g (n ℕ.∸ i))))
        (Σ-*ˡ k (λ i → f i * g (n ℕ.∸ i)) (suc n))

fromℕ-≡ : ∀ {m n} → m ≡ n → fromℕ m ≈ fromℕ n
fromℕ-≡ ≡.refl = refl

-- (n + 1) * cauchy f g (n + 1) = cauchy α g n + cauchy f β n
-- when  (j + 1) f (j + 1) = α j  and  (j + 1) g (j + 1) = β j:
-- weigh the term i by n + 1 = i + (n + 1 - i); the first part shifts f, the second g
cauchy-weight : ∀ (f g α β : ℕ → A) →
  (∀ j → (fromℕ (suc j) * f (suc j)) ≈ α j) →
  (∀ j → (fromℕ (suc j) * g (suc j)) ≈ β j) →
  ∀ n → (fromℕ (suc n) * cauchy f g (suc n)) ≈ (cauchy α g n + cauchy f β n)
cauchy-weight f g α β hf hg n = EQ.begin
  fromℕ (suc n) * cauchy f g (suc n)
    EQ.≈˘⟨ Σ-*ˡ (fromℕ (suc n)) (λ i → f i * g (suc n ℕ.∸ i)) (suc (suc n)) ⟩
  Σ[< suc (suc n) ] (λ i → fromℕ (suc n) * (f i * g (suc n ℕ.∸ i)))
    EQ.≈⟨ Σ-cong< (suc (suc n)) split ⟩
  Σ[< suc (suc n) ] (λ i → U i + V i)
    EQ.≈⟨ Σ-+ U V (suc (suc n)) ⟩
  (Σ[< suc (suc n) ] U) + (Σ[< suc (suc n) ] V)
    EQ.≈⟨ +-cong sU sV ⟩
  cauchy α g n + cauchy f β n
    EQ.∎
  where
  U V : ℕ → A
  U i = fromℕ i * (f i * g (suc n ℕ.∸ i))
  V i = fromℕ (suc n ℕ.∸ i) * (f i * g (suc n ℕ.∸ i))

  split : ∀ i → i ℕ.< suc (suc n) → (fromℕ (suc n) * (f i * g (suc n ℕ.∸ i))) ≈ (U i + V i)
  split i i< = trans (*-cong (trans (fromℕ-≡ (≡.sym (ℕP.m+[n∸m]≡n (ℕP.≤-pred i<)))) (fromℕ-+ i (suc n ℕ.∸ i))) refl)
                 (solve 3 (λ p q w → (p :+ q) :* w := p :* w :+ q :* w) refl (fromℕ i) (fromℕ (suc n ℕ.∸ i)) (f i * g (suc n ℕ.∸ i)))

  U0 : U 0 ≈ 0#
  U0 = trans (*-cong fromℕ-zero refl) (zeroˡ _)

  Us : ∀ j → U (suc j) ≈ (α j * g (n ℕ.∸ j))
  Us j = trans (solve 3 (λ G a b → G :* (a :* b) := (G :* a) :* b) refl (fromℕ (suc j)) (f (suc j)) (g (n ℕ.∸ j)))
               (*-cong (hf j) refl)

  sU : (Σ[< suc (suc n) ] U) ≈ cauchy α g n
  sU = trans (Σ-shift U (suc n)) (trans (+-cong U0 (Σ-cong (suc n) Us)) (+-identityˡ _))

  Vgen : ∀ i {m} {k} → m ≡ suc k → (fromℕ m * (f i * g m)) ≈ (f i * β k)
  Vgen i {m} {k} ≡.refl = trans (solve 3 (λ G a b → G :* (a :* b) := a :* (G :* b)) refl (fromℕ (suc k)) (f i) (g (suc k)))
                            (*-cong refl (hg k))

  Vi : ∀ i → i ℕ.< suc n → V i ≈ (f i * β (n ℕ.∸ i))
  Vi i i< = Vgen i (ℕP.+-∸-assoc 1 (ℕP.≤-pred i<))

  Vlast : V (suc n) ≈ 0#
  Vlast = trans (*-cong (trans (fromℕ-≡ (ℕP.n∸n≡0 n)) fromℕ-zero) refl) (zeroˡ _)

  sV : (Σ[< suc (suc n) ] V) ≈ cauchy f β n
  sV = trans (+-cong (Σ-cong< (suc n) Vi) Vlast) (+-identityʳ _)

-- (n + 1) R ≈ W gives R ≈ W / (n + 1)
cancel : ∀ n {R W} → (fromℕ (suc n) * R) ≈ W → R ≈ (W * 1/[1+ n ])
cancel n {R} {W} h =
  trans (sym (*-identityʳ R)) (trans (*-cong refl (sym (1/[1+]-inverse n)))
    (trans (sym (*-assoc R (fromℕ (suc n)) 1/[1+ n ])) (*-cong (trans (*-comm R (fromℕ (suc n))) h) refl)))
