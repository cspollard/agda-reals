{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The ratio test and the comparison test, with explicit data
-- (PLAN.md M17a), over an Archimedean ordered Heyting field with a
-- pseudo-ordered lattice.
--
--   ratio-summable   if  ∣ f (suc i) ∣ ≤ r * ∣ f i ∣  for i ≥ M, where r is
--                    given with a gap  r + 1/[1+ e ] ≤ 1#  from 1, then f is
--                    IsAbsSummable with tail bound
--                        T m = fromℕ (suc e) * ∣ f m ∣            (m ≥ M),
--                    so  ∣ l - Σ[< n ] f ∣ ≤ fromℕ (suc e) * ∣ f n ∣
--   comparison       ∣ f i ∣ ≤ ∣ g i ∣ for i ≥ M, with g IsAbsSummable,
--                    makes f IsAbsSummable with the same M, T, N
--
-- Proof of ratio-summable: for M ≤ m ≤ p, with G = fromℕ (suc e) and
-- u = ∣ f ∣,   Σ[m ≤ i < p] u i + G * u p ≤ G * u m   by induction on p
-- (it needs G * r + 1 ≤ G, which is the gap hypothesis times G); and
-- with  w j = u (j + M),   w j * fromℕ (j + suc e) ≤ G * w 0  (the
-- geometric decay bound, uniform in j), which with a natural bound of
-- G * G * w 0 gives the modulus  N k = (k ⊗ q) + M.
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Series.Ratio
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)
import Relation.Binary.PropositionalEquality.Core as ≡

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F
  using (fromℕ; IsArchimedean; 0≤fromℕ; 0<fromℕ-suc; fromℕ-mono-≤)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F
open import Data.Real.Abstract.Series.Base F L
open import Data.Real.Abstract.Series.Convergence F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

  poset : Poset a ℓ ℓ₃
  poset = record { isPartialOrder = ≤-isPartialOrder }

open import Data.Real.Abstract.Solver.Ring CR
open import Relation.Binary.Reasoning.PartialOrder poset

private
  module R {f : ℕ → A} (M e : ℕ) (r : A) (gap : (r + 1/[1+ e ]) ≤ 1#)
           (hr : ∀ i → M ℕ.≤ i → ∣ f (suc i) ∣ ≤ (r * ∣ f i ∣)) where

    G δ : A
    G = fromℕ (suc e)
    δ = 1/[1+ e ]

    u : ℕ → A
    u i = ∣ f i ∣

    0≤G : 0# ≤ G
    0≤G = 0≤fromℕ (suc e)

    0≤δ : 0# ≤ δ
    0≤δ = 0≤1/[1+] e

    0≤u : ∀ i → 0# ≤ u i
    0≤u i = 0≤∣x∣ (f i)

    δG : (δ * G) ≈ 1#
    δG = trans (*-comm δ G) (1/[1+]-inverse e)

    r≤1 : r ≤ 1#
    r≤1 = ≤-trans {r} {r + δ} {1#} (≤-respˡ-≈ (+-identityʳ r) (+-mono-≤ˡ r 0≤δ)) gap

    -- G * r + 1 ≤ G
    Gr1 : ((G * r) + 1#) ≤ G
    Gr1 = ≤-respˡ-≈ (trans (solve 3 (λ r d g → (r :+ d) :* g := g :* r :+ d :* g) refl r δ G) (+-cong refl δG))
            (≤-respʳ-≈ (*-identityˡ G) (*-mono-≤-nonneg 0≤G gap))

    u-step : ∀ i → M ℕ.≤ i → u (suc i) ≤ u i
    u-step i M≤i = ≤-trans {u (suc i)} {r * u i} {u i} (hr i M≤i)
                     (≤-respʳ-≈ (*-identityˡ (u i)) (*-mono-≤-nonneg (0≤u i) r≤1))

    u-anti′ : ∀ {m n} → M ℕ.≤ m → m ℕ.≤′ n → u n ≤ u m
    u-anti′ M≤m ℕ.≤′-refl = ≤-refl
    u-anti′ {m} {suc n} M≤m (ℕ.≤′-step h) =
      ≤-trans {u (suc n)} {u n} {u m} (u-step n (ℕP.≤-trans M≤m (ℕP.≤′⇒≤ h))) (u-anti′ M≤m h)

    -- Σ[m ≤ i < p] u i + G * u p ≤ G * u m
    inv : ∀ {m p} → M ℕ.≤ m → m ℕ.≤′ p →
          (((Σ[< p ] abs f) - (Σ[< m ] abs f)) + (G * u p)) ≤ (G * u m)
    inv {m} M≤m ℕ.≤′-refl = ≤-respˡ-≈
      (sym (trans (+-cong (solve 1 (λ x → x :- x := con (+ 0)) refl (Σ[< m ] abs f)) refl) (+-identityˡ (G * u m))))
      ≤-refl
    inv {m} {suc p} M≤m (ℕ.≤′-step h) = begin
      (((Σ[< p ] abs f) + u p) - (Σ[< m ] abs f)) + (G * u (suc p))
        ≤⟨ +-mono-≤ˡ (((Σ[< p ] abs f) + u p) - (Σ[< m ] abs f)) (*-mono-≤ˡ 0≤G (hr p M≤p)) ⟩
      (((Σ[< p ] abs f) + u p) - (Σ[< m ] abs f)) + (G * (r * u p))
        ≈⟨ solve 5 (λ Up up Um G r → ((Up :+ up) :- Um) :+ G :* (r :* up) := (Up :- Um) :+ ((G :* r :+ con (+ 1)) :* up))
             refl (Σ[< p ] abs f) (u p) (Σ[< m ] abs f) G r ⟩
      ((Σ[< p ] abs f) - (Σ[< m ] abs f)) + (((G * r) + 1#) * u p)
        ≤⟨ +-mono-≤ˡ ((Σ[< p ] abs f) - (Σ[< m ] abs f)) (*-mono-≤-nonneg (0≤u p) Gr1) ⟩
      ((Σ[< p ] abs f) - (Σ[< m ] abs f)) + (G * u p)
        ≤⟨ inv M≤m h ⟩
      G * u m
        ∎
      where
      M≤p : M ℕ.≤ p
      M≤p = ℕP.≤-trans M≤m (ℕP.≤′⇒≤ h)

    tail′ : ∀ {m p} → M ℕ.≤ m → m ℕ.≤ p → ((Σ[< p ] abs f) - (Σ[< m ] abs f)) ≤ (G * u m)
    tail′ {m} {p} M≤m m≤p = begin
      (Σ[< p ] abs f) - (Σ[< m ] abs f)
        ≈˘⟨ +-identityʳ _ ⟩
      ((Σ[< p ] abs f) - (Σ[< m ] abs f)) + 0#
        ≤⟨ +-mono-≤ˡ ((Σ[< p ] abs f) - (Σ[< m ] abs f)) (*-nonneg′ (0≤u p)) ⟩
      ((Σ[< p ] abs f) - (Σ[< m ] abs f)) + (G * u p)
        ≤⟨ inv M≤m (ℕP.≤⇒≤′ m≤p) ⟩
      G * u m
        ∎
      where
      *-nonneg′ : ∀ {x} → 0# ≤ x → 0# ≤ (G * x)
      *-nonneg′ 0≤x = 0≤*0≤ 0≤G 0≤x

    T-anti′ : ∀ {m n} → M ℕ.≤ m → m ℕ.≤ n → (G * u n) ≤ (G * u m)
    T-anti′ M≤m m≤n = *-mono-≤ˡ 0≤G (u-anti′ M≤m (ℕP.≤⇒≤′ m≤n))

    -- r (1 + X) ≤ X for X ≥ G
    decay-step : ∀ X → G ≤ X → (r * (1# + X)) ≤ X
    decay-step X G≤X = +-reflects-≤ {r * (1# + X)} {X} 1# (begin
      (r * (1# + X)) + 1#
        ≤⟨ +-mono-≤ˡ (r * (1# + X)) h2 ⟩
      (r * (1# + X)) + (δ * (1# + X))
        ≈˘⟨ proj₂ distrib (1# + X) r δ ⟩
      (r + δ) * (1# + X)
        ≤⟨ *-mono-≤-nonneg 0≤1+X gap ⟩
      1# * (1# + X)
        ≈⟨ trans (*-identityˡ (1# + X)) (+-comm 1# X) ⟩
      X + 1#
        ∎)
      where
      0≤X : 0# ≤ X
      0≤X = ≤-trans {0#} {G} {X} 0≤G G≤X

      0≤1+X : 0# ≤ (1# + X)
      0≤1+X = 0≤+0≤ (<⇒≤ 0<1) 0≤X

      h2 : 1# ≤ (δ * (1# + X))
      h2 = begin
        1#
          ≈˘⟨ δG ⟩
        δ * G
          ≤⟨ *-mono-≤ˡ 0≤δ G≤X ⟩
        δ * X
          ≈˘⟨ +-identityˡ (δ * X) ⟩
        0# + (δ * X)
          ≤⟨ +-mono-≤ δ*X 0≤δ ⟩
        δ + (δ * X)
          ≈˘⟨ solve 2 (λ d x → d :* (con (+ 1) :+ x) := d :+ d :* x) refl δ X ⟩
        δ * (1# + X)
          ∎
        where δ*X : A
              δ*X = δ * X

    -- the geometric decay bound, uniform in j
    decay : ∀ j → (u (j ℕ.+ M) * fromℕ (j ℕ.+ suc e)) ≤ (G * u M)
    decay zero    = ≤-respʳ-≈ (*-comm (u M) G) ≤-refl
    decay (suc j) = begin
      u (suc j ℕ.+ M) * fromℕ (suc j ℕ.+ suc e)
        ≤⟨ *-mono-≤-nonneg 0≤1+X (hr (j ℕ.+ M) (ℕP.m≤n+m M j)) ⟩
      (r * u (j ℕ.+ M)) * (1# + X)
        ≈⟨ solve 3 (λ r w t → (r :* w) :* t := w :* (r :* t)) refl r (u (j ℕ.+ M)) (1# + X) ⟩
      u (j ℕ.+ M) * (r * (1# + X))
        ≤⟨ *-mono-≤ˡ (0≤u (j ℕ.+ M)) (decay-step X G≤X) ⟩
      u (j ℕ.+ M) * X
        ≤⟨ decay j ⟩
      G * u M
        ∎
      where
      X : A
      X = fromℕ (j ℕ.+ suc e)

      G≤X : G ≤ X
      G≤X = fromℕ-mono-≤ (ℕP.m≤n+m (suc e) j)

      0≤1+X : 0# ≤ (1# + X)
      0≤1+X = 0≤+0≤ (<⇒≤ 0<1) (≤-trans {0#} {G} {X} 0≤G G≤X)

    -- G * u (j + M) ≤ 1/[1+ k ] at j = k ⊗ q
    small : ∀ q → (G * (G * u M)) ≤ fromℕ q → ∀ k → (G * u ((k ⊗ q) ℕ.+ M)) ≤ 1/[1+ k ]
    small q Gq k = begin
      G * w
        ≤⟨ *-mono-≤ˡ 0≤G s2 ⟩
      G * ((G * u M) * ι)
        ≈˘⟨ *-assoc G (G * u M) ι ⟩
      (G * (G * u M)) * ι
        ≤⟨ *-mono-≤-nonneg 0≤ι Gq ⟩
      fromℕ q * ι
        ≤⟨ *-mono-≤-nonneg 0≤ι (fromℕ-mono-≤ (ℕP.n≤1+n q)) ⟩
      fromℕ (suc q) * ι
        ≈⟨ 1/[1+]-⊗ k q ⟩
      1/[1+ k ]
        ∎
      where
      j : ℕ
      j = k ⊗ q

      w ι : A
      w = u (j ℕ.+ M)
      ι = 1/[1+ j ]

      0≤ι : 0# ≤ ι
      0≤ι = 0≤1/[1+] j

      suc-j≤ : suc j ℕ.≤ (j ℕ.+ suc e)
      suc-j≤ = ℕP.≤-trans (ℕ.s≤s (ℕP.m≤m+n j e)) (ℕP.≤-reflexive (≡.sym (ℕP.+-suc j e)))

      s1 : (w * fromℕ (suc j)) ≤ (G * u M)
      s1 = ≤-trans {w * fromℕ (suc j)} {w * fromℕ (j ℕ.+ suc e)} {G * u M}
             (*-mono-≤ˡ (0≤u (j ℕ.+ M)) (fromℕ-mono-≤ suc-j≤)) (decay j)

      s2 : w ≤ ((G * u M) * ι)
      s2 = begin
        w
          ≈˘⟨ trans (*-cong refl (trans (*-comm ι (fromℕ (suc j))) (1/[1+]-inverse j))) (*-identityʳ w) ⟩
        w * (ι * fromℕ (suc j))
          ≈⟨ trans (*-cong refl (*-comm ι (fromℕ (suc j)))) (sym (*-assoc w (fromℕ (suc j)) ι)) ⟩
        (w * fromℕ (suc j)) * ι
          ≤⟨ *-mono-≤-nonneg 0≤ι s1 ⟩
        (G * u M) * ι
          ∎

ratio-summable : IsArchimedean → ∀ {f} (M e : ℕ) (r : A) → (r + 1/[1+ e ]) ≤ 1# →
                 (∀ i → M ℕ.≤ i → ∣ f (suc i) ∣ ≤ (r * ∣ f i ∣)) → IsAbsSummable f
ratio-summable arch {f} M e r gap hr = record
  { M       = M
  ; T       = λ m → R.G M e r gap hr * ∣ f m ∣
  ; N       = λ k → (k ⊗ q) ℕ.+ M
  ; M≤N     = λ k → ℕP.m≤n+m M (k ⊗ q)
  ; tail    = λ {m} {p} → R.tail′ M e r gap hr {m} {p}
  ; T-anti  = λ {m} {n} → R.T-anti′ M e r gap hr {m} {n}
  ; T-small = R.small M e r gap hr q Gq
  }
  where
  b : Σ[ K ∈ ℕ ] ((R.G M e r gap hr * (R.G M e r gap hr * ∣ f M ∣)) ≤ fromℕ K)
  b = bound-ℕ arch (R.G M e r gap hr * (R.G M e r gap hr * ∣ f M ∣))

  q : ℕ
  q = proj₁ b

  Gq : (R.G M e r gap hr * (R.G M e r gap hr * ∣ f M ∣)) ≤ fromℕ q
  Gq = proj₂ b

comparison : ∀ {f g} (S : IsAbsSummable g) →
             (∀ i → IsAbsSummable.M S ℕ.≤ i → ∣ f i ∣ ≤ ∣ g i ∣) → IsAbsSummable f
comparison {f} {g} S h = record
  { M       = M
  ; T       = T
  ; N       = N
  ; M≤N     = M≤N
  ; tail    = λ {m} {p} M≤m m≤p → ≤-trans {(Σ[< p ] abs f) - (Σ[< m ] abs f)} {(Σ[< p ] abs g) - (Σ[< m ] abs g)} {T m}
                                    (cmp M≤m (ℕP.≤⇒≤′ m≤p)) (tail M≤m m≤p)
  ; T-anti  = T-anti
  ; T-small = T-small
  }
  where
  open IsAbsSummable S

  cmp : ∀ {m p} → M ℕ.≤ m → m ℕ.≤′ p →
        ((Σ[< p ] abs f) - (Σ[< m ] abs f)) ≤ ((Σ[< p ] abs g) - (Σ[< m ] abs g))
  cmp {m} M≤m ℕ.≤′-refl = ≤-respˡ-≈ (sym (x-x _)) (≤-respʳ-≈ (sym (x-x _)) ≤-refl)
    where x-x : ∀ x → (x - x) ≈ 0#
          x-x x = solve 1 (λ x → x :- x := con (+ 0)) refl x
  cmp {m} {suc p} M≤m (ℕ.≤′-step lt) = begin
    ((Σ[< p ] abs f) + ∣ f p ∣) - (Σ[< m ] abs f)
      ≈⟨ solve 3 (λ S Sm x → (S :+ x) :- Sm := (S :- Sm) :+ x) refl (Σ[< p ] abs f) (Σ[< m ] abs f) ∣ f p ∣ ⟩
    ((Σ[< p ] abs f) - (Σ[< m ] abs f)) + ∣ f p ∣
      ≤⟨ +-mono-≤-≤ (cmp M≤m lt) (h p (ℕP.≤-trans M≤m (ℕP.≤′⇒≤ lt))) ⟩
    ((Σ[< p ] abs g) - (Σ[< m ] abs g)) + ∣ g p ∣
      ≈˘⟨ solve 3 (λ S Sm x → (S :+ x) :- Sm := (S :- Sm) :+ x) refl (Σ[< p ] abs g) (Σ[< m ] abs g) ∣ g p ∣ ⟩
    ((Σ[< p ] abs g) + ∣ g p ∣) - (Σ[< m ] abs g)
      ∎
