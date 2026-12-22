{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Density of ℚ in an Archimedean ordered field: between x < y there is,
-- locally, a rational (Troelstra–van Dalen, Constructivism in
-- Mathematics 5.2).
--
-- With t = 1/(y − x) and 4t < m, the scaled gap y(m+1) − x(m+1)
-- exceeds 4, so a difference of naturals n₁ − n₂ fits inside it with
-- room 2 above (found by near-ℕ); then q = (n₁ − n₂)/(m+1), and
-- q + 2/(m+1) < y (`density⁺⁺`). Also: room below (`density⁻`) and
-- approximation within any ε > 0 (`approx⁻`, `approx⁺`).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Properties.Density
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver

open import Categories.Morphism.Reasoning 𝒞 using (pullˡ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.OrderedField.Naturals regular extensive pnno
  using (near-ℕ)
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Internal.NaturalNumbers.Recursion cartesian pnno
  using (N; s) renaming (suc to sucᴺ)
open import Categories.Object.Reals.Specification regular extensive pnno

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Cover using (Γ′; cover)
open CommutativeRing⇒ using (arr)

------------------------------------------------------------------------
-- Arithmetic in an ordered field

module _ (F : OrderedField) where
  private
    module F = OrderedField F
    module H (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    module HP (Δ : Obj) = RingProperties (CommutativeRingᴬ.ring (F.homRing Δ))
    ι = fromℕᴿ F.commutativeRing

    0<1 : ∀ {Δ} → F.0# {Δ} F.< F.1#
    0<1 = OFP.0<1′ F

    <+1 = OFP.<+1 F
    ∘-+1 = OFP.∘-+1 F
    add-sub = OFP.add-sub F
    sub-add = OFP.sub-add F

  private
    -- (u + a) + c = (u + c) + a
    swap-r : ∀ {Δ} (u a c : Δ ⇒ F.Carrier) → (u F.+ a) F.+ c ≈ (u F.+ c) F.+ a
    swap-r {Δ} u a c = H.+-assoc Δ u a c ○ H.+-congˡ Δ (H.+-comm Δ a c) ○ ⟺ (H.+-assoc Δ u c a)

  -- If (y − x) t = 1 and t + t + t + t < m, then x (m+1) + 4 < y (m+1).
  gap : ∀ {Δ} {x y t : Δ ⇒ F.Carrier} (m : Δ ⇒ N) → x F.< y → (y F.- x) F.· t ≈ F.1# →
        t F.+ t F.+ t F.+ t F.< ι ∘ m →
        x F.· (ι ∘ sucᴺ m) F.+ F.1# F.+ F.1# F.+ F.1# F.+ F.1# F.< y F.· (ι ∘ sucᴺ m)
  gap {Δ} {x} {y} {t} m p dt ttt<m =
    F.<-resp-≈ (lhs (x F.· M) F.1#) (sub-add _ _) (F.+-mono-< (x F.· M) three<)
    where
    M = ι ∘ sucᴺ m
    d = y F.- x
    td : t F.· d ≈ F.1#
    td = H.*-comm Δ t d ○ dt
    ttt<M : t F.+ t F.+ t F.+ t F.< M
    ttt<M = F.<-trans ttt<m (F.<-resp-≈ refl (⟺ (fromℕᴿ-suc {F.commutativeRing} m)) (<+1 _))
    three< : F.1# F.+ F.1# F.+ F.1# F.+ F.1# F.< y F.· M F.- x F.· M
    three< = F.<-resp-≈
      (H.distribʳ Δ d (t F.+ t F.+ t) t
        ○ H.+-cong Δ (H.distribʳ Δ d (t F.+ t) t ○ H.+-cong Δ (H.distribʳ Δ d t t ○ H.+-cong Δ td td) td) td)
      (H.*-comm Δ M d ○ H.distribʳ Δ M y (F.- x) ○ H.+-congˡ Δ (⟺ (HP.-‿distribˡ-* Δ x M)))
      (OFP.·-monoʳ-< F (OFP.<⇒0<- F p) ttt<M)
    lhs : ∀ (a o : Δ ⇒ F.Carrier) → (o F.+ o F.+ o F.+ o) F.+ a ≈ a F.+ o F.+ o F.+ o F.+ o
    lhs = solve 2 (λ a o → (o :+ o :+ o :+ o) :+ a := a :+ o :+ o :+ o :+ o) refl
      where open Solver (CommutativeRingᴬ.commutativeSemiring (F.homRing Δ))

  -- Locally, a difference of naturals strictly between X and Y.
  Between : ∀ {Δ} (X Y : Δ ⇒ F.Carrier) → Set (o ⊔ ℓ ⊔ e)
  Between {Δ} X Y = Σ[ c ∈ Cover Δ ] Σ[ n₁ ∈ Γ′ c ⇒ N ] Σ[ n₂ ∈ Γ′ c ⇒ N ]
                      (X ∘ cover c F.< ι ∘ n₁ F.- ι ∘ n₂ × ι ∘ n₁ F.- ι ∘ n₂ F.< Y ∘ cover c)

  reindex : ∀ {Δ} {X Y : Δ ⇒ F.Carrier} (c : Cover Δ) → Between (X ∘ cover c) (Y ∘ cover c) → Between X Y
  reindex c (d , n₁ , n₂ , l , r) = c ⊙ d , n₁ , n₂ , F.<-resp-≈ assoc refl l , F.<-resp-≈ refl assoc r

  private
    shift : ∀ {Δ Δ′} {X z : Δ ⇒ F.Carrier} {n : Δ ⇒ N} (g : Δ′ ⇒ Δ) →
            z ≈ X F.+ ι ∘ n → z ∘ g ≈ X ∘ g F.+ ι ∘ (n ∘ g)
    shift {Δ′ = Δ′} {X} {n = n} g eq = (eq ⟩∘⟨refl) ○ F.∘-+ X (ι ∘ n) g ○ H.+-congˡ Δ′ assoc

    -- With z = X + n₂ and k < z + 1, z < k + 1: X < (k+1) − n₂ < X + 2.
    step : ∀ {Δ} (X Y z : Δ ⇒ F.Carrier) (n₂ k : Δ ⇒ N) →
           z ≈ X F.+ ι ∘ n₂ → X F.+ F.1# F.+ F.1# F.< Y →
           ι ∘ k F.< z F.+ F.1# → z F.< ι ∘ k F.+ F.1# →
           X F.< ι ∘ sucᴺ k F.- ι ∘ n₂ × ι ∘ sucᴺ k F.- ι ∘ n₂ F.< Y
    step {Δ} X Y z n₂ k zz X+2<Y k<z+1 z<k+1 = lower , F.<-trans upper X+2<Y
      where
      N₂ = ι ∘ n₂
      K = ι ∘ sucᴺ k
      K≈ : ι ∘ k F.+ F.1# ≈ K
      K≈ = ⟺ (fromℕᴿ-suc {F.commutativeRing} k)
      lower : X F.< K F.- N₂
      lower = F.<-resp-≈ (add-sub X N₂) refl
                (F.+-mono-< (F.- N₂) (F.<-resp-≈ zz K≈ z<k+1))
      upper : K F.- N₂ F.< X F.+ F.1# F.+ F.1#
      upper = F.<-resp-≈ refl (add-sub (X F.+ F.1# F.+ F.1#) N₂)
                (F.+-mono-< (F.- N₂)
                  (F.<-resp-≈ K≈
                     (H.+-congʳ Δ (H.+-congʳ Δ zz ○ swap-r X N₂ F.1#) ○ swap-r (X F.+ F.1#) N₂ F.1#)
                     (F.+-mono-< F.1# k<z+1)))

    -- Stage 3: z = X + n₂ is positive and z + 1 < b.
    stage₃ : ∀ {Δ} (X Y z : Δ ⇒ F.Carrier) (n₂ b : Δ ⇒ N) →
             z ≈ X F.+ ι ∘ n₂ → X F.+ F.1# F.+ F.1# F.< Y →
             F.0# F.< z → z F.+ F.1# F.< ι ∘ b → Between X Y
    stage₃ X Y z n₂ b zz X+2<Y 0<z z+1<b =
      let (c , k , k<z+1 , z<k+1) = near-ℕ F 0<z z+1<b
          g = cover c
          (l , r) = step (X ∘ g) (Y ∘ g) (z ∘ g) (n₂ ∘ g) k (shift g zz)
                      (F.<-resp-≈ (∘-+1 (X F.+ F.1#) g ○ H.+-congʳ _ (∘-+1 X g)) refl (F.<-stable g X+2<Y))
                      k<z+1 z<k+1
      in c , sucᴺ k , n₂ ∘ g , l , r

    -- Stage 2: z = X + a is positive.
    stage₂ : IsArchimedean F → ∀ {Δ} (X Y z : Δ ⇒ F.Carrier) (a : Δ ⇒ N) →
             z ≈ X F.+ ι ∘ a → X F.+ F.1# F.+ F.1# F.< Y → F.0# F.< z → Between X Y
    stage₂ arch X Y z a zz X+2<Y 0<z =
      let (c ▸ (b , z+1<b)) = IsArchimedean.archimedean arch (z F.+ F.1#)
          g = cover c
      in reindex c (stage₃ (X ∘ g) (Y ∘ g) (z ∘ g) (a ∘ g) b (shift g zz)
                     (F.<-resp-≈ (∘-+1 (X F.+ F.1#) g ○ H.+-congʳ _ (∘-+1 X g)) refl (F.<-stable g X+2<Y))
                     (F.<-resp-≈ (F.∘-0 g) refl (F.<-stable g 0<z))
                     (F.<-resp-≈ (∘-+1 z g) refl z+1<b))

  -- Between X and Y > X + 2 lies a difference of naturals, locally.
  between-ℕ : IsArchimedean F → ∀ {Δ} (X Y : Δ ⇒ F.Carrier) → X F.+ F.1# F.+ F.1# F.< Y → Between X Y
  between-ℕ arch X Y X+2<Y =
    let (c ▸ (a , -X<a)) = IsArchimedean.archimedean arch (F.- X)
        g = cover c
        z = X ∘ g F.+ ι ∘ a
        0<z : F.0# F.< z
        0<z = F.<-resp-≈ refl
                (H.+-congˡ _ (HP.-‿involutive _ (X ∘ g)) ○ H.+-comm _ (ι ∘ a) (X ∘ g))
                (OFP.<⇒0<- F (F.<-resp-≈ (F.∘-- X g) refl -X<a))
    in reindex c (stage₂ arch (X ∘ g) (Y ∘ g) z a refl
                   (F.<-resp-≈ (∘-+1 (X F.+ F.1#) g ○ H.+-congʳ _ (∘-+1 X g)) refl (F.<-stable g X+2<Y))
                   0<z)

------------------------------------------------------------------------
-- Density

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (F : OrderedField) where
  private
    module F = OrderedField F
    module H (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    module Q = CommutativeRing ℚ
    ι = fromℕᴿ F.commutativeRing
    ιQ = fromℕᴿ ℚ
    E = embed isRationals F
    rQ = proj₁ (IsRationals.invertible isRationals)
    sub-add = OFP.sub-add F

    -- 1/(n+1) in F is the image of 1/(n+1) in ℚ.
    u₀ : N ⇒ F.Carrier
    u₀ = arr E ∘ rQ

    u₀-inv : (ι ∘ s) F.· u₀ ≈ F.1#
    u₀-inv = proj₂ (PositivesInvertible-⇒ E (IsRationals.invertible isRationals))

    nat : ∀ {Δ} (n : Δ ⇒ N) → arr E ∘ ιQ ∘ n ≈ ι ∘ n
    nat n = pullˡ (fromℕᴿ-natural E)

  -- 1 / (m + 1) in ℚ
  invℚ : ∀ {Δ} (m : Δ ⇒ N) → Δ ⇒ Q.Carrier
  invℚ m = rQ ∘ m

  -- (n₁ − n₂) / (m + 1)
  frac : ∀ {Δ} (n₁ n₂ m : Δ ⇒ N) → Δ ⇒ Q.Carrier
  frac n₁ n₂ m = (ιQ ∘ n₁ Q.- ιQ ∘ n₂) Q.· invℚ m

  ⌜frac⌝ : ∀ {Δ} (n₁ n₂ m : Δ ⇒ N) →
           ⌜_⌝ isRationals F (frac n₁ n₂ m) ≈ (ι ∘ n₁ F.- ι ∘ n₂) F.· (u₀ ∘ m)
  ⌜frac⌝ {Δ} n₁ n₂ m =
    arr-· E _ _
    ○ H.*-cong Δ (arr-+ E _ _ ○ H.+-cong Δ (nat n₁) (arr-neg E _ ○ H.-‿cong Δ (nat n₂))) sym-assoc

  private
    Mu : ∀ {Δ} (m : Δ ⇒ N) → (ι ∘ sucᴺ m) F.· (u₀ ∘ m) ≈ F.1#
    Mu {Δ} m = H.*-congʳ Δ sym-assoc ○ ⟺ (F.∘-· (ι ∘ s) u₀ m) ○ (u₀-inv ⟩∘⟨refl) ○ F.∘-1 m

    0<u : ∀ {Δ} (m : Δ ⇒ N) → F.0# F.< u₀ ∘ m
    0<u m = OFP.inv-pos F (fromℕ-suc-pos F m) (Mu m)

  -- ⌜1/(m+1)⌝ is the inverse 1/[1+ m ] of m + 1 chosen by the specification.
  ⌜invℚ⌝ : ∀ {Δ} (m : Δ ⇒ N) → ⌜_⌝ isRationals F (invℚ m) ≈ 1/[1+_] F m
  ⌜invℚ⌝ {Δ} m = F.inverse-unique (H.*-congˡ Δ sym-assoc ○ Mu m) Mr
    where
    r = proj₁ (positivesInvertible F)
    Mr : (ι ∘ sucᴺ m) F.· (r ∘ m) ≈ F.1#
    Mr = H.*-congʳ Δ sym-assoc ○ ⟺ (F.∘-· (ι ∘ s) r m) ○ (proj₂ (positivesInvertible F) ⟩∘⟨refl) ○ F.∘-1 m

  1/[1+]-pos : ∀ {Δ} (m : Δ ⇒ N) → F.0# F.< 1/[1+_] F m
  1/[1+]-pos m = F.<-resp-≈ refl (assoc ○ ⌜invℚ⌝ m) (0<u m)

  -- q < q + 1/(m+1), seen in F.
  up : ∀ {Δ} (q : Δ ⇒ Q.Carrier) (m : Δ ⇒ N) →
       ⌜_⌝ isRationals F q F.< ⌜_⌝ isRationals F (q Q.+ invℚ m)
  up {Δ} q m = F.<-resp-≈ (H.+-identityʳ Δ _) (⟺ (arr-+ E q (rQ ∘ m) ○ H.+-congˡ Δ sym-assoc))
                 (OFP.+-monoˡ-< F (⌜_⌝ isRationals F q) (0<u m))

  private
    divide : ∀ {Δ} {x y : Δ ⇒ F.Carrier} (n₁ n₂ m : Δ ⇒ N) →
             x F.· (ι ∘ sucᴺ m) F.< ι ∘ n₁ F.- ι ∘ n₂ →
             ι ∘ n₁ F.- ι ∘ n₂ F.+ F.1# F.+ F.1# F.< y F.· (ι ∘ sucᴺ m) →
             x F.< ⌜_⌝ isRationals F (frac n₁ n₂ m) ×
             ⌜_⌝ isRationals F (frac n₁ n₂ m Q.+ invℚ m Q.+ invℚ m) F.< y
    divide {Δ} {x} {y} n₁ n₂ m l r =
        F.<-resp-≈ (cancel x) (⟺ (⌜frac⌝ n₁ n₂ m)) (OFP.·-monoʳ-< F (0<u m) l)
      , F.<-resp-≈ eqR (cancel y) (OFP.·-monoʳ-< F (0<u m) r)
      where
      M = ι ∘ sucᴺ m
      u = u₀ ∘ m
      cancel : ∀ (w : Δ ⇒ F.Carrier) → (w F.· M) F.· u ≈ w
      cancel w = H.*-assoc Δ w M u ○ H.*-congˡ Δ (Mu m) ○ H.*-identityʳ Δ w
      1u : F.1# F.· u ≈ ⌜_⌝ isRationals F (invℚ m)
      1u = H.*-identityˡ Δ u ○ assoc
      eqR : (ι ∘ n₁ F.- ι ∘ n₂ F.+ F.1# F.+ F.1#) F.· u ≈
            ⌜_⌝ isRationals F (frac n₁ n₂ m Q.+ invℚ m Q.+ invℚ m)
      eqR = H.distribʳ Δ u _ F.1#
          ○ H.+-cong Δ (H.distribʳ Δ u _ F.1# ○ H.+-cong Δ (⟺ (⌜frac⌝ n₁ n₂ m)) 1u) 1u
          ○ ⟺ (arr-+ E _ _ ○ H.+-congʳ Δ (arr-+ E _ _))

  -- At stage k, a rational strictly between x ∘ k and y ∘ k.
  Btw : ∀ {Γ} (x y : Γ ⇒ F.Carrier) {Δ} → Δ ⇒ Γ → Set (ℓ ⊔ e)
  Btw x y {Δ} k = Σ[ q ∈ Δ ⇒ Q.Carrier ] (x ∘ k F.< ⌜_⌝ isRationals F q × ⌜_⌝ isRationals F q F.< y ∘ k)

  -- Locally, a rational strictly between x and y.
  Dense : ∀ {Γ} (x y : Γ ⇒ F.Carrier) → Set (o ⊔ ℓ ⊔ e)
  Dense x y = Locally (Btw x y)

  -- ... with room: q + 1/(m+1) is below y too.
  Dense⁺ : ∀ {Γ} (x y : Γ ⇒ F.Carrier) → Set (o ⊔ ℓ ⊔ e)
  Dense⁺ x y = Locally (λ k → Σ[ q ∈ _ ⇒ Q.Carrier ] Σ[ m ∈ _ ⇒ N ]
                 (x ∘ k F.< ⌜_⌝ isRationals F q ×
                  ⌜_⌝ isRationals F (q Q.+ invℚ m) F.< y ∘ k))

  -- ... with twice the room: q + 2/(m+1) is below y.
  Dense⁺⁺ : ∀ {Γ} (x y : Γ ⇒ F.Carrier) → Set (o ⊔ ℓ ⊔ e)
  Dense⁺⁺ x y = Locally (λ k → Σ[ q ∈ _ ⇒ Q.Carrier ] Σ[ m ∈ _ ⇒ N ]
                  (x ∘ k F.< ⌜_⌝ isRationals F q ×
                   ⌜_⌝ isRationals F (q Q.+ invℚ m Q.+ invℚ m) F.< y ∘ k))

  private
    reindex⁺⁺ : ∀ {Γ} {x y : Γ ⇒ F.Carrier} (c : Cover Γ) → Dense⁺⁺ (x ∘ cover c) (y ∘ cover c) → Dense⁺⁺ x y
    reindex⁺⁺ c (d ▸ (q , m , l , r)) = c ⊙ d ▸ (q , m , F.<-resp-≈ assoc refl l , F.<-resp-≈ refl assoc r)

    sub1-∘ : ∀ {Δ Δ′} (w : Δ ⇒ F.Carrier) (h : Δ′ ⇒ Δ) → (w F.- F.1#) ∘ h ≈ w ∘ h F.- F.1#
    sub1-∘ w h = F.∘-− w F.1# h ○ H.+-congˡ _ (H.-‿cong _ (F.∘-1 h))

    -- After the scaling: x M + 4 < y M with M = m + 1.
    scaled : IsArchimedean F → ∀ {Δ} (x y : Δ ⇒ F.Carrier) (m : Δ ⇒ N) →
             x F.· (ι ∘ sucᴺ m) F.+ F.1# F.+ F.1# F.+ F.1# F.+ F.1# F.< y F.· (ι ∘ sucᴺ m) → Dense⁺⁺ x y
    scaled arch {Δ} x y m g = go (between-ℕ F arch (x F.· M) (y F.· M F.- F.1# F.- F.1#) g₂)
      where
      M = ι ∘ sucᴺ m
      M∘ : ∀ {Δ′} (w : Δ ⇒ F.Carrier) (h : Δ′ ⇒ Δ) → (w F.· M) ∘ h ≈ (w ∘ h) F.· (ι ∘ sucᴺ (m ∘ h))
      M∘ {Δ′} w h = F.∘-· w M h ○ H.*-congˡ Δ′ (assoc ○ (refl⟩∘⟨ assoc))
      g₂ : x F.· M F.+ F.1# F.+ F.1# F.< y F.· M F.- F.1# F.- F.1#
      g₂ = F.<-resp-≈ (H.+-congʳ Δ (OFP.add-sub F _ _) ○ OFP.add-sub F _ _) refl
             (F.+-mono-< (F.- F.1#) (F.+-mono-< (F.- F.1#) g))
      go : Between F (x F.· M) (y F.· M F.- F.1# F.- F.1#) → Dense⁺⁺ x y
      go (c , n₁ , n₂ , l , r) = c ▸ (frac n₁ n₂ (m ∘ h) , m ∘ h , divide n₁ n₂ (m ∘ h) (F.<-resp-≈ (M∘ x h) refl l) r₂)
        where
        h = cover c
        r₂ : ι ∘ n₁ F.- ι ∘ n₂ F.+ F.1# F.+ F.1# F.< (y ∘ h) F.· (ι ∘ sucᴺ (m ∘ h))
        r₂ = F.<-resp-≈ refl (H.+-congʳ _ (OFP.sub-add F _ _) ○ OFP.sub-add F _ _ ○ M∘ y h)
               (F.+-mono-< F.1# (F.+-mono-< F.1#
                 (F.<-resp-≈ refl (sub1-∘ (y F.· M F.- F.1#) h ○ H.+-congʳ _ (sub1-∘ (y F.· M) h)) r)))

    -- (y − x) t = 1 and t + t + t + t < m.
    unit : IsArchimedean F → ∀ {Δ} {x y t : Δ ⇒ F.Carrier} (m : Δ ⇒ N) → x F.< y →
           (y F.- x) F.· t ≈ F.1# → t F.+ t F.+ t F.+ t F.< ι ∘ m → Dense⁺⁺ x y
    unit arch m p dt tttt<m = scaled arch _ _ m (gap F m p dt tttt<m)

  density⁺⁺ : IsArchimedean F → ∀ {Γ} {x y : Γ ⇒ F.Carrier} → x F.< y → Dense⁺⁺ x y
  density⁺⁺ arch {Γ} {x} {y} p = go (F.inverse (F.#-inr (OFP.<⇒0<- F p)))
    where
    go : Σ[ t ∈ Γ ⇒ F.Carrier ] (y F.- x) F.· t ≈ F.1# → Dense⁺⁺ x y
    go (t , dt) = go₂ (IsArchimedean.archimedean arch (t F.+ t F.+ t F.+ t))
      where
      go₂ : Locally (λ k → Σ[ m ∈ _ ⇒ N ] (t F.+ t F.+ t F.+ t) ∘ k F.< ι ∘ m) → Dense⁺⁺ x y
      go₂ (c ▸ (m , tttt<m)) = reindex⁺⁺ c (unit arch m (F.<-stable g p) dt′ (F.<-resp-≈ tttt∘ refl tttt<m))
        where
        g = cover c
        dt′ : (y ∘ g F.- x ∘ g) F.· (t ∘ g) ≈ F.1#
        dt′ = H.*-congʳ _ (⟺ (F.∘-− y x g)) ○ ⟺ (F.∘-· (y F.- x) t g) ○ (dt ⟩∘⟨refl) ○ F.∘-1 g
        tttt∘ : (t F.+ t F.+ t F.+ t) ∘ g ≈ t ∘ g F.+ t ∘ g F.+ t ∘ g F.+ t ∘ g
        tttt∘ = F.∘-+ (t F.+ t F.+ t) t g ○ H.+-congʳ _ (F.∘-+ (t F.+ t) t g ○ H.+-congʳ _ (F.∘-+ t t g))

  density⁺ : IsArchimedean F → ∀ {Γ} {x y : Γ ⇒ F.Carrier} → x F.< y → Dense⁺ x y
  density⁺ arch {Γ} {x} {y} p = go (density⁺⁺ arch p)
    where
    go : Dense⁺⁺ x y → Dense⁺ x y
    go (c ▸ (q , m , l , r)) = c ▸ (q , m , l , F.<-trans (up (q Q.+ invℚ m) m) r)

  density : IsArchimedean F → ∀ {Γ} {x y : Γ ⇒ F.Carrier} → x F.< y → Dense x y
  density arch p = mapᴸ (λ _ (q , m , l , r) → q , l , F.<-trans (up q m) r) (density⁺ arch p)

  -- ... with room below: q − 1/(m+1) is above x too.
  Dense⁻ : ∀ {Γ} (x y : Γ ⇒ F.Carrier) → Set (o ⊔ ℓ ⊔ e)
  Dense⁻ x y = Locally (λ k → Σ[ q ∈ _ ⇒ Q.Carrier ] Σ[ m ∈ _ ⇒ N ]
                 (x ∘ k F.< ⌜_⌝ isRationals F (q Q.- invℚ m) ×
                  ⌜_⌝ isRationals F q F.< y ∘ k))

  density⁻ : IsArchimedean F → ∀ {Γ} {x y : Γ ⇒ F.Carrier} → x F.< y → Dense⁻ x y
  density⁻ arch p = mapᴸ (λ k (q , m , l , r) →
      q Q.+ invℚ m , m , F.<-resp-≈ refl (refl⟩∘⟨ ⟺ (back q (invℚ m))) l , r)
    (density⁺ arch p)
    where
    back : ∀ {Δ} (a b : Δ ⇒ Q.Carrier) → (a Q.+ b) Q.- b ≈ a
    back {Δ} a b = HQ.+-assoc Δ a b (Q.- b) ○ HQ.+-congˡ Δ (HQ.-‿inverseʳ Δ b) ○ HQ.+-identityʳ Δ a
      where module HQ (Δ : Obj) = CommutativeRingᴬ (Q.homRing Δ)

  -- Rational approximation to within any ε > 0, from below and from
  -- above.
  approx⁻ : IsArchimedean F → ∀ {Γ} {x ε : Γ ⇒ F.Carrier} → F.0# F.< ε → Dense (x F.- ε) x
  approx⁻ arch {Γ} {x} {ε} 0<ε =
    density arch (F.<-resp-≈ (H.+-identityʳ Γ _) (sub-add x ε) (OFP.+-monoˡ-< F (x F.- ε) 0<ε))

  approx⁺ : IsArchimedean F → ∀ {Γ} {x ε : Γ ⇒ F.Carrier} → F.0# F.< ε → Dense x (x F.+ ε)
  approx⁺ arch {Γ} {x} {ε} 0<ε =
    density arch (F.<-resp-≈ (H.+-identityʳ Γ _) refl (OFP.+-monoˡ-< F x 0<ε))
