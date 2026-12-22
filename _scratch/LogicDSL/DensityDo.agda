{-# OPTIONS --without-K --safe #-}

-- Experiment: Properties/Density's logic in do-notation (LogicDSL.md).
-- The arithmetic (gap, step, divide) is copied unchanged.

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module DensityDo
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
open import Categories.Internal.Formula regular extensive
  using (Fm; ∙; _▹_; v₀; v₁; v₂; _∈ᶠ_; _≐_; _∧ᶠ_; ∃ⁿ; Var; var; _∘ᵉ_; _∋_; here; there)
open import Categories.Internal.Do.Regular regular extensive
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


  ----------------------------------------------------------------------
  -- Statements

  open IsArchimedean using (archimedean)

  private
    C = F.Carrier
    v₃ : ∀ {Ξ X Y Z W} → Term ((Ξ ▹ W ▹ Z ▹ Y ▹ X) ∋_) W
    v₃ = ‵ there (there (there here))
    ‵ι = ‵⌜_⌝ℕ F

  -- Names for the variables of a context, outermost first.
  private
    𝑥 : Var 0
    𝑥 = var 0
    𝑦 : Var 1
    𝑦 = var 1
    𝑧 : Var 2
    𝑧 = var 2

  -- Each statement is a formula (…ᶠ) and a name for it at elements.

  -- ∃ n₁ n₂. X < n₁ − n₂ < Y
  betweenᶠ : Fm (∙ ▹ C ▹ C)
  betweenᶠ = ∃ᶠ[ n₁ ∶ N ] ∃ᶠ[ n₂ ∶ N ]
    (F._‵<_ 𝑥 (‵ι n₁ F.‵- ‵ι n₂) ∧ᶠ F._‵<_ (‵ι n₁ F.‵- ‵ι n₂) 𝑦)

  Between : ∀ {Δ} (X Y : Δ ⇒ C) → Set (o ⊔ ℓ ⊔ e)
  Between X Y = ((_ , X) , Y) ⊪ betweenᶠ

  -- X + 2 < Y
  roomᶠ : Fm (∙ ▹ C ▹ C)
  roomᶠ = F._‵<_ (𝑥 F.‵+ F.‵1 F.‵+ F.‵1) 𝑦

  Room : ∀ {Δ} (X Y : Δ ⇒ C) → Set (ℓ ⊔ e)
  Room X Y = ((_ , X) , Y) ⊪ roomᶠ

  -- 0 < z
  posᶠ : Fm (∙ ▹ C)
  posᶠ = F._‵<_ F.‵0 𝑥

  Pos : ∀ {Δ} (z : Δ ⇒ C) → Set (ℓ ⊔ e)
  Pos z = (_ , z) ⊪ posᶠ

  -- z = X + a
  shiftᶠ : Fm (∙ ▹ C ▹ N ▹ C)
  shiftᶠ = 𝑧 ≐ (𝑥 F.‵+ ‵ι 𝑦)

  Shifted : ∀ {Δ} (X : Δ ⇒ C) (a : Δ ⇒ N) (z : Δ ⇒ C) → Set e
  Shifted X a z = (((_ , X) , a) , z) ⊪ shiftᶠ

  -- z + 1 < b
  plus1ᶠ : Fm (∙ ▹ C ▹ N)
  plus1ᶠ = F._‵<_ (𝑥 F.‵+ F.‵1) (‵ι 𝑦)

  Below : ∀ {Δ} (z : Δ ⇒ C) (b : Δ ⇒ N) → Set (ℓ ⊔ e)
  Below z b = ((_ , z) , b) ⊪ plus1ᶠ

  -- public: ProofDensity.agda wraps it as a lemma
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

  private
    arch+1 : IsArchimedean F → ∀ {Δ} (z : Δ ⇒ C) →
             Locally (λ k → Σ[ b ∈ _ ⇒ N ] Below (z ∘ k) b)
    arch+1 arch z =
      mapᴸ (λ k (b , p) → b , proved (F.<-resp-≈ (∘-+1 z k) refl p))
        (archimedean arch (z F.+ F.1#))

    nearᴸ : ∀ {Δ} {z : Δ ⇒ C} {b : Δ ⇒ N} → F.0# F.< z → z F.+ F.1# F.< ι ∘ b →
            Locally (λ g → Σ[ k ∈ _ ⇒ N ] (ι ∘ k F.< z ∘ g F.+ F.1# × z ∘ g F.< ι ∘ k F.+ F.1#))
    nearᴸ 0<z z+1<b = let (c , k , p) = near-ℕ F 0<z z+1<b in c ▸ (k , p)

    stage₃ : ∀ {Δ} (X Y z : Δ ⇒ C) (n₂ b : Δ ⇒ N) →
             Shifted X n₂ z → Room X Y → Pos z → Below z b → Between X Y
    stage₃ X Y z n₂ b zz room 0<z z+1<b = do
      g , k , k<z+1 , z<k+1 ← nearᴸ (proof 0<z) (proof z+1<b)
      let l , r = step (X ∘ g) (Y ∘ g) (z ∘ g) (n₂ ∘ g) k (proof (zz ↑ g)) (proof (room ↑ g)) k<z+1 z<k+1
      give (sucᴺ k) (give (n₂ ∘ g) (both (proved l) (proved r)))

    stage₂ : IsArchimedean F → ∀ {Δ} (X Y z : Δ ⇒ C) (a : Δ ⇒ N) →
             Shifted X a z → Room X Y → Pos z → Between X Y
    stage₂ arch X Y z a zz room 0<z = do
      g , b , z+1<b ← arch+1 arch z
      stage₃ (X ∘ g) (Y ∘ g) (z ∘ g) (a ∘ g) b (zz ↑ g) (room ↑ g) (0<z ↑ g) z+1<b

  between-ℕ : IsArchimedean F → ∀ {Δ} (X Y : Δ ⇒ C) → Room X Y → Between X Y
  between-ℕ arch X Y room = do
    g , a , -X<a ← archimedean arch (F.- X)
    let z = X ∘ g F.+ ι ∘ a
        0<z : F.0# F.< z
        0<z = F.<-resp-≈ refl
                (H.+-congˡ _ (HP.-‿involutive _ (X ∘ g)) ○ H.+-comm _ (ι ∘ a) (X ∘ g))
                (OFP.<⇒0<- F (F.<-resp-≈ (F.∘-- X g) refl -X<a))
    stage₂ arch (X ∘ g) (Y ∘ g) z a (proved refl) (room ↑ g) (proved 0<z)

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

  -- public: ProofScaled.agda wraps it as a lemma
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

  private
    Qᶜ = Q.Carrier
    ‵inv : ∀ {v} {V : Obj → Set v} → Term V N → Term V Qᶜ
    ‵inv t = rQ ⊚ t
    C = F.Carrier

  private
    𝑥 : Var 0
    𝑥 = var 0
    𝑦 : Var 1
    𝑦 = var 1
    𝑡 : Var 2
    𝑡 = var 2

  -- ∃ q m. x < q ∧ q + 2/(m+1) < y
  denseᶠ : Fm (∙ ▹ C ▹ C)
  denseᶠ = ∃ᶠ[ q ∶ Qᶜ ] ∃ᶠ[ m ∶ N ]
    ( F._‵<_ 𝑥 (‵⌜_⌝ isRationals F q)
    ∧ᶠ F._‵<_ (‵⌜_⌝ isRationals F (q Q.‵+ ‵inv m Q.‵+ ‵inv m)) 𝑦)

  Dense⁺⁺ : ∀ {Γ} (x y : Γ ⇒ C) → Set (o ⊔ ℓ ⊔ e)
  Dense⁺⁺ x y = ((_ , x) , y) ⊪ denseᶠ

  private
    sub1-∘ : ∀ {Δ Δ′} (w : Δ ⇒ C) (h : Δ′ ⇒ Δ) → (w F.- F.1#) ∘ h ≈ w ∘ h F.- F.1#
    sub1-∘ w h = F.∘-− w F.1# h ○ H.+-congˡ _ (H.-‿cong _ (F.∘-1 h))

    scaled : IsArchimedean F → ∀ {Δ} (x y : Δ ⇒ C) (m : Δ ⇒ N) →
             x F.· (ι ∘ sucᴺ m) F.+ F.1# F.+ F.1# F.+ F.1# F.+ F.1# F.< y F.· (ι ∘ sucᴺ m) →
             Dense⁺⁺ x y
    scaled arch {Δ} x y m g = do
      j , n₁ , p ← obtain (between-ℕ F arch (x F.· M) (y F.· M F.- F.1# F.- F.1#) (proved g₂))
      h , n₂ , lr ← obtain p
      let k = j ∘ h
          n₁′ = n₁ ∘ h
          m′ = m ∘ k
          D = ι ∘ n₁′ F.- ι ∘ n₂
          l : ((x F.· M) ∘ j) ∘ h F.< D
          l = proof (proj₁ (unpair lr))
          r : D F.< ((y F.· M F.- F.1# F.- F.1#) ∘ j) ∘ h
          r = proof (proj₂ (unpair lr))
          l′ : (x ∘ k) F.· (ι ∘ sucᴺ m′) F.< D
          l′ = F.<-resp-≈ (assoc′ (x F.· M) j h ○ M∘ x k) refl l
          r₀ : D F.< (y F.· M) ∘ k F.- F.1# F.- F.1#
          r₀ = F.<-resp-≈ refl (assoc′ (y F.· M F.- F.1# F.- F.1#) j h
                 ○ sub1-∘ (y F.· M F.- F.1#) k ○ H.+-congʳ _ (sub1-∘ (y F.· M) k)) r
          r₂ : D F.+ F.1# F.+ F.1# F.< (y ∘ k) F.· (ι ∘ sucᴺ m′)
          r₂ = F.<-resp-≈ refl (H.+-congʳ _ (OFP.sub-add F _ _) ○ OFP.sub-add F _ _ ○ M∘ y k)
                 (F.+-mono-< F.1# (F.+-mono-< F.1# r₀))
          q = frac n₁′ n₂ m′
          both< = divide n₁′ n₂ m′ l′ r₂
          lo : (x ∘ j) ∘ h F.< ⌜_⌝ isRationals F q
          lo = F.<-resp-≈ (sym-assoc′ x j h) refl (proj₁ both<)
          hi : ⌜_⌝ isRationals F (q Q.+ invℚ m′ Q.+ invℚ m′) F.< (y ∘ j) ∘ h
          hi = F.<-resp-≈ refl (sym-assoc′ y j h) (proj₂ both<)
      give q (give m′ (both (proved lo) (proved hi)))
      where
      M = ι ∘ sucᴺ m
      M∘ : ∀ {Δ′} (w : Δ ⇒ C) (h : Δ′ ⇒ Δ) → (w F.· M) ∘ h ≈ (w ∘ h) F.· (ι ∘ sucᴺ (m ∘ h))
      M∘ {Δ′} w h = F.∘-· w M h ○ H.*-congˡ Δ′ (assoc ○ (refl⟩∘⟨ assoc))
      assoc′ : ∀ {A B} (w : Δ ⇒ C) (j : A ⇒ Δ) (h : B ⇒ A) → (w ∘ j) ∘ h ≈ w ∘ (j ∘ h)
      assoc′ w j h = assoc
      sym-assoc′ : ∀ {A B} (w : Δ ⇒ C) (j : A ⇒ Δ) (h : B ⇒ A) → w ∘ (j ∘ h) ≈ (w ∘ j) ∘ h
      sym-assoc′ w j h = sym-assoc
      g₂ : x F.· M F.+ F.1# F.+ F.1# F.< y F.· M F.- F.1# F.- F.1#
      g₂ = F.<-resp-≈ (H.+-congʳ Δ (OFP.add-sub F _ _) ○ OFP.add-sub F _ _) refl
             (F.+-mono-< (F.- F.1#) (F.+-mono-< (F.- F.1#) g))

  -- (y − x) t = 1
  private
    unitᶠ : Fm (∙ ▹ C ▹ C ▹ C)
    unitᶠ = (𝑦 F.‵- 𝑥) F.‵· 𝑡 ≐ F.‵1

    Inverts : ∀ {Γ} (x y t : Γ ⇒ C) → Set e
    Inverts x y t = (((_ , x) , y) , t) ⊪ unitᶠ

    unit : IsArchimedean F → ∀ {Γ} {x y t : Γ ⇒ C} → x F.< y → Inverts x y t → Dense⁺⁺ x y
    unit arch {Γ} {x} {y} {t} p dt = do
      g , m , tttt<m ← IsArchimedean.archimedean arch (t F.+ t F.+ t F.+ t)
      scaled arch (x ∘ g) (y ∘ g) m
        (gap F m (F.<-stable g p) (proof (dt ↑ g)) (F.<-resp-≈ (tttt∘ g) refl tttt<m))
      where
      tttt∘ : ∀ {Δ} (g : Δ ⇒ Γ) → (t F.+ t F.+ t F.+ t) ∘ g ≈ t ∘ g F.+ t ∘ g F.+ t ∘ g F.+ t ∘ g
      tttt∘ g = F.∘-+ (t F.+ t F.+ t) t g ○ H.+-congʳ _ (F.∘-+ (t F.+ t) t g ○ H.+-congʳ _ (F.∘-+ t t g))

  density⁺⁺ : IsArchimedean F → ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → Dense⁺⁺ x y
  density⁺⁺ arch p =
    let t , dt = F.inverse (F.#-inr (OFP.<⇒0<- F p))
    in unit arch p (proved dt)
