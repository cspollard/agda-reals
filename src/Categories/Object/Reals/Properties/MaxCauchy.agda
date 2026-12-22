{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Cauchy reals have binary maxima (Bishop–Bridges ch. 2, Prop. 2.6;
-- HoTT book §11.3).
--
-- For rationals the maximum is a definition by cases: it is r where
-- q < r and q elsewhere. The order on ℚ is a boolean test (lt?), so
-- the cases make one global morphism (`IsChoice`, `choice-maxOf`). It
-- moves by at most as much as its arguments (`choice-within`), so the
-- maxima of two regular rational sequences are again regular.
--
-- For x, y in the Cauchy reals: locally x and y are limits of regular
-- rational sequences q, r; the sequence of maxima has a limit l, and
-- maxima pass to limits (`limit-maxOf`), so l is a maximum of x and y.
-- Maxima are unique, so the local values descend to max : C × C ⇒ C,
-- as for the Dedekind reals (MaxDedekind).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Properties.MaxCauchy
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Lattice regular extensive as Lattice
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.Boolean regular extensive
  using (𝟚; true; false; if_then_else_; split; true≢false; ∘-if; if-cong)
open import Categories.Object.NaturalNumbers.Division regular extensive pnno using (if-at-true; if-at-false)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
open import Categories.Object.Reals.Specification regular extensive pnno
import Categories.Object.OrderedField.Properties regular extensive as OFP
open OFP using (add-sub; sub-add)
import Categories.Object.Reals.Properties.Cauchy regular extensive pnno as PC
import Categories.Object.Reals.Properties.Uniqueness regular extensive pnno as Uniq
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Analysis.Within regular extensive pnno as Wi
import Categories.Object.Reals.Analysis.Cauchy regular extensive pnno as AC
import Categories.Object.Reals.Analysis.Bridge regular extensive pnno as Br

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)
open CommutativeRing⇒ using (arr)

------------------------------------------------------------------------
-- In any ordered field

module _ (K : OrderedField) where
  private
    module K = OrderedField K
    module KH (Δ : Obj) = CommutativeRingᴬ (K.homRing Δ)
    open Lattice K using (IsMaxOf)
    C = K.Carrier

    -- a − b ≤ ε iff a ≤ b + ε
    le-plus : ∀ {Δ} {a b ε : Δ ⇒ C} → a K.- b K.≤ ε → a K.≤ b K.+ ε
    le-plus {Δ} {a} {b} {ε} p = OFP.≤-resp-≈ K (sub-add K a b) (KH.+-comm Δ ε b) (OFP.+-monoʳ-≤ K b p)

    le-minus : ∀ {Δ} {a b ε : Δ ⇒ C} → a K.≤ b K.+ ε → a K.- b K.≤ ε
    le-minus {Δ} {a} {b} {ε} p =
      OFP.≤-resp-≈ K refl (KH.+-congʳ Δ (KH.+-comm Δ b ε) ○ add-sub K ε b) (OFP.+-monoʳ-≤ K (K.- b) p)

  ----------------------------------------------------------------------
  -- A choice by a boolean between x and y that picks the larger:
  -- where b holds, x ≤ y; where it fails, y ≤ x.

  record IsChoice {Γ} (b : Γ ⇒ 𝟚) (x y : Γ ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
    field
      on-true  : ∀ {Δ} (h : Δ ⇒ Γ) → b ∘ h ≈ true → y ∘ h K.< x ∘ h → IsInitial Δ
      on-false : ∀ {Δ} (h : Δ ⇒ Γ) → b ∘ h ≈ false → x ∘ h K.< y ∘ h → IsInitial Δ

  choice-stable : ∀ {Γ Δ} {b : Γ ⇒ 𝟚} {x y : Γ ⇒ C} → IsChoice b x y → (g : Δ ⇒ Γ) →
                  IsChoice (b ∘ g) (x ∘ g) (y ∘ g)
  choice-stable ch g = record
    { on-true  = λ h t p → IsChoice.on-true ch (g ∘ h) (sym-assoc ○ t) (K.<-resp-≈ assoc assoc p)
    ; on-false = λ h u p → IsChoice.on-false ch (g ∘ h) (sym-assoc ○ u) (K.<-resp-≈ assoc assoc p)
    }

  module _ {Γ} {b : Γ ⇒ 𝟚} {x y : Γ ⇒ C} (ch : IsChoice b x y) where
    private
      m : Γ ⇒ C
      m = if b then y else x

      Parts : ∀ {Δ} → Δ ⇒ Γ → Set _
      Parts {Δ} g = Σ[ c ∈ BinaryCover Δ ] ((b ∘ g) ∘ e₁ c ≈ true × (b ∘ g) ∘ e₂ c ≈ false)

      at-t : ∀ {Δ E} (g : Δ ⇒ Γ) (k : E ⇒ Δ) → (b ∘ g) ∘ k ≈ true → (m ∘ g) ∘ k ≈ (y ∘ g) ∘ k
      at-t g k t = assoc ○ if-at-true (sym-assoc ○ t) ○ sym-assoc

      at-f : ∀ {Δ E} (g : Δ ⇒ Γ) (k : E ⇒ Δ) → (b ∘ g) ∘ k ≈ false → (m ∘ g) ∘ k ≈ (x ∘ g) ∘ k
      at-f g k u = assoc ○ if-at-false (sym-assoc ○ u) ○ sym-assoc

      tr : ∀ {Δ E} (g : Δ ⇒ Γ) (k : E ⇒ Δ) → (b ∘ g) ∘ k ≈ true →
           (y ∘ g) ∘ k K.< (x ∘ g) ∘ k → IsInitial E
      tr g k t p = IsChoice.on-true ch (g ∘ k) (sym-assoc ○ t) (K.<-resp-≈ assoc assoc p)

      fl : ∀ {Δ E} (g : Δ ⇒ Γ) (k : E ⇒ Δ) → (b ∘ g) ∘ k ≈ false →
           (x ∘ g) ∘ k K.< (y ∘ g) ∘ k → IsInitial E
      fl g k u p = IsChoice.on-false ch (g ∘ k) (sym-assoc ○ u) (K.<-resp-≈ assoc assoc p)

    choice-≥ˡ : x K.≤ if b then y else x
    choice-≥ˡ = K.mk≤ λ g p → go g p (split (b ∘ g))
      where
      go : ∀ {Δ} (g : Δ ⇒ Γ) → m ∘ g K.< x ∘ g → Parts g → IsInitial Δ
      go g p (c , t , u) = initial-glue c
        (tr g (e₁ c) t (K.<-resp-≈ (at-t g (e₁ c) t) refl (K.<-stable (e₁ c) p)))
        (K.<-irrefl (K.<-resp-≈ (at-f g (e₂ c) u) refl (K.<-stable (e₂ c) p)))

    choice-≥ʳ : y K.≤ if b then y else x
    choice-≥ʳ = K.mk≤ λ g p → go g p (split (b ∘ g))
      where
      go : ∀ {Δ} (g : Δ ⇒ Γ) → m ∘ g K.< y ∘ g → Parts g → IsInitial Δ
      go g p (c , t , u) = initial-glue c
        (K.<-irrefl (K.<-resp-≈ (at-t g (e₁ c) t) refl (K.<-stable (e₁ c) p)))
        (fl g (e₂ c) u (K.<-resp-≈ (at-f g (e₂ c) u) refl (K.<-stable (e₂ c) p)))

    choice-maxOf : IsMaxOf x y (if b then y else x)
    choice-maxOf g z = mk⇔
      (λ p → K.≤-<-trans (Wi.≤-stable K g choice-≥ˡ) p , K.≤-<-trans (Wi.≤-stable K g choice-≥ʳ) p)
      (λ (p , q) → go p q (split (b ∘ g)))
      where
      go : x ∘ g K.< z → y ∘ g K.< z → Parts g → m ∘ g K.< z
      go p q (c , t , u) = glue⟨⟩ {φ = K.<ₛ} c
        (K.<-resp-≈ (⟺ (at-t g (e₁ c) t)) refl (K.<-stable (e₁ c) q))
        (K.<-resp-≈ (⟺ (at-f g (e₂ c) u)) refl (K.<-stable (e₂ c) p))

    -- The least upper bound.
    choice-lub : ∀ {w : Γ ⇒ C} → x K.≤ w → y K.≤ w → if b then y else x K.≤ w
    choice-lub {w} hx hy = K.mk≤ λ g p → go g p (split (b ∘ g))
      where
      go : ∀ {Δ} (g : Δ ⇒ Γ) → w ∘ g K.< m ∘ g → Parts g → IsInitial Δ
      go g p (c , t , u) = initial-glue c
        (K._≤_.refute hy (g ∘ e₁ c) (K.<-resp-≈ assoc (at-t g (e₁ c) t ○ assoc) (K.<-stable (e₁ c) p)))
        (K._≤_.refute hx (g ∘ e₂ c) (K.<-resp-≈ assoc (at-f g (e₂ c) u ○ assoc) (K.<-stable (e₂ c) p)))

  -- Choices move by at most as much as their arguments.
  choice-within : ∀ {Γ} {b b′ : Γ ⇒ 𝟚} {x y x′ y′ ε : Γ ⇒ C} →
                  IsChoice b x y → IsChoice b′ x′ y′ → Within K ε x x′ → Within K ε y y′ →
                  Within K ε (if b then y else x) (if b′ then y′ else x′)
  choice-within ch ch′ wx wy =
    mkWithin (upper ch ch′ (Within.upper wx) (Within.upper wy))
             (upper ch′ ch (Within.lower wx) (Within.lower wy))
    where
    upper : ∀ {Γ} {b b′ : Γ ⇒ 𝟚} {x y x′ y′ ε : Γ ⇒ C} → IsChoice b x y → IsChoice b′ x′ y′ →
            x K.- x′ K.≤ ε → y K.- y′ K.≤ ε → (if b then y else x) K.- (if b′ then y′ else x′) K.≤ ε
    upper {ε = ε} ch ch′ u₁ u₂ = le-minus (choice-lub ch
      (K.≤-trans (le-plus u₁) (OFP.+-monoʳ-≤ K ε (choice-≥ˡ ch′)))
      (K.≤-trans (le-plus u₂) (OFP.+-monoʳ-≤ K ε (choice-≥ʳ ch′))))

  ----------------------------------------------------------------------
  -- Maxima pass to limits

  maxOf-≥ˡ : ∀ {Γ} {a b m : Γ ⇒ C} → IsMaxOf a b m → a K.≤ m
  maxOf-≥ˡ {a = a} M = K.mk≤ λ h p → K.<-irrefl (proj₁ (to (M h (a ∘ h)) p))

  module _ (arch : IsArchimedean K) where
    private
      r : ∀ {Δ} → Δ ⇒ N → Δ ⇒ C
      r n = 1/[1+_] K n

      -- Room for two steps of 1/(n+1) between u < z, locally.
      room : ∀ {Δ} {u z : Δ ⇒ C} → u K.< z →
             Locally (λ k → Σ[ n ∈ _ ⇒ N ] u ∘ k K.+ (r n K.+ r n) K.< z ∘ k)
      room {Δ} {u} {z} p = mapᴸ (λ k (n , le) → ℕ.suc (n ℕ.+ n) , go k n le) (AC.small K arch (OFP.<⇒0<- K p))
        where
        go : ∀ {D} (k : D ⇒ Δ) (n : D ⇒ N) → r n K.+ r n K.≤ (z K.- u) ∘ k →
             u ∘ k K.+ (r (ℕ.suc (n ℕ.+ n)) K.+ r (ℕ.suc (n ℕ.+ n))) K.< z ∘ k
        go {D} k n le = K.<-resp-≈ (KH.+-comm D _ _) refl (PC.shiftL K t)
          where
          t : r (ℕ.suc (n ℕ.+ n)) K.+ r (ℕ.suc (n ℕ.+ n)) K.< z ∘ k K.- u ∘ k
          t = K.<-resp-≈ (⟺ (Br.r-odd K n)) (K.∘-− z u k)
                (K.<-≤-trans (PC.<-add K (r n) (Wi.r-pos K n)) le)

      -- A later index leaves no less room.
      shrink : ∀ {Δ} {a z : Δ ⇒ C} (m i : Δ ⇒ N) →
               a K.+ (r m K.+ r m) K.< z → a K.+ (r (m ℕ.+ i) K.+ r (m ℕ.+ i)) K.< z
      shrink m i h = K.≤-<-trans
        (OFP.+-mono-≤ K K.≤-refl (OFP.+-mono-≤ K (Br.r-anti K m i) (Br.r-anti K m i))) h

      restrict : ∀ {Δ E} {a z : Δ ⇒ C} {n : Δ ⇒ N} (k : E ⇒ Δ) →
                 a K.+ (r n K.+ r n) K.< z → a ∘ k K.+ (r (n ∘ k) K.+ r (n ∘ k)) K.< z ∘ k
      restrict {E = E} {a} {n = n} k h =
        K.<-resp-≈ (K.∘-+ a _ k ○ KH.+-congˡ E (K.∘-+ (r n) (r n) k ○ KH.+-cong E assoc assoc)) refl
          (K.<-stable k h)

    -- Squeeze along a common index (internal to limit-maxOf).
    module _ {Γ} {A B S : Γ ×ᶜ N ⇒ C} {x y l : Γ ⇒ C}
             (la : IsLimit K A x) (lb : IsLimit K B y) (ls : IsLimit K S l)
             (M : IsMaxOf A B S) where
      private
        At : ∀ {Δ} → (Γ ×ᶜ N ⇒ C) → Δ ⇒ Γ → Δ ⇒ N → Δ ⇒ C
        At f g n = f ∘ ⟨ g , n ⟩

        -- x + 2/(n+1) < z and y + 2/(n+1) < z give l < z.
        below : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) (z : Δ ⇒ C) →
                x ∘ g K.+ (r n K.+ r n) K.< z → y ∘ g K.+ (r n K.+ r n) K.< z → l ∘ g K.< z
        below {Δ} g n z hx hy =
          K.<-resp-≈ refl (sub-add K z (r n))
            (PC.K-right K Sn<
              (Within.lower (IsLimit.converges ls g n)))
          where
          η = r n
          step : ∀ {f : Γ ×ᶜ N ⇒ C} {v : Γ ⇒ C} → IsLimit K f v →
                 v ∘ g K.+ (η K.+ η) K.< z → At f g n K.< z K.- η
          step {f} {v} lf hv = PC.shiftR K (K.≤-<-trans
            (OFP.≤-resp-≈ K refl (KH.+-assoc Δ _ η η)
              (OFP.+-monoʳ-≤ K η (le-plus (Within.upper (IsLimit.converges lf g n)))))
            hv)
          Sn< : At S g n K.< z K.- η
          Sn< = from (M ⟨ g , n ⟩ (z K.- η)) (step la hx , step lb hy)

        -- x ≤ l (and y ≤ l): x ≤ Aₙ + η ≤ Sₙ + η ≤ l + 2η.
        above : ∀ {f : Γ ×ᶜ N ⇒ C} {v : Γ ⇒ C} → IsLimit K f v → f K.≤ S → v K.≤ l
        above {f} {v} lf f≤S = K.mk≤ λ g p → go g (room p)
          where
          go : ∀ {Δ} (g : Δ ⇒ Γ) →
               Locally (λ k → Σ[ n ∈ _ ⇒ N ] (l ∘ g) ∘ k K.+ (r n K.+ r n) K.< (v ∘ g) ∘ k) → IsInitial Δ
          go {Δ} g (c ▸ (n , h)) = initial-local c (K.<-irrefl (K.≤-<-trans chain
              (K.<-resp-≈ (KH.+-congʳ D assoc) assoc h)))
            where
            D = Γ′ c
            G = g ∘ cover c
            η = r n
            chain : v ∘ G K.≤ l ∘ G K.+ (η K.+ η)
            chain = K.≤-trans (le-plus (Within.lower (IsLimit.converges lf G n)))
                   (K.≤-trans (OFP.+-monoʳ-≤ K η (Wi.≤-stable K ⟨ G , n ⟩ f≤S))
                   (OFP.≤-resp-≈ K refl (KH.+-assoc D _ η η)
                     (OFP.+-monoʳ-≤ K η (le-plus (Within.upper (IsLimit.converges ls G n))))))

      limit-maxOf : IsMaxOf x y l
      limit-maxOf g z = mk⇔
        (λ p → K.≤-<-trans (Wi.≤-stable K g (above la (maxOf-≥ˡ M))) p
             , K.≤-<-trans (Wi.≤-stable K g (above lb (maxOf-≥ˡ (swapMax M)))) p)
        (λ (p , q) → go p q)
        where
        swapMax : ∀ {Ξ} {a b m : Ξ ⇒ C} → IsMaxOf a b m → IsMaxOf b a m
        swapMax M′ h w = mk⇔ (λ p → let (s , t) = to (M′ h w) p in t , s)
                             (λ (s , t) → from (M′ h w) (t , s))
        Room : ∀ {Δ} → Δ ⇒ C → Δ ⇒ C → Set _
        Room u w = Locally (λ k → Σ[ n ∈ _ ⇒ N ] u ∘ k K.+ (r n K.+ r n) K.< w ∘ k)

        go : x ∘ g K.< z → y ∘ g K.< z → l ∘ g K.< z
        go p q = go₁ (room p)
          where
          go₁ : Room (x ∘ g) z → l ∘ g K.< z
          go₁ (c₁ ▸ (n₁ , h₁)) = go₂ (room (K.<-stable k₁ q))
            where
            k₁ = cover c₁
            go₂ : Room ((y ∘ g) ∘ k₁) (z ∘ k₁) → l ∘ g K.< z
            go₂ (c₂ ▸ (n₂ , h₂)) = ⊩-local⟨⟩ {φ = K.<ₛ} (c₁ ⊙ c₂)
              (K.<-resp-≈ sym-assoc refl
                (below (g ∘ (k₁ ∘ k₂)) n (z ∘ (k₁ ∘ k₂))
                  (K.<-resp-≈ (KH.+-congʳ D (assoc ○ assoc)) assoc (shrink n₁′ n₂ (restrict k₂ h₁)))
                  (K.<-resp-≈ (KH.+-congʳ D (assoc ○ assoc) ○ KH.+-congˡ D (KH.+-cong D rc rc)) assoc (shrink n₂ n₁′ h₂))))
              where
              k₂ = cover c₂
              D = Γ′ c₂
              n₁′ = n₁ ∘ k₂
              n = n₁′ ℕ.+ n₂
              rc : r (n₂ ℕ.+ n₁′) ≈ r n
              rc = refl⟩∘⟨ ℕ.+-comm n₂ n₁′

------------------------------------------------------------------------
-- The Cauchy reals

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (R : CauchyReals isRationals) where
  private
    module R = CauchyReals R
    RF = R.orderedField
    module F = OrderedField RF
    module FH (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    C = F.Carrier
    Qᶜ = CommutativeRing.Carrier ℚ
    Qo = Ordered.orderedField isRationals
    module Qo = OrderedField Qo
    open Lattice RF using (Max; IsMaxOf; maxOf-resp; maxOf-stable; maxOf-unique; maxOf-local; maxOf⇒IsMax)
    arch = Uniq.approximable⇒archimedean isRationals RF R.isRationallyApproximable

    E = embed isRationals RF

    ⌜_⌝F : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ C
    ⌜ q ⌝F = arr E ∘ q

    lt? = Ordered.lt? isRationals

    -- The larger of two rationals, in C.
    mq : ∀ {Δ} (q r : Δ ⇒ Qᶜ) → Δ ⇒ C
    mq q r = if lt? ∘ ⟨ q , r ⟩ then ⌜ r ⌝F else ⌜ q ⌝F

    lt?-at : ∀ {Δ D} (q r : Δ ⇒ Qᶜ) (h : D ⇒ Δ) → (lt? ∘ ⟨ q , r ⟩) ∘ h ≈ lt? ∘ ⟨ q ∘ h , r ∘ h ⟩
    lt?-at q r h = pullʳ ⟨⟩∘

    mq-choice : ∀ {Δ} (q r : Δ ⇒ Qᶜ) → IsChoice RF (lt? ∘ ⟨ q , r ⟩) ⌜ q ⌝F ⌜ r ⌝F
    mq-choice q r = record
      { on-true  = λ h t p → F.<-asym
          (Ordered.hom-< isRationals RF E (from (Ordered.<?-correct isRationals) (⟺ (lt?-at q r h) ○ t)))
          (F.<-resp-≈ assoc assoc p)
      ; on-false = λ h u p → true≢false
          (⟺ (to (Ordered.<?-correct isRationals) (Ordered.hom-reflect isRationals RF E (F.<-resp-≈ assoc assoc p)))
           ○ ⟺ (lt?-at q r h) ○ u)
      }

    mq-at : ∀ {Δ D} (q r : Δ ⇒ Qᶜ) (h : D ⇒ Δ) → mq q r ∘ h ≈ mq (q ∘ h) (r ∘ h)
    mq-at q r h = ∘-if (lt? ∘ ⟨ q , r ⟩) ⌜ r ⌝F ⌜ q ⌝F h ○ if-cong (lt?-at q r h) assoc assoc

    -- Maxima of regular rational sequences are regular.
    mq-regular : ∀ {Γ} {q r : Γ ×ᶜ N ⇒ Qᶜ} → IsRegular RF ⌜ q ⌝F → IsRegular RF ⌜ r ⌝F →
                 IsRegular RF (mq q r)
    mq-regular {q = q} {r} rq rr = record
      { modulus = λ g m n → Wi.within-resp RF refl (⟺ (mq-at q r ⟨ g , m ⟩)) (⟺ (mq-at q r ⟨ g , n ⟩))
          (choice-within RF (mq-choice (q ∘ ⟨ g , m ⟩) (r ∘ ⟨ g , m ⟩)) (mq-choice (q ∘ ⟨ g , n ⟩) (r ∘ ⟨ g , n ⟩))
            (Wi.within-resp RF refl assoc assoc (IsRegular.modulus rq g m n))
            (Wi.within-resp RF refl assoc assoc (IsRegular.modulus rr g m n)))
      }

    regular-stable : ∀ {Γ Δ} {x : Γ ×ᶜ N ⇒ C} (h : Δ ⇒ Γ) → IsRegular RF x → IsRegular RF (x ∘ (h ⁂ id))
    regular-stable {x = x} h reg = record
      { modulus = λ g m n → Wi.within-resp RF refl (⟺ (pt m)) (⟺ (pt n)) (IsRegular.modulus reg (h ∘ g) m n) }
      where
      pt : ∀ {D} {g : D ⇒ _} (k : D ⇒ N) → (x ∘ (h ⁂ id)) ∘ ⟨ g , k ⟩ ≈ x ∘ ⟨ h ∘ g , k ⟩
      pt k = pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)

    -- Locally, x and y have a maximum.
    max-at : ∀ {Γ} (x y : Γ ⇒ C) → Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (x ∘ k) (y ∘ k) v)
    max-at {Γ} x y = go₁ (IsRationallyApproximable.approximate R.isRationallyApproximable x)
      where
      Approx : ∀ {Δ} → Δ ⇒ C → Set _
      Approx z = Locally (λ k → Σ[ q ∈ _ ×ᶜ N ⇒ Qᶜ ] (IsRegular RF ⌜ q ⌝F × IsLimit RF ⌜ q ⌝F (z ∘ k)))

      go₁ : Approx x → Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (x ∘ k) (y ∘ k) v)
      go₁ (c₁ ▸ (q , rq , lq)) = go₂ (IsRationallyApproximable.approximate R.isRationallyApproximable (y ∘ k₁))
        where
        k₁ = cover c₁
        go₂ : Approx (y ∘ k₁) → Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (x ∘ k) (y ∘ k) v)
        go₂ (c₂ ▸ (r , rr , lr)) = go₃ (IsCauchyComplete.limit R.isCauchyComplete (mq q′ r) (mq-regular rq′ rr))
          where
          k₂ = cover c₂
          q′ = q ∘ (k₂ ⁂ id)
          rq′ : IsRegular RF ⌜ q′ ⌝F
          rq′ = record { modulus = λ g m n →
            Wi.within-resp RF refl (assoc ⟩∘⟨refl) (assoc ⟩∘⟨refl)
              (IsRegular.modulus (regular-stable {x = ⌜ q ⌝F} k₂ rq) g m n) }
          lq′ : IsLimit RF ⌜ q′ ⌝F ((x ∘ k₁) ∘ k₂)
          lq′ = PC.limit-resp RF assoc refl (PC.limit-stable RF k₂ lq)
          go₃ : Locally (λ k → Σ[ l ∈ _ ⇒ C ] IsLimit RF (mq q′ r ∘ (k ⁂ id)) l) →
                Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (x ∘ k) (y ∘ k) v)
          go₃ (c₃ ▸ (l , ll)) = (c₁ ⊙ c₂ ⊙ c₃) ▸ (l , maxOf-resp (assoc ○ assoc) (assoc ○ assoc) refl
            (limit-maxOf RF arch (PC.limit-stable RF k₃ lq′) (PC.limit-stable RF k₃ lr) ll
              (maxOf-stable (choice-maxOf RF (mq-choice q′ r)) (k₃ ⁂ id))))
            where
            k₃ = cover c₃

  cauchy-max : Max
  cauchy-max = go (max-at π₁ π₂)
    where
    max-from : (c : Cover (C ×ᶜ C)) (v : Γ′ c ⇒ C) → IsMaxOf (π₁ ∘ cover c) (π₂ ∘ cover c) v → Max
    max-from c v M = record
      { maxᶜ  = proj₁ d
      ; isMax = maxOf⇒IsMax (maxOf-local c (maxOf-resp refl refl (⟺ (proj₂ d)) M))
      }
      where
      d = descend c v λ h g eq →
        maxOf-unique (maxOf-stable M h)
          (maxOf-resp (assoc ○ (refl⟩∘⟨ ⟺ eq) ○ sym-assoc) (assoc ○ (refl⟩∘⟨ ⟺ eq) ○ sym-assoc) refl
            (maxOf-stable M g))

    go : Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (π₁ ∘ k) (π₂ ∘ k) v) → Max
    go (c ▸ (v , M)) = max-from c v M
