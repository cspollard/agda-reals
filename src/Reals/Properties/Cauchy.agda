{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Cauchy reals map into every Archimedean, Cauchy-complete field
-- (cf. HoTT book §11.3–11.4; Bishop–Bridges ch. 2).
--
-- Let C be Archimedean and rationally approximable, and F Archimedean
-- with limits of regular rational sequences (IsRationallyCauchyComplete). Each x : C is locally the limit of a regular
-- sequence of rationals q; the same sequence is regular in F, so it has
-- a limit l there. A rational lies below x iff it lies below l (shared
-- limits, `lim-below`), so l is the image of x (Images.agda), and the
-- images assemble into a map C ⇒ F (`fromCauchy`).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.Cauchy
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N) renaming (zero to zeroᴺ)
open import Categories.Object.NumberObjects cartesian pnno
open import Reals.Specification regular extensive pnno
open import Reals.Properties.Density regular extensive pnno
  using (Dense; density; Dense⁺⁺; density⁺⁺; invℚ; ⌜invℚ⌝; 1/[1+]-pos; add-sub; sub-add; sub-∘)
open import Reals.Properties.Images regular extensive pnno using (<-local; module Sum; module Map)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⁂∘⟨⟩; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)
open CommutativeRing⇒ using (arr)

------------------------------------------------------------------------
-- ≤ in any ordered field

module _ (K : OrderedField) where
  private
    module K = OrderedField K
    module KH (Δ : Obj) = CommutativeRingᴬ (K.homRing Δ)

  ≤-resp-≈ : ∀ {Δ} {x x′ y y′ : Δ ⇒ K.Carrier} → x ≈ x′ → y ≈ y′ → x K.≤ y → x′ K.≤ y′
  ≤-resp-≈ x≈ y≈ (K.mk≤ f) = K.mk≤ λ g p → f g (K.<-resp-≈ (⟺ y≈ ⟩∘⟨refl) (⟺ x≈ ⟩∘⟨refl) p)

  +-cancel-< : ∀ {Δ} {x y : Δ ⇒ K.Carrier} (z : Δ ⇒ K.Carrier) → x K.+ z K.< y K.+ z → x K.< y
  +-cancel-< {x = x} {y} z p = K.<-resp-≈ (add-sub K x z) (add-sub K y z) (K.+-mono-< (K.- z) p)

  +-mono-≤ : ∀ {Δ} {x y : Δ ⇒ K.Carrier} (z : Δ ⇒ K.Carrier) → x K.≤ y → x K.+ z K.≤ y K.+ z
  +-mono-≤ {x = x} {y} z (K.mk≤ f) = K.mk≤ λ g p →
    f g (+-cancel-< (z ∘ g) (K.<-resp-≈ (K.∘-+ y z g) (K.∘-+ x z g) p))

  -- a + e < b and b − c ≤ e give a < c.
  K-left : ∀ {Δ} {a e b c : Δ ⇒ K.Carrier} → a K.+ e K.< b → b K.- c K.≤ e → a K.< c
  K-left {Δ} {a} {e} {b} {c} p le =
    +-cancel-< e (K.<-≤-trans p (≤-resp-≈ (sub-add K b c) (KH.+-comm Δ e c) (+-mono-≤ c le)))

  -- b < a and c − b ≤ e give c < a + e.
  K-right : ∀ {Δ} {a e b c : Δ ⇒ K.Carrier} → b K.< a → c K.- b K.≤ e → c K.< a K.+ e
  K-right {Δ} {a} {e} {b} {c} p le =
    K.≤-<-trans (≤-resp-≈ (sub-add K c b) (KH.+-comm Δ e b) (+-mono-≤ b le)) (K.+-mono-< e p)

  -- a < b − e iff a + e < b.
  shiftL : ∀ {Δ} {a b e : Δ ⇒ K.Carrier} → a K.< b K.- e → a K.+ e K.< b
  shiftL {b = b} {e} p = K.<-resp-≈ refl (sub-add K b e) (K.+-mono-< e p)

  shiftR : ∀ {Δ} {a b e : Δ ⇒ K.Carrier} → a K.+ e K.< b → a K.< b K.- e
  shiftR {a = a} {e = e} p = K.<-resp-≈ (add-sub K a e) refl (K.+-mono-< (K.- e) p)

  -- y − e < y < y + e for e > 0.
  sub-< : ∀ {Δ} {e : Δ ⇒ K.Carrier} (y : Δ ⇒ K.Carrier) → K.0# K.< e → y K.- e K.< y
  sub-< {Δ} {e} y p = K.<-resp-≈ (KH.+-identityˡ Δ _) (KH.+-comm Δ e _ ○ sub-add K y e) (K.+-mono-< (y K.- e) p)

  <-add : ∀ {Δ} {e : Δ ⇒ K.Carrier} (y : Δ ⇒ K.Carrier) → K.0# K.< e → y K.< y K.+ e
  <-add {Δ} {e} y p = K.<-resp-≈ (KH.+-identityˡ Δ y) (KH.+-comm Δ e y) (K.+-mono-< y p)

  -- a − b ≤ e as soon as b + e < a holds only at initial stages.
  ≤-intro : ∀ {Δ} {a b e : Δ ⇒ K.Carrier} →
            (∀ {D} (h : D ⇒ Δ) → b ∘ h K.+ e ∘ h K.< a ∘ h → IsInitial D) → a K.- b K.≤ e
  ≤-intro {a = a} {b} k = K.mk≤ λ {D} h p →
    k h (K.<-resp-≈ (KH.+-comm D _ _) refl (shiftL (K.<-resp-≈ refl (sub-∘ K a b h) p)))

  -- a + e₁ < b, c + e₂ < a and b − c ≤ e₁ + e₂ are incompatible.
  clash : ∀ {Δ} {a b c e₁ e₂ : Δ ⇒ K.Carrier} →
          a K.+ e₁ K.< b → c K.+ e₂ K.< a → b K.- c K.≤ e₁ K.+ e₂ → IsInitial Δ
  clash {Δ} {a} {b} {c} {e₁} {e₂} p q le = K.<-asym
    (+-cancel-< e₁ (K.<-≤-trans p (≤-resp-≈ (sub-add K b c) eq (+-mono-≤ c le)))) q
    where
    eq : (e₁ K.+ e₂) K.+ c ≈ (c K.+ e₂) K.+ e₁
    eq = KH.+-comm Δ _ c ○ KH.+-congˡ Δ (KH.+-comm Δ e₁ e₂) ○ ⟺ (KH.+-assoc Δ c e₂ e₁)

  within-resp : ∀ {Δ} {ε ε′ a a′ b b′ : Δ ⇒ K.Carrier} → ε ≈ ε′ → a ≈ a′ → b ≈ b′ →
                Within K ε a b → Within K ε′ a′ b′
  within-resp {Δ} ε≈ a≈ b≈ w = mkWithin
    (≤-resp-≈ (KH.+-cong Δ a≈ (KH.-‿cong Δ b≈)) ε≈ (Within.upper w))
    (≤-resp-≈ (KH.+-cong Δ b≈ (KH.-‿cong Δ a≈)) ε≈ (Within.lower w))

  limit-resp : ∀ {Γ} {x x′ : Γ ×ᶜ N ⇒ K.Carrier} {l l′ : Γ ⇒ K.Carrier} → x ≈ x′ → l ≈ l′ →
               IsLimit K x l → IsLimit K x′ l′
  limit-resp x≈ l≈ lim = record
    { converges = λ g n → within-resp refl (x≈ ⟩∘⟨refl) (l≈ ⟩∘⟨refl) (IsLimit.converges lim g n) }

  limit-stable : ∀ {Γ Δ} {x : Γ ×ᶜ N ⇒ K.Carrier} {l : Γ ⇒ K.Carrier} (h : Δ ⇒ Γ) →
                 IsLimit K x l → IsLimit K (x ∘ (h ⁂ id)) (l ∘ h)
  limit-stable h lim = record
    { converges = λ g n → within-resp refl
        (⟺ (assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)))) sym-assoc
        (IsLimit.converges lim (h ∘ g) n) }

------------------------------------------------------------------------
-- Rational sequences across two fields

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where
  private
    module ℚ = CommutativeRing ℚ
    Qᶜ = ℚ.Carrier

    emb : ∀ (K : OrderedField) {Δ} → Δ ⇒ Qᶜ → Δ ⇒ OrderedField.Carrier K
    emb K q = arr (embed isRationals K) ∘ q

    transferQ = Sum.transferQ isRationals

  -- ≤ between rationals is the same in every field.
  ≤Q : ∀ (G H : OrderedField) {Δ} {u v : Δ ⇒ Qᶜ} →
       OrderedField._≤_ G (emb G u) (emb G v) → OrderedField._≤_ H (emb H u) (emb H v)
  ≤Q G H (OrderedField.mk≤ f) = H.mk≤ λ g p →
    f g (G.<-resp-≈ sym-assoc sym-assoc (transferQ H G (H.<-resp-≈ assoc assoc p)))
    where
    module G = OrderedField G
    module H = OrderedField H

  -- A regular sequence of rationals is regular in every field.
  regular-transfer : ∀ (G H : OrderedField) {Γ} {q : Γ ×ᶜ N ⇒ Qᶜ} →
                     IsRegular G (emb G q) → IsRegular H (emb H q)
  regular-transfer G H {q = q} reg = record
    { modulus = λ g m n → let w = IsRegular.modulus reg g m n in
        mkWithin (tr (Within.upper w)) (tr (Within.lower w)) }
    where
    module G = OrderedField G
    module H = OrderedField H

    lhs : ∀ (K : OrderedField) {Δ} (u w : Δ ⇒ _) →
          emb K (q ∘ u ℚ.- q ∘ w) ≈ OrderedField._-_ K (emb K q ∘ u) (emb K q ∘ w)
    lhs K {Δ} u w = Sum.Alg.e-sub isRationals K _ _
                  ○ CommutativeRingᴬ.+-cong (OrderedField.homRing K Δ) sym-assoc
                      (CommutativeRingᴬ.-‿cong (OrderedField.homRing K Δ) sym-assoc)

    eps : ∀ (K : OrderedField) {Δ} (m n : Δ ⇒ N) →
          emb K (invℚ isRationals K m ℚ.+ invℚ isRationals K n) ≈
          OrderedField._+_ K (1/[1+_] K m) (1/[1+_] K n)
    eps K {Δ} m n = arr-+ (embed isRationals K) _ _
                  ○ CommutativeRingᴬ.+-cong (OrderedField.homRing K Δ)
                      (⌜invℚ⌝ isRationals K m) (⌜invℚ⌝ isRationals K n)

    tr : ∀ {Δ} {u w : Δ ⇒ _} {m n : Δ ⇒ N} →
         (emb G q ∘ u) G.- (emb G q ∘ w) G.≤ 1/[1+_] G m G.+ 1/[1+_] G n →
         (emb H q ∘ u) H.- (emb H q ∘ w) H.≤ 1/[1+_] H m H.+ 1/[1+_] H n
    tr {u = u} {w} {m} {n} p = ≤-resp-≈ H (lhs H u w) (eps H m n)
      (≤Q G H (≤-resp-≈ G (⟺ (lhs G u w)) (⟺ (eps G m n)) p))

  -- Shared limits: if a rational sequence converges to x in G and to l
  -- in H, the same rationals lie below (above) x and l.
  module _ (G : OrderedField) (archG : IsArchimedean G) (H : OrderedField) where
    private
      module G = OrderedField G
      module H = OrderedField H
      module GH (Δ : Obj) = CommutativeRingᴬ (G.homRing Δ)
      module HH (Δ : Obj) = CommutativeRingᴬ (H.homRing Δ)

    lim-below : ∀ {Γ} {q : Γ ×ᶜ N ⇒ Qᶜ} {x : Γ ⇒ G.Carrier} {l : Γ ⇒ H.Carrier} →
                IsLimit G (emb G q) x → IsLimit H (emb H q) l →
                ∀ {Δ} (g : Δ ⇒ Γ) (p : Δ ⇒ Qᶜ) → emb G p G.< x ∘ g → emb H p H.< l ∘ g
    lim-below {Γ} {q} {x} {l} limG limH {Δ} g p p<x =
      go (density⁺⁺ isRationals G archG {x = emb G p} {y = x ∘ g} p<x)
      where
      go : Dense⁺⁺ isRationals G (emb G p) (x ∘ g) → emb H p H.< l ∘ g
      go (c , s , m , l₁ , r₁) =
        <-local H c (H.<-resp-≈ sym-assoc sym-assoc (H.<-trans p<s s<l))
        where
        h = g ∘ cover c
        i = invℚ isRationals G m
        qm = q ∘ ⟨ h , m ⟩
        sG : emb G (s ℚ.+ i) G.< emb G qm
        sG = K-left G (G.<-resp-≈ (arr-+ (embed isRationals G) _ _) assoc r₁)
               (≤-resp-≈ G (GH.+-congˡ _ (GH.-‿cong _ assoc)) (⟺ (⌜invℚ⌝ isRationals G m))
                 (Within.lower (IsLimit.converges limG h m)))
        s<l : emb H s H.< l ∘ h
        s<l = K-left H (H.<-resp-≈ (arr-+ (embed isRationals H) _ _) refl (transferQ G H sG))
                (≤-resp-≈ H (HH.+-congʳ _ assoc) (⟺ (⌜invℚ⌝ isRationals H m))
                  (Within.upper (IsLimit.converges limH h m)))
        p<s : emb H (p ∘ cover c) H.< emb H s
        p<s = transferQ G H (G.<-resp-≈ assoc refl l₁)

    lim-above : ∀ {Γ} {q : Γ ×ᶜ N ⇒ Qᶜ} {x : Γ ⇒ G.Carrier} {l : Γ ⇒ H.Carrier} →
                IsLimit G (emb G q) x → IsLimit H (emb H q) l →
                ∀ {Δ} (g : Δ ⇒ Γ) (p : Δ ⇒ Qᶜ) → x ∘ g G.< emb G p → l ∘ g H.< emb H p
    lim-above {Γ} {q} {x} {l} limG limH {Δ} g p x<p =
      go (density⁺⁺ isRationals G archG {x = x ∘ g} {y = emb G p} x<p)
      where
      go : Dense⁺⁺ isRationals G (x ∘ g) (emb G p) → l ∘ g H.< emb H p
      go (c , s , m , l₁ , r₁) =
        <-local H c (H.<-resp-≈ sym-assoc sym-assoc (H.<-trans l<s s<p))
        where
        h = g ∘ cover c
        i = invℚ isRationals G m
        qm = q ∘ ⟨ h , m ⟩
        qG : emb G qm G.< emb G (s ℚ.+ i)
        qG = G.<-resp-≈ refl (⟺ (arr-+ (embed isRationals G) _ _))
               (K-right G (G.<-resp-≈ assoc refl l₁)
                 (≤-resp-≈ G (GH.+-congʳ _ assoc) (⟺ (⌜invℚ⌝ isRationals G m))
                   (Within.upper (IsLimit.converges limG h m))))
        l<s : l ∘ h H.< emb H (s ℚ.+ i ℚ.+ i)
        l<s = H.<-resp-≈ refl (⟺ (arr-+ (embed isRationals H) _ _))
                (K-right H (transferQ G H qG)
                  (≤-resp-≈ H (HH.+-congˡ _ (HH.-‿cong _ assoc)) (⟺ (⌜invℚ⌝ isRationals H m))
                    (Within.lower (IsLimit.converges limH h m))))
        s<p : emb H (s ℚ.+ i ℚ.+ i) H.< emb H (p ∘ cover c)
        s<p = transferQ G H (G.<-resp-≈ refl assoc r₁)

  ----------------------------------------------------------------------
  -- The map

  module _ (C : OrderedField) (archC : IsArchimedean C)
           (approx : IsRationallyApproximable isRationals C)
           (F : OrderedField) (archF : IsArchimedean F)
           (cc : IsRationallyCauchyComplete isRationals F) where
    private
      module C = OrderedField C
      module F = OrderedField F
      open Map isRationals C archC F archF using (IsImage; fromImages)

      -- Locally, the limit in F of a rational approximation is an image.
      exists : ∀ {Γ} (x : Γ ⇒ C.Carrier) →
               Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ F.Carrier ] IsImage (x ∘ cover c) v
      exists {Γ} x = go (IsRationallyApproximable.approximate approx x)
        where
        go : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ×ᶜ N ⇒ Qᶜ ]
               (IsRegular C (emb C q) × IsLimit C (emb C q) (x ∘ cover c)) →
             Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ F.Carrier ] IsImage (x ∘ cover c) v
        go (c , q , reg , lim) = go₂ (IsRationallyCauchyComplete.limitℚ cc q (regular-transfer C F reg))
          where
          go₂ : Σ[ d ∈ Cover (Γ′ c) ] Σ[ l ∈ Γ′ d ⇒ F.Carrier ] IsLimit F (emb F q ∘ (cover d ⁂ id)) l →
                Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ F.Carrier ] IsImage (x ∘ cover c) v
          go₂ (d , l , limF) = c ⊙ d , l , record
            { below = λ g p → mk⇔ (lim-below C archC F limC′ limF′ g p) (lim-below F archF C limF′ limC′ g p)
            ; above = λ g p → mk⇔ (lim-above C archC F limC′ limF′ g p) (lim-above F archF C limF′ limC′ g p)
            }
            where
            q′ = q ∘ (cover d ⁂ id)
            limC′ : IsLimit C (emb C q′) (x ∘ cover (c ⊙ d))
            limC′ = limit-resp C assoc assoc (limit-stable C (cover d) lim)
            limF′ : IsLimit F (emb F q′) l
            limF′ = limit-resp F assoc refl limF

    fromCauchy : OrderedField⇒ C F
    fromCauchy = fromImages exists

  ----------------------------------------------------------------------
  -- Archimedean + Dedekind complete ⇒ Cauchy complete.
  --
  -- A regular sequence x determines the cut
  --   L = {q | ∃ n. q + 1/(n+1) < xₙ},  U = {q | ∃ n. xₙ + 1/(n+1) < q},
  -- and the value of the cut is the limit of x.

  module _ (F : OrderedField) (arch : IsArchimedean F) where
    private
      module F = OrderedField F
      module FH (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
      E = embed isRationals F
      Qo = Ordered.orderedField isRationals
      module Qo = OrderedField Qo

      ε : ∀ {Δ} → Δ ⇒ N → Δ ⇒ F.Carrier
      ε n = 1/[1+_] F n

      ⌜_⌝F : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ F.Carrier
      ⌜ q ⌝F = emb F q

      -- Restricting along k.
      rx : ∀ {Γ D D′} (x : Γ ×ᶜ N ⇒ F.Carrier) (a : D ⇒ Γ) (n : D ⇒ N) (k : D′ ⇒ D) →
           (x ∘ ⟨ a , n ⟩) ∘ k ≈ x ∘ ⟨ a ∘ k , n ∘ k ⟩
      rx x a n k = assoc ○ (refl⟩∘⟨ ⟨⟩∘)

      r+ : ∀ {Γ D D′} (x : Γ ×ᶜ N ⇒ F.Carrier) (a : D ⇒ Γ) (n : D ⇒ N) (k : D′ ⇒ D) →
           (x ∘ ⟨ a , n ⟩ F.+ ε n) ∘ k ≈ x ∘ ⟨ a ∘ k , n ∘ k ⟩ F.+ ε (n ∘ k)
      r+ x a n k = F.∘-+ _ _ k ○ FH.+-cong _ (rx x a n k) assoc

      r- : ∀ {Γ D D′} (x : Γ ×ᶜ N ⇒ F.Carrier) (a : D ⇒ Γ) (n : D ⇒ N) (k : D′ ⇒ D) →
           (x ∘ ⟨ a , n ⟩ F.- ε n) ∘ k ≈ x ∘ ⟨ a ∘ k , n ∘ k ⟩ F.- ε (n ∘ k)
      r- x a n k = sub-∘ F _ _ k ○ FH.+-cong _ (rx x a n k) (FH.-‿cong _ assoc)

      rq+ : ∀ {D D′} (q : D ⇒ Qᶜ) (n : D ⇒ N) (k : D′ ⇒ D) →
            (⌜ q ⌝F F.+ ε n) ∘ k ≈ ⌜ q ∘ k ⌝F F.+ ε (n ∘ k)
      rq+ q n k = F.∘-+ _ _ k ○ FH.+-cong _ assoc assoc

    -- The cut of a sequence.
    module Seq {Γ} (x : Γ ×ᶜ N ⇒ F.Carrier) where
      private
        P = (Γ ×ᶜ Qᶜ) ×ᶜ N
        xₙ : P ⇒ F.Carrier
        xₙ = x ∘ ⟨ π₁ ∘ π₁ , π₂ ⟩
        qₙ : P ⇒ F.Carrier
        qₙ = ⌜ π₂ ∘ π₁ ⌝F F.+ ε π₂
        φL φU : Sub P
        φL = ⟨ qₙ , xₙ F.+ F.0# ⟩ ^* F.<ₛ
        φU = ⟨ xₙ F.+ ε π₂ , ⌜ π₂ ∘ π₁ ⌝F ⟩ ^* F.<ₛ

      L U : Sub (Γ ×ᶜ Qᶜ)
      L = ∃ₛ π₁ φL
      U = ∃ₛ π₁ φU

      private
        eqx : ∀ {Δ} (b : Δ ⇒ P) → xₙ ∘ b ≈ x ∘ ⟨ π₁ ∘ π₁ ∘ b , π₂ ∘ b ⟩
        eqx b = assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ assoc refl))

        eqq : ∀ {Δ} (b : Δ ⇒ P) → ⌜ π₂ ∘ π₁ ⌝F ∘ b ≈ ⌜ π₂ ∘ π₁ ∘ b ⌝F
        eqq b = assoc ○ (refl⟩∘⟨ assoc)

        φL-⇔ : ∀ {Δ} (b : Δ ⇒ P) →
               b ⊩ φL ⇔ ⌜ π₂ ∘ π₁ ∘ b ⌝F F.+ ε (π₂ ∘ b) F.< x ∘ ⟨ π₁ ∘ π₁ ∘ b , π₂ ∘ b ⟩
        φL-⇔ {Δ} b = mk⇔ (λ p → F.<-resp-≈ refl (FH.+-identityʳ Δ _) (⊩-resp-≈ eq (to (⊩-^* _ {F.<ₛ}) p)))
                         (λ p → from (⊩-^* _ {F.<ₛ}) (⊩-resp-≈ (⟺ eq) (F.<-resp-≈ refl (⟺ (FH.+-identityʳ Δ _)) p)))
          where
          eq : ⟨ qₙ , xₙ F.+ F.0# ⟩ ∘ b ≈
               ⟨ ⌜ π₂ ∘ π₁ ∘ b ⌝F F.+ ε (π₂ ∘ b) , x ∘ ⟨ π₁ ∘ π₁ ∘ b , π₂ ∘ b ⟩ F.+ F.0# ⟩
          eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (F.∘-+ _ _ b ○ FH.+-cong Δ (eqq b) assoc)
                              (F.∘-+ _ _ b ○ FH.+-cong Δ (eqx b) (F.∘-0 b))

        φU-⇔ : ∀ {Δ} (b : Δ ⇒ P) →
               b ⊩ φU ⇔ x ∘ ⟨ π₁ ∘ π₁ ∘ b , π₂ ∘ b ⟩ F.+ ε (π₂ ∘ b) F.< ⌜ π₂ ∘ π₁ ∘ b ⌝F
        φU-⇔ {Δ} b = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {F.<ₛ}) p))
                         (λ p → from (⊩-^* _ {F.<ₛ}) (⊩-resp-≈ (⟺ eq) p))
          where
          eq : ⟨ xₙ F.+ ε π₂ , ⌜ π₂ ∘ π₁ ⌝F ⟩ ∘ b ≈
               ⟨ x ∘ ⟨ π₁ ∘ π₁ ∘ b , π₂ ∘ b ⟩ F.+ ε (π₂ ∘ b) , ⌜ π₂ ∘ π₁ ∘ b ⌝F ⟩
          eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (F.∘-+ _ _ b ○ FH.+-cong Δ (eqx b) assoc) (eqq b)

        -- Components of ⟨ ⟨ g , q ⟩ , n ⟩ and of b with π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ h.
        pg : ∀ {Δ D} {g : D ⇒ Γ} {q : D ⇒ Qᶜ} {b : Δ ⇒ P} {h : Δ ⇒ D} →
             π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ h → π₁ ∘ π₁ ∘ b ≈ g ∘ h
        pg eq = (refl⟩∘⟨ (eq ○ ⟨⟩∘)) ○ project₁

        pq : ∀ {Δ D} {g : D ⇒ Γ} {q : D ⇒ Qᶜ} {b : Δ ⇒ P} {h : Δ ⇒ D} →
             π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ h → π₂ ∘ π₁ ∘ b ≈ q ∘ h
        pq eq = (refl⟩∘⟨ (eq ○ ⟨⟩∘)) ○ project₂

        p₁ : ∀ {D} {g : D ⇒ Γ} {q : D ⇒ Qᶜ} {n : D ⇒ N} → π₁ ∘ ⟨ ⟨ g , q ⟩ , n ⟩ ≈ ⟨ g , q ⟩ ∘ id
        p₁ = project₁ ○ ⟺ identityʳ

      L-intro : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) (n : D ⇒ N) →
                ⌜ q ⌝F F.+ ε n F.< x ∘ ⟨ g , n ⟩ → ⟨ g , q ⟩ ⊩ L
      L-intro g q n p = ⊩-resp-≈ project₁ (⊩-∃-intro π₁ {φL} (from (φL-⇔ ⟨ ⟨ g , q ⟩ , n ⟩)
        (F.<-resp-≈ (FH.+-cong _ (refl⟩∘⟨ ⟺ (pq p₁ ○ identityʳ)) (refl⟩∘⟨ ⟺ project₂))
                    (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (pg p₁ ○ identityʳ)) (⟺ project₂)) p)))

      U-intro : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) (n : D ⇒ N) →
                x ∘ ⟨ g , n ⟩ F.+ ε n F.< ⌜ q ⌝F → ⟨ g , q ⟩ ⊩ U
      U-intro g q n p = ⊩-resp-≈ project₁ (⊩-∃-intro π₁ {φU} (from (φU-⇔ ⟨ ⟨ g , q ⟩ , n ⟩)
        (F.<-resp-≈ (FH.+-cong _ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (pg p₁ ○ identityʳ)) (⟺ project₂)) (refl⟩∘⟨ ⟺ project₂))
                    (refl⟩∘⟨ ⟺ (pq p₁ ○ identityʳ)) p)))

      Lw Uw : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → Set _
      Lw {D} g q = Σ[ c ∈ Cover D ] Σ[ n ∈ Γ′ c ⇒ N ]
                     ⌜ q ∘ cover c ⌝F F.+ ε n F.< x ∘ ⟨ g ∘ cover c , n ⟩
      Uw {D} g q = Σ[ c ∈ Cover D ] Σ[ n ∈ Γ′ c ⇒ N ]
                     x ∘ ⟨ g ∘ cover c , n ⟩ F.+ ε n F.< ⌜ q ∘ cover c ⌝F

      L-elim : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L → Lw g q
      L-elim {D} g q p = go (to (⊩-∃ π₁ {φL}) p)
        where
        go : Σ[ c ∈ Cover D ] Σ[ b ∈ Γ′ c ⇒ P ] (π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ cover c × b ⊩ φL) → Lw g q
        go (c , b , eq , bφ) = c , π₂ ∘ b ,
          F.<-resp-≈ (FH.+-cong _ (refl⟩∘⟨ pq eq) refl) (refl⟩∘⟨ ⟨⟩-cong₂ (pg eq) refl) (to (φL-⇔ b) bφ)

      U-elim : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U → Uw g q
      U-elim {D} g q p = go (to (⊩-∃ π₁ {φU}) p)
        where
        go : Σ[ c ∈ Cover D ] Σ[ b ∈ Γ′ c ⇒ P ] (π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ cover c × b ⊩ φU) → Uw g q
        go (c , b , eq , bφ) = c , π₂ ∘ b ,
          F.<-resp-≈ (FH.+-cong _ (refl⟩∘⟨ ⟨⟩-cong₂ (pg eq) refl) refl) (refl⟩∘⟨ pq eq) (to (φU-⇔ b) bφ)

      ⊩-restrict : ∀ {D D′} {φ : Sub (Γ ×ᶜ Qᶜ)} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) (k : D′ ⇒ D) →
                   ⟨ g , q ⟩ ⊩ φ → ⟨ g ∘ k , q ∘ k ⟩ ⊩ φ
      ⊩-restrict {φ = φ} g q k p = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = φ} k p)

      ⊩-glue : ∀ {D} {φ : Sub (Γ ×ᶜ Qᶜ)} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) (c : Cover D) →
               ⟨ g ∘ cover c , q ∘ cover c ⟩ ⊩ φ → ⟨ g , q ⟩ ⊩ φ
      ⊩-glue {φ = φ} g q c p = ⊩-local {φ = φ} c (⊩-resp-≈ (⟺ ⟨⟩∘) p)

    module _ {Γ} (x : Γ ×ᶜ N ⇒ F.Carrier) (reg : IsRegular F x) where
      open Seq x

      private
        modulus = IsRegular.modulus reg

      cut : IsCut isRationals L U
      cut = record
        { inhabitedL = inhL
        ; inhabitedU = inhU
        ; roundedL   = λ g q → mk⇔ (rL→ g q) (rL← g q)
        ; roundedU   = λ g q → mk⇔ (rU→ g q) (rU← g q)
        ; disjoint   = disj
        ; located    = loc
        }
        where
        x₀ : Γ ⇒ F.Carrier
        x₀ = x ∘ ⟨ id , zeroᴺ ⟩

        inhL : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ L
        inhL = go (density isRationals F arch (sub-< F (x₀ F.- ε zeroᴺ) (1/[1+]-pos isRationals F zeroᴺ)))
          where
          go : Dense isRationals F ((x₀ F.- ε zeroᴺ) F.- ε zeroᴺ) (x₀ F.- ε zeroᴺ) →
               Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ L
          go (c , q , _ , u) = c , q , L-intro (cover c) q (zeroᴺ ∘ cover c)
            (shiftL F (F.<-resp-≈ refl (r- x id zeroᴺ (cover c) ○ FH.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl)) u))

        inhU : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ U
        inhU = go (density isRationals F arch (<-add F (x₀ F.+ ε zeroᴺ) (1/[1+]-pos isRationals F zeroᴺ)))
          where
          go : Dense isRationals F (x₀ F.+ ε zeroᴺ) ((x₀ F.+ ε zeroᴺ) F.+ ε zeroᴺ) →
               Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ U
          go (c , q , l , _) = c , q , U-intro (cover c) q (zeroᴺ ∘ cover c)
            (F.<-resp-≈ (r+ x id zeroᴺ (cover c) ○ FH.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ identityˡ refl)) refl l)

        rL→ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L →
              Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ L)
        rL→ {Δ} g q p = go (L-elim g q p)
          where
          go : Lw g q → Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ L)
          go (c , n , w) = go₂ (density isRationals F arch (shiftR F w))
            where
            C = cover c
            go₂ : Dense isRationals F ⌜ q ∘ C ⌝F (x ∘ ⟨ g ∘ C , n ⟩ F.- ε n) →
                  Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ L)
            go₂ (d , r , l , u) = c ⊙ d , r
              , Ordered.hom-reflect isRationals F E (F.<-resp-≈ (assoc ○ (refl⟩∘⟨ assoc)) refl l)
              , L-intro (g ∘ C ∘ cover d) r (n ∘ cover d)
                  (shiftL F (F.<-resp-≈ refl (r- x (g ∘ C) n (cover d) ○ FH.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)) u))

        rL← : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
              (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ L)) →
              ⟨ g , q ⟩ ⊩ L
        rL← {Δ} g q (c , r , q<r , pr) = go (L-elim (g ∘ cover c) r pr)
          where
          C = cover c
          go : Lw (g ∘ C) r → ⟨ g , q ⟩ ⊩ L
          go (d , n , w) = ⊩-glue g q c (⊩-glue (g ∘ C) (q ∘ C) d (L-intro ((g ∘ C) ∘ cover d) ((q ∘ C) ∘ cover d) n
            (F.<-trans (F.+-mono-< (ε n) (Ordered.hom-< isRationals F E (Qo.<-stable (cover d) q<r))) w)))

        rU→ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U →
              Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U)
        rU→ {Δ} g q p = go (U-elim g q p)
          where
          go : Uw g q → Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U)
          go (c , n , w) = go₂ (density isRationals F arch w)
            where
            C = cover c
            go₂ : Dense isRationals F (x ∘ ⟨ g ∘ C , n ⟩ F.+ ε n) ⌜ q ∘ C ⌝F →
                  Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U)
            go₂ (d , r , l , u) = c ⊙ d , r
              , Ordered.hom-reflect isRationals F E (F.<-resp-≈ refl (assoc ○ (refl⟩∘⟨ assoc)) u)
              , U-intro (g ∘ C ∘ cover d) r (n ∘ cover d)
                  (F.<-resp-≈ (r+ x (g ∘ C) n (cover d) ○ FH.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)) refl l)

        rU← : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
              (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ U)) →
              ⟨ g , q ⟩ ⊩ U
        rU← {Δ} g q (c , r , r<q , pr) = go (U-elim (g ∘ cover c) r pr)
          where
          C = cover c
          go : Uw (g ∘ C) r → ⟨ g , q ⟩ ⊩ U
          go (d , n , w) = ⊩-glue g q c (⊩-glue (g ∘ C) (q ∘ C) d (U-intro ((g ∘ C) ∘ cover d) ((q ∘ C) ∘ cover d) n
            (F.<-trans w (Ordered.hom-< isRationals F E (Qo.<-stable (cover d) r<q)))))

        disj : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L → ⟨ g , q ⟩ ⊩ U → IsInitial Δ
        disj {Δ} g q pl pu = go (L-elim g q pl)
          where
          go : Lw g q → IsInitial Δ
          go (c , n , wl) = initial-local c (go₂ (U-elim (g ∘ C) (q ∘ C) (⊩-restrict g q C pu)))
            where
            C = cover c
            go₂ : Uw (g ∘ C) (q ∘ C) → IsInitial (Γ′ c)
            go₂ (d , m , wu) = initial-local d (clash F
              (F.<-resp-≈ (rq+ (q ∘ C) n D) (rx x (g ∘ C) n D) (F.<-stable D wl))
              wu
              (Within.upper (modulus ((g ∘ C) ∘ D) (n ∘ D) m)))
              where
              D = cover d

        loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q Qo.< r →
              Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ L × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ U)
        loc {Δ} g {q} {r} q<r = out (to (⊩-∨ {a = id} {φ₁} {φ₂}) (go (density⁺⁺ isRationals F arch (Ordered.hom-< isRationals F E q<r))))
          where
          φ₁ φ₂ φ : Sub Δ
          φ₁ = ⟨ g , q ⟩ ^* L
          φ₂ = ⟨ g , r ⟩ ^* U
          φ = φ₁ ∨ₛ φ₂

          into : ∀ {D} {ψ} (t : Δ ⇒ Qᶜ) (h : D ⇒ Δ) → ⟨ g ∘ h , t ∘ h ⟩ ⊩ ψ → h ⊩ ⟨ g , t ⟩ ^* ψ
          into {ψ = ψ} t h p = from (⊩-^* {a = h} ⟨ g , t ⟩ {ψ}) (⊩-resp-≈ {φ = ψ} (⟺ ⟨⟩∘) p)

          outof : ∀ {D} {ψ} (t : Δ ⇒ Qᶜ) (h : D ⇒ Δ) → id ∘ h ⊩ ⟨ g , t ⟩ ^* ψ → ⟨ g ∘ h , t ∘ h ⟩ ⊩ ψ
          outof {ψ = ψ} t h p =
            ⊩-resp-≈ {φ = ψ} ⟨⟩∘ (to (⊩-^* {a = h} ⟨ g , t ⟩ {ψ}) (⊩-resp-≈ {φ = ⟨ g , t ⟩ ^* ψ} identityˡ p))

          out : Σ[ c ∈ BinaryCover Δ ] (id ∘ e₁ c ⊩ φ₁ × id ∘ e₂ c ⊩ φ₂) →
                Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ L × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ U)
          out (c , l , u) = c , outof {ψ = L} q (e₁ c) l , outof {ψ = U} r (e₂ c) u

          go : Dense⁺⁺ isRationals F ⌜ q ⌝F ⌜ r ⌝F → id ⊩ φ
          go (c , s , m , l , u) =
            ⊩-local {a = id} {φ = φ} c (⊩-resp-≈ {φ = φ} (⟺ identityˡ) (go₂ (F.<-cotrans {x = a} {y = b} a<b z)))
            where
            C = cover c
            i = invℚ isRationals F m
            a b z : Γ′ c ⇒ F.Carrier
            a = ⌜ q ∘ C ⌝F F.+ ε m
            b = ⌜ s ⌝F F.+ ε m
            z = x ∘ ⟨ g ∘ C , m ⟩
            a<b : a F.< b
            a<b = F.+-mono-< (ε m) (F.<-resp-≈ assoc refl l)
            go₂ : Σ[ bc ∈ BinaryCover (Γ′ c) ] (a ∘ e₁ bc F.< z ∘ e₁ bc × z ∘ e₂ bc F.< b ∘ e₂ bc) → C ⊩ φ
            go₂ (bc , l₁ , r₁) = ⊩-local′ {a = C} {φ = φ} (BinaryCover.covers bc)
                                   (⊩-[] {a = C} {e₁ = E₁} {e₂ = E₂} {φ = φ} left right)
              where
              E₁ : BinaryCover.Γ₁ bc ⇒ Γ′ c
              E₁ = e₁ bc
              E₂ : BinaryCover.Γ₂ bc ⇒ Γ′ c
              E₂ = e₂ bc

              lw : ⌜ (q ∘ C) ∘ E₁ ⌝F F.+ ε (m ∘ E₁) F.< x ∘ ⟨ (g ∘ C) ∘ E₁ , m ∘ E₁ ⟩
              lw = F.<-resp-≈ (rq+ (q ∘ C) m E₁) (rx x (g ∘ C) m E₁) l₁

              left : C ∘ E₁ ⊩ φ
              left = ⊩-∨₁ {a = C ∘ E₁} {φ₁} {φ₂} (into {ψ = L} q (C ∘ E₁)
                       (⊩-resp-≈ {φ = L} (⟨⟩-cong₂ assoc assoc) (L-intro ((g ∘ C) ∘ E₁) ((q ∘ C) ∘ E₁) (m ∘ E₁) lw)))

              s′ : BinaryCover.Γ₂ bc ⇒ F.Carrier
              s′ = ⌜ s ∘ E₂ ⌝F F.+ ε (m ∘ E₂)
              step₁ : x ∘ ⟨ (g ∘ C) ∘ E₂ , m ∘ E₂ ⟩ F.+ ε (m ∘ E₂) F.< s′ F.+ ε (m ∘ E₂)
              step₁ = F.+-mono-< (ε (m ∘ E₂)) (F.<-resp-≈ (rx x (g ∘ C) m E₂) (rq+ s m E₂) r₁)
              sii : ⌜ s ℚ.+ i ℚ.+ i ⌝F ≈ ⌜ s ⌝F F.+ ε m F.+ ε m
              sii = arr-+ E (s ℚ.+ i) i
                  ○ FH.+-cong (Γ′ c) (arr-+ E s i ○ FH.+-congˡ (Γ′ c) (⌜invℚ⌝ isRationals F m)) (⌜invℚ⌝ isRationals F m)
              eqL : ⌜ s ℚ.+ i ℚ.+ i ⌝F ∘ E₂ ≈ s′ F.+ ε (m ∘ E₂)
              eqL = (sii ⟩∘⟨refl) ○ F.∘-+ (⌜ s ⌝F F.+ ε m) (ε m) E₂ ○ FH.+-cong _ (rq+ s m E₂) assoc
              eqR : (⌜ r ⌝F ∘ C) ∘ E₂ ≈ ⌜ (r ∘ C) ∘ E₂ ⌝F
              eqR = assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)
              step₂ : s′ F.+ ε (m ∘ E₂) F.< ⌜ (r ∘ C) ∘ E₂ ⌝F
              step₂ = F.<-resp-≈ eqL eqR (F.<-stable E₂ u)
              uw : x ∘ ⟨ (g ∘ C) ∘ E₂ , m ∘ E₂ ⟩ F.+ ε (m ∘ E₂) F.< ⌜ (r ∘ C) ∘ E₂ ⌝F
              uw = F.<-trans step₁ step₂

              right : C ∘ E₂ ⊩ φ
              right = ⊩-∨₂ {a = C ∘ E₂} {φ₁} {φ₂} (into {ψ = U} r (C ∘ E₂)
                        (⊩-resp-≈ {φ = U} (⟨⟩-cong₂ assoc assoc) (U-intro ((g ∘ C) ∘ E₂) ((r ∘ C) ∘ E₂) (m ∘ E₂) uw)))

      -- The value of the cut is the limit.
      limit-of-value : ∀ (c : Cover Γ) (v : Γ′ c ⇒ F.Carrier) →
                       IsCutValue isRationals F ((cover c ⁂ id) ^* L) ((cover c ⁂ id) ^* U) v →
                       IsLimit F (x ∘ (cover c ⁂ id)) v
      limit-of-value c v val = record { converges = λ g n → mkWithin (upper g n) (lower g n) }
        where
        C = cover c
        x̃ = x ∘ (C ⁂ id)

        xt : ∀ {D} (g : D ⇒ Γ′ c) (n : D ⇒ N) → x̃ ∘ ⟨ g , n ⟩ ≈ x ∘ ⟨ C ∘ g , n ⟩
        xt g n = assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))

        pb : ∀ {D} (g : D ⇒ Γ′ c) (p : D ⇒ Qᶜ) → (C ⁂ id) ∘ ⟨ g , p ⟩ ≈ ⟨ C ∘ g , p ⟩
        pb g p = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

        I : ∀ {D} (g : D ⇒ Γ′ c) (p : D ⇒ Qᶜ) (n : D ⇒ N) →
            ⌜ p ⌝F F.+ ε n F.< x ∘ ⟨ C ∘ g , n ⟩ → ⌜ p ⌝F F.< v ∘ g
        I g p n w = to (IsCutValue.lower val g p)
          (from (⊩-^* (C ⁂ id) {L}) (⊩-resp-≈ (⟺ (pb g p)) (L-intro (C ∘ g) p n w)))

        Ew : ∀ {D} (g : D ⇒ Γ′ c) (p : D ⇒ Qᶜ) → ⌜ p ⌝F F.< v ∘ g → Lw (C ∘ g) p
        Ew g p w = L-elim (C ∘ g) p
          (⊩-resp-≈ (pb g p) (to (⊩-^* (C ⁂ id) {L}) (from (IsCutValue.lower val g p) w)))

        -- v + 1/(n+1) < xₙ fails.
        up : ∀ {D} (g : D ⇒ Γ′ c) (n : D ⇒ N) → v ∘ g F.+ ε n F.< x ∘ ⟨ C ∘ g , n ⟩ → IsInitial D
        up g n w = go (density isRationals F arch (shiftR F w))
          where
          go : Dense isRationals F (v ∘ g) (x ∘ ⟨ C ∘ g , n ⟩ F.- ε n) → _
          go (d , p , l , u) = initial-local d (F.<-asym (F.<-resp-≈ assoc refl l)
            (I (g ∘ cover d) p (n ∘ cover d)
              (shiftL F (F.<-resp-≈ refl (r- x (C ∘ g) n (cover d) ○ FH.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)) u))))

        -- xₙ + 1/(n+1) < v fails.
        down : ∀ {D} (g : D ⇒ Γ′ c) (n : D ⇒ N) → x ∘ ⟨ C ∘ g , n ⟩ F.+ ε n F.< v ∘ g → IsInitial D
        down {D} g n w = go (density isRationals F arch w)
          where
          go : Dense isRationals F (x ∘ ⟨ C ∘ g , n ⟩ F.+ ε n) (v ∘ g) → IsInitial D
          go (d , p , l , u) = initial-local d (go₂ (Ew (g ∘ cover d) p (F.<-resp-≈ refl assoc u)))
            where
            G = C ∘ (g ∘ cover d)
            l′ : x ∘ ⟨ G , n ∘ cover d ⟩ F.+ ε (n ∘ cover d) F.< ⌜ p ⌝F
            l′ = F.<-resp-≈ (r+ x (C ∘ g) n (cover d) ○ FH.+-congʳ _ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)) refl l
            go₂ : Lw G p → IsInitial (Γ′ d)
            go₂ (e , m , we) = initial-local e (clash F we
              (F.<-resp-≈ (r+ x G (n ∘ cover d) (cover e)) assoc (F.<-stable (cover e) l′))
              (Within.upper (modulus (G ∘ cover e) m ((n ∘ cover d) ∘ cover e))))

        upper : ∀ {D} (g : D ⇒ Γ′ c) (n : D ⇒ N) → x̃ ∘ ⟨ g , n ⟩ F.- v ∘ g F.≤ ε n
        upper g n = ≤-resp-≈ F (FH.+-congʳ _ (⟺ (xt g n))) refl (≤-intro F λ h w →
          up (g ∘ h) (n ∘ h) (F.<-resp-≈ (FH.+-cong _ assoc assoc)
                                         (rx x (C ∘ g) n h ○ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)) w))

        lower : ∀ {D} (g : D ⇒ Γ′ c) (n : D ⇒ N) → v ∘ g F.- x̃ ∘ ⟨ g , n ⟩ F.≤ ε n
        lower g n = ≤-resp-≈ F (FH.+-congˡ _ (FH.-‿cong _ (⟺ (xt g n)))) refl (≤-intro F λ h w →
          down (g ∘ h) (n ∘ h) (F.<-resp-≈ (FH.+-cong _ (rx x (C ∘ g) n h ○ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)) assoc)
                                           assoc w))

    dedekind⇒cauchy : IsDedekindComplete isRationals F → IsCauchyComplete F
    dedekind⇒cauchy ded = record { limit = lim }
      where
      lim : ∀ {Γ} (x : Γ ×ᶜ N ⇒ F.Carrier) → IsRegular F x →
            Σ[ c ∈ Cover Γ ] Σ[ l ∈ Γ′ c ⇒ F.Carrier ] IsLimit F (x ∘ (cover c ⁂ id)) l
      lim x reg = go (IsDedekindComplete.value ded (Seq.L x) (Seq.U x) (cut x reg))
        where
        go : Σ[ c ∈ Cover _ ] Σ[ v ∈ Γ′ c ⇒ F.Carrier ]
               IsCutValue isRationals F ((cover c ⁂ id) ^* Seq.L x) ((cover c ⁂ id) ^* Seq.U x) v →
             Σ[ c ∈ Cover _ ] Σ[ l ∈ Γ′ c ⇒ F.Carrier ] IsLimit F (x ∘ (cover c ⁂ id)) l
        go (c , v , val) = c , v , limit-of-value x reg c v val
