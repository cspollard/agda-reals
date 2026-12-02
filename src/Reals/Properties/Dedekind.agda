{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Dedekind reals are terminal among Archimedean ordered fields
-- (Johnstone, Elephant D4.7; Troelstra–van Dalen 5.5).
--
-- For an Archimedean F and Dedekind reals R, x : Γ ⇒ F has an image
-- v : Γ ⇒ R: the same rationals lie below (and above) x and v. The
-- cut of x has a value locally; values are unique (density in R), so
-- the value descends along the cover. Images respect +, ·, and <.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.Dedekind
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Algebra.Properties.Ring as RingProperties
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N) renaming (suc to sucᴺ)
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver
open import Categories.Object.NumberObjects cartesian pnno
open import Reals.Specification regular extensive pnno
open import Reals.Properties.Density regular extensive pnno
  using (Dense; density; Dense⁺; density⁺; up; invℚ; add-sub)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂; _⁂_; ⁂∘⟨⟩; η) renaming (_×_ to _×ᶜ_)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)
open Cover using (Γ′; cover)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open Terminal (Cartesian.terminal cartesian) using (!; !-unique₂)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)
open CommutativeRing⇒ using (arr)

------------------------------------------------------------------------
-- Order facts in any ordered field

module _ (G : OrderedField) where
  private
    module G = OrderedField G

  -- < can be checked on a cover.
  <-local : ∀ {Δ} {a b : Δ ⇒ G.Carrier} (d : Cover Δ) → a ∘ cover d G.< b ∘ cover d → a G.< b
  <-local d p = ⊩-local {φ = G.<ₛ} d (⊩-resp-≈ (⟺ ⟨⟩∘) p)

private
  -- A commuting square transports composites.
  square : ∀ {A B C D Z} {g : A ⇒ B} {d : C ⇒ A} {c : D ⇒ B} {k : C ⇒ D} →
           g ∘ d ≈ c ∘ k → (y : B ⇒ Z) → (y ∘ g) ∘ d ≈ (y ∘ c) ∘ k
  square eq y = assoc ○ (refl⟩∘⟨ eq) ○ sym-assoc

------------------------------------------------------------------------
-- Splitting a sum across a rational

module Sum {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where
  private
    module ℚ = CommutativeRing ℚ
    Qᶜ = ℚ.Carrier

  module Alg (H : OrderedField) where
    private
      module H = OrderedField H
      module HH (Δ : Obj) = CommutativeRingᴬ (H.homRing Δ)

    emb : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ H.Carrier
    emb q = arr (embed isRationals H) ∘ q

    e-sub : ∀ {Δ} (q r : Δ ⇒ Qᶜ) → emb (q ℚ.- r) ≈ emb q H.- emb r
    e-sub {Δ} q r = arr-+ (embed isRationals H) _ _ ○ HH.+-congˡ Δ (arr-neg (embed isRationals H) r)

    E1 : ∀ {Δ} (a b r : Δ ⇒ H.Carrier) → (a H.- b) H.+ (b H.- r) ≈ a H.- r
    E1 {Δ} a b r = +-assoc a (H.- b) (b H.- r)
                 ○ +-congˡ (⟺ (+-assoc (H.- b) b (H.- r)) ○ +-congʳ (-‿inverseˡ b) ○ +-identityˡ (H.- r))
      where open HH Δ

    E2 : ∀ {Δ} (b r : Δ ⇒ H.Carrier) → r H.+ (b H.- r) ≈ b
    E2 {Δ} b r = +-congˡ (+-comm b (H.- r)) ○ ⟺ (+-assoc r (H.- r) b) ○ +-congʳ (-‿inverseʳ r) ○ +-identityˡ b
      where open HH Δ

    ∘-sub : ∀ {Δ Δ′} (a b : Δ ⇒ H.Carrier) (g : Δ′ ⇒ Δ) → (a H.- b) ∘ g ≈ a ∘ g H.- b ∘ g
    ∘-sub {Δ′ = Δ′} a b g = H.∘-+ a (H.- b) g ○ HH.+-congˡ Δ′ (H.∘-- b g)

    +-mono-<ˡ : ∀ {Δ} (z : Δ ⇒ H.Carrier) {x y} → x H.< y → z H.+ x H.< z H.+ y
    +-mono-<ˡ {Δ} z p = H.<-resp-≈ (HH.+-comm Δ _ z) (HH.+-comm Δ _ z) (H.+-mono-< z p)

  open Alg

  module _ (H : OrderedField) where
    private
      module H = OrderedField H
      module HH (Δ : Obj) = CommutativeRingᴬ (H.homRing Δ)

    join-below : ∀ {Δ} (q r : Δ ⇒ Qᶜ) {X Y : Δ ⇒ H.Carrier} →
                 emb H r H.< X → emb H (q ℚ.- r) H.< Y → emb H q H.< X H.+ Y
    join-below q r {X} p₁ p₂ =
      H.<-trans (H.<-resp-≈ (HH.+-cong _ refl (e-sub H q r) ○ E2 H _ _) refl (H.+-mono-< (emb H (q ℚ.- r)) p₁))
                (+-mono-<ˡ H X p₂)

    join-above : ∀ {Δ} (q r : Δ ⇒ Qᶜ) {X Y : Δ ⇒ H.Carrier} →
                 X H.< emb H r → Y H.< emb H (q ℚ.- r) → X H.+ Y H.< emb H q
    join-above q r {X} p₁ p₂ =
      H.<-trans (+-mono-<ˡ H X p₂)
                (H.<-resp-≈ refl (HH.+-cong _ refl (e-sub H q r) ○ E2 H _ _) (H.+-mono-< (emb H (q ℚ.- r)) p₁))

  module _ (H : OrderedField) (archH : IsArchimedean H) where
    private
      module H = OrderedField H
      module HH (Δ : Obj) = CommutativeRingᴬ (H.homRing Δ)

    split-below : ∀ {Δ} (q : Δ ⇒ Qᶜ) {X Y : Δ ⇒ H.Carrier} → emb H q H.< X H.+ Y →
                  Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
                    (emb H r H.< X ∘ cover c × emb H (q ∘ cover c ℚ.- r) H.< Y ∘ cover c)
    split-below {Δ} q {X} {Y} p =
      go (density isRationals H archH {x = emb H q H.- Y} {y = X}
            (H.<-resp-≈ refl (add-sub H X Y) (H.+-mono-< (H.- Y) p)))
      where
      go : Dense isRationals H (emb H q H.- Y) X →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             (emb H r H.< X ∘ cover c × emb H (q ∘ cover c ℚ.- r) H.< Y ∘ cover c)
      go (c , r , l , m) = c , r , m ,
        H.<-resp-≈ (E1 H _ _ _ ○ ⟺ (e-sub H (q ∘ cover c) r)) (E2 H _ _)
          (H.+-mono-< (Y ∘ cover c H.- emb H r)
            (H.<-resp-≈ (∘-sub H (emb H q) Y (cover c) ○ HH.+-cong _ assoc refl) refl l))

    split-above : ∀ {Δ} (q : Δ ⇒ Qᶜ) {X Y : Δ ⇒ H.Carrier} → X H.+ Y H.< emb H q →
                  Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
                    (X ∘ cover c H.< emb H r × Y ∘ cover c H.< emb H (q ∘ cover c ℚ.- r))
    split-above {Δ} q {X} {Y} p =
      go (density isRationals H archH {x = X} {y = emb H q H.- Y}
            (H.<-resp-≈ (add-sub H X Y) refl (H.+-mono-< (H.- Y) p)))
      where
      go : Dense isRationals H X (emb H q H.- Y) →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             (X ∘ cover c H.< emb H r × Y ∘ cover c H.< emb H (q ∘ cover c ℚ.- r))
      go (c , r , l , m) = c , r , l ,
        H.<-resp-≈ (E2 H _ _) (E1 H _ _ _ ○ ⟺ (e-sub H (q ∘ cover c) r))
          (H.+-mono-< (Y ∘ cover c H.- emb H r)
            (H.<-resp-≈ refl (∘-sub H (emb H q) Y (cover c) ○ HH.+-cong _ assoc refl) m))

  -- Sums of images: rationals below (above) a sum transfer along maps
  -- that transfer them below (above) each summand.
  module _ (H : OrderedField) (archH : IsArchimedean H) (K : OrderedField) where
    private
      module H = OrderedField H
      module K = OrderedField K

    sum-below : ∀ {Γ} {x y : Γ ⇒ H.Carrier} {v w : Γ ⇒ K.Carrier} →
                (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → emb H q H.< x ∘ g → emb K q K.< v ∘ g) →
                (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → emb H q H.< y ∘ g → emb K q K.< w ∘ g) →
                ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → emb H q H.< (x H.+ y) ∘ g → emb K q K.< (v K.+ w) ∘ g
    sum-below {Γ} {x} {y} {v} {w} ti tj {Δ} g q p =
      go (split-below H archH q {X = x ∘ g} {Y = y ∘ g} (H.<-resp-≈ refl (H.∘-+ x y g) p))
      where
      go : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             (emb H r H.< (x ∘ g) ∘ cover c × emb H (q ∘ cover c ℚ.- r) H.< (y ∘ g) ∘ cover c) →
           emb K q K.< (v K.+ w) ∘ g
      go (c , r , l , m) = <-local K c (K.<-resp-≈ sym-assoc (⟺ (K.∘-+ v w (g ∘ cover c)) ○ sym-assoc)
        (join-below K (q ∘ cover c) r (ti (g ∘ cover c) r (H.<-resp-≈ refl assoc l))
                                      (tj (g ∘ cover c) _ (H.<-resp-≈ refl assoc m))))

    sum-above : ∀ {Γ} {x y : Γ ⇒ H.Carrier} {v w : Γ ⇒ K.Carrier} →
                (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → x ∘ g H.< emb H q → v ∘ g K.< emb K q) →
                (∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → y ∘ g H.< emb H q → w ∘ g K.< emb K q) →
                ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → (x H.+ y) ∘ g H.< emb H q → (v K.+ w) ∘ g K.< emb K q
    sum-above {Γ} {x} {y} {v} {w} ti tj {Δ} g q p =
      go (split-above H archH q {X = x ∘ g} {Y = y ∘ g} (H.<-resp-≈ (H.∘-+ x y g) refl p))
      where
      go : Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
             ((x ∘ g) ∘ cover c H.< emb H r × (y ∘ g) ∘ cover c H.< emb H (q ∘ cover c ℚ.- r)) →
           (v K.+ w) ∘ g K.< emb K q
      go (c , r , l , m) = <-local K c (K.<-resp-≈ (⟺ (K.∘-+ v w (g ∘ cover c)) ○ sym-assoc) sym-assoc
        (join-above K (q ∘ cover c) r (ti (g ∘ cover c) r (H.<-resp-≈ assoc refl l))
                                      (tj (g ∘ cover c) _ (H.<-resp-≈ assoc refl m))))

  -- The embeddings of ℚ into two ordered fields agree on the order.
  transferQ : ∀ (G H : OrderedField) {Δ} {q r : Δ ⇒ Qᶜ} →
              OrderedField._<_ G (emb G q) (emb G r) → OrderedField._<_ H (emb H q) (emb H r)
  transferQ G H p = Ordered.hom-< isRationals H (embed isRationals H)
                      (Ordered.hom-reflect isRationals G (embed isRationals G) p)

  pos-transfer : ∀ (G H : OrderedField) {Δ} {r : Δ ⇒ Qᶜ} →
                 OrderedField._<_ G (OrderedField.0# G) (emb G r) →
                 OrderedField._<_ H (OrderedField.0# H) (emb H r)
  pos-transfer G H p = OrderedField.<-resp-≈ H (arr-0# (embed isRationals H)) refl
    (transferQ G H (OrderedField.<-resp-≈ G (⟺ (arr-0# (embed isRationals G))) refl p))

  module _ (G : OrderedField) where
    private
      module G = OrderedField G
      module GH (Δ : Obj) = CommutativeRingᴬ (G.homRing Δ)

    -- < can be checked on the two parts of a binary cover.
    <-glue : ∀ {Δ} {a b : Δ ⇒ G.Carrier} (c : BinaryCover Δ) →
             a ∘ e₁ c G.< b ∘ e₁ c → a ∘ e₂ c G.< b ∘ e₂ c → a G.< b
    <-glue c p q = ⊩-local′ {φ = G.<ₛ} (BinaryCover.covers c)
      (⊩-[] {φ = G.<ₛ} (⊩-resp-≈ (⟺ ⟨⟩∘) p) (⊩-resp-≈ (⟺ ⟨⟩∘) q))

    mul-mono : ∀ {Δ} {a b c d : Δ ⇒ G.Carrier} →
               G.0# G.< a → a G.< b → G.0# G.< c → c G.< d → a G.· c G.< b G.· d
    mul-mono {Δ} 0<a a<b 0<c c<d = G.<-trans (OFP.·-monoʳ-< G 0<c a<b)
      (G.<-resp-≈ (GH.*-comm Δ _ _) (GH.*-comm Δ _ _) (OFP.·-monoʳ-< G (G.<-trans 0<a a<b) c<d))

    pos-∘ : ∀ {Δ Δ′} {a : Δ ⇒ G.Carrier} (h : Δ′ ⇒ Δ) → G.0# G.< a → G.0# G.< a ∘ h
    pos-∘ h p = G.<-resp-≈ (G.∘-0 h) refl (G.<-stable h p)

  -- Products of positives: rationals below (above) x · y factor through
  -- rationals below (above) x and y.
  module _ (H : OrderedField) (archH : IsArchimedean H) (K : OrderedField) where
    private
      module H = OrderedField H
      module K = OrderedField K
      module HH (Δ : Obj) = CommutativeRingᴬ (H.homRing Δ)
      module KH (Δ : Obj) = CommutativeRingᴬ (K.homRing Δ)

    stepB : ∀ {Γ} {x y : Γ ⇒ H.Carrier} (q : Γ ⇒ Qᶜ) {a b : Γ ⇒ K.Carrier} →
            H.0# H.< x → H.0# H.< y → emb H q H.< x H.· y →
            (∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → H.0# H.< emb H r → emb H r H.< x ∘ h →
               emb H (q ∘ h) H.< emb H r H.· (y ∘ h) → a ∘ h K.< b ∘ h) →
            a K.< b
    stepB {Γ} {x} {y} q {a} {b} 0<x 0<y p k = go₁ (H.inverse (H.#-inr 0<y))
      where
      go₁ : Σ[ y′ ∈ Γ ⇒ H.Carrier ] y H.· y′ ≈ H.1# → a K.< b
      go₁ (y′ , yy′) = go₂ (density isRationals H archH {x = H.0#} {y = x} 0<x)
        where
        t : Γ ⇒ H.Carrier
        t = emb H q H.· y′
        t<x : t H.< x
        t<x = H.<-resp-≈ refl (HH.*-assoc Γ x y y′ ○ HH.*-congˡ Γ yy′ ○ HH.*-identityʳ Γ x)
                (OFP.·-monoʳ-< H (OFP.inv-pos H 0<y yy′) p)
        ty : t H.· y ≈ emb H q
        ty = HH.*-assoc Γ _ y′ y ○ HH.*-congˡ Γ (HH.*-comm Γ y′ y ○ yy′) ○ HH.*-identityʳ Γ _

        fin : ∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → H.0# H.< emb H r → t ∘ h H.< emb H r →
              emb H r H.< x ∘ h → a ∘ h K.< b ∘ h
        fin h r 0<r t<r r<x = k h r 0<r r<x
          (H.<-resp-≈ (⟺ (H.∘-· t y h) ○ (ty ⟩∘⟨refl) ○ assoc) refl
            (OFP.·-monoʳ-< H (pos-∘ H h 0<y) t<r))

        go₂ : Dense isRationals H H.0# x → a K.< b
        go₂ (c₁ , r₂ , l₂ , m₂) =
          <-local K c₁ (go₃ (H.<-cotrans {x = H.0# ∘ cover c₁} {y = emb H r₂} l₂ (t ∘ cover c₁)))
          where
          C = cover c₁
          go₃ : Σ[ bc ∈ BinaryCover (Γ′ c₁) ]
                  ((H.0# ∘ C) ∘ e₁ bc H.< (t ∘ C) ∘ e₁ bc × (t ∘ C) ∘ e₂ bc H.< emb H r₂ ∘ e₂ bc) →
                a ∘ C K.< b ∘ C
          go₃ (bc , l , u) = <-glue K bc (K.<-resp-≈ sym-assoc sym-assoc part₁)
                                         (K.<-resp-≈ sym-assoc sym-assoc part₂)
            where
            zero-∘ : ∀ {D} (g : D ⇒ Γ′ c₁) → (H.0# ∘ C) ∘ g ≈ H.0#
            zero-∘ g = (H.∘-0 C ⟩∘⟨refl) ○ H.∘-0 g

            part₂ : a ∘ (C ∘ e₂ bc) K.< b ∘ (C ∘ e₂ bc)
            part₂ = fin (C ∘ e₂ bc) (r₂ ∘ e₂ bc)
              (H.<-resp-≈ (zero-∘ (e₂ bc)) assoc (H.<-stable (e₂ bc) l₂))
              (H.<-resp-≈ assoc assoc u)
              (H.<-resp-≈ assoc assoc (H.<-stable (e₂ bc) m₂))

            0<t₁ : H.0# H.< t ∘ (C ∘ e₁ bc)
            0<t₁ = H.<-resp-≈ (zero-∘ (e₁ bc)) assoc l

            go₄ : Dense isRationals H (t ∘ (C ∘ e₁ bc)) (x ∘ (C ∘ e₁ bc)) → a ∘ (C ∘ e₁ bc) K.< b ∘ (C ∘ e₁ bc)
            go₄ (c₃ , r , l′ , m′) = <-local K c₃ (K.<-resp-≈ sym-assoc sym-assoc
              (fin ((C ∘ e₁ bc) ∘ cover c₃) r
                (H.<-trans (H.<-resp-≈ (H.∘-0 _) refl (H.<-stable (cover c₃) 0<t₁)) l′)
                (H.<-resp-≈ assoc refl l′) (H.<-resp-≈ refl assoc m′)))

            part₁ : a ∘ (C ∘ e₁ bc) K.< b ∘ (C ∘ e₁ bc)
            part₁ = go₄ (density isRationals H archH {x = t ∘ (C ∘ e₁ bc)} {y = x ∘ (C ∘ e₁ bc)}
                           (H.<-stable (C ∘ e₁ bc) t<x))

    stepB′ : ∀ {Γ} {x y : Γ ⇒ H.Carrier} (q : Γ ⇒ Qᶜ) {a b : Γ ⇒ K.Carrier} →
             H.0# H.< y → x H.· y H.< emb H q →
             (∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → x ∘ h H.< emb H r →
                emb H r H.· (y ∘ h) H.< emb H (q ∘ h) → a ∘ h K.< b ∘ h) →
             a K.< b
    stepB′ {Γ} {x} {y} q {a} {b} 0<y p k = go₁ (H.inverse (H.#-inr 0<y))
      where
      go₁ : Σ[ y′ ∈ Γ ⇒ H.Carrier ] y H.· y′ ≈ H.1# → a K.< b
      go₁ (y′ , yy′) = go₂ (density isRationals H archH {x = x} {y = t} x<t)
        where
        t : Γ ⇒ H.Carrier
        t = emb H q H.· y′
        x<t : x H.< t
        x<t = H.<-resp-≈ (HH.*-assoc Γ x y y′ ○ HH.*-congˡ Γ yy′ ○ HH.*-identityʳ Γ x) refl
                (OFP.·-monoʳ-< H (OFP.inv-pos H 0<y yy′) p)
        ty : t H.· y ≈ emb H q
        ty = HH.*-assoc Γ _ y′ y ○ HH.*-congˡ Γ (HH.*-comm Γ y′ y ○ yy′) ○ HH.*-identityʳ Γ _

        go₂ : Dense isRationals H x t → a K.< b
        go₂ (c , r , l , m) = <-local K c (k (cover c) r l
          (H.<-resp-≈ refl (⟺ (H.∘-· t y (cover c)) ○ (ty ⟩∘⟨refl) ○ assoc)
            (OFP.·-monoʳ-< H (pos-∘ H (cover c) 0<y) m)))

    Below Above : ∀ {Γ} → Γ ⇒ H.Carrier → Γ ⇒ K.Carrier → Set (o ⊔ ℓ ⊔ e)
    Below {Γ} x v = ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → emb H q H.< x ∘ g → emb K q K.< v ∘ g
    Above {Γ} x v = ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → x ∘ g H.< emb H q → v ∘ g K.< emb K q

    below-∘ : ∀ {Γ Δ} {x : Γ ⇒ H.Carrier} {v} (g : Δ ⇒ Γ) → Below x v → Below (x ∘ g) (v ∘ g)
    below-∘ g b g′ q p = K.<-resp-≈ refl sym-assoc (b (g ∘ g′) q (H.<-resp-≈ refl assoc p))

    above-∘ : ∀ {Γ Δ} {x : Γ ⇒ H.Carrier} {v} (g : Δ ⇒ Γ) → Above x v → Above (x ∘ g) (v ∘ g)
    above-∘ g b g′ q p = K.<-resp-≈ sym-assoc refl (b (g ∘ g′) q (H.<-resp-≈ assoc refl p))

    pos-below : ∀ {Γ} {x : Γ ⇒ H.Carrier} {v} → Below x v → H.0# H.< x → K.0# K.< v
    pos-below b p = K.<-resp-≈ (arr-0# (embed isRationals K)) identityʳ
      (b id ℚ.0# (H.<-resp-≈ (⟺ (arr-0# (embed isRationals H))) (⟺ identityʳ) p))

    -- emb (s · r) in K from emb s · emb r in H.
    transfer-· : ∀ {Δ} {q s r : Δ ⇒ Qᶜ} → emb H q H.< emb H s H.· emb H r → emb K q K.< emb K s K.· emb K r
    transfer-· p = K.<-resp-≈ refl (arr-· (embed isRationals K) _ _)
      (transferQ H K (H.<-resp-≈ refl (⟺ (arr-· (embed isRationals H) _ _)) p))

    transfer-·′ : ∀ {Δ} {q s r : Δ ⇒ Qᶜ} → emb H s H.· emb H r H.< emb H q → emb K s K.· emb K r K.< emb K q
    transfer-·′ p = K.<-resp-≈ (arr-· (embed isRationals K) _ _) refl
      (transferQ H K (H.<-resp-≈ (⟺ (arr-· (embed isRationals H) _ _)) refl p))

    core-below : ∀ {Γ} {x y : Γ ⇒ H.Carrier} {v w} → Below x v → Below y w →
                 H.0# H.< x → H.0# H.< y → (q : Γ ⇒ Qᶜ) → emb H q H.< x H.· y → emb K q K.< v K.· w
    core-below {Γ} {x} {y} {v} {w} bx by 0<x 0<y q p =
      stepB q {a = emb K q} {b = v K.· w} 0<x 0<y p k₁ᵢ
      where
      k₁ : ∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → H.0# H.< emb H r → emb H r H.< x ∘ h →
           emb H (q ∘ h) H.< emb H r H.· (y ∘ h) → emb K (q ∘ h) K.< (v ∘ h) K.· (w ∘ h)
      k₁ {Δ} h r 0<r r<x p₁ =
        stepB (q ∘ h) {a = emb K (q ∘ h)} {b = (v ∘ h) K.· (w ∘ h)} (pos-∘ H h 0<y) 0<r
          (H.<-resp-≈ refl (HH.*-comm Δ _ _) p₁) k₂
        where
        k₂ : ∀ {Δ₂} (h₂ : Δ₂ ⇒ Δ) (s : Δ₂ ⇒ Qᶜ) → H.0# H.< emb H s → emb H s H.< (y ∘ h) ∘ h₂ →
             emb H ((q ∘ h) ∘ h₂) H.< emb H s H.· (emb H r ∘ h₂) →
             emb K (q ∘ h) ∘ h₂ K.< ((v ∘ h) K.· (w ∘ h)) ∘ h₂
        k₂ {Δ₂} h₂ s 0<s s<y p₂ = K.<-resp-≈ sym-assoc eqR (K.<-trans
          (transfer-· {r = r ∘ h₂} (H.<-resp-≈ refl (HH.*-congˡ Δ₂ assoc) p₂))
          (mul-mono K (pos-transfer H K 0<s) (by (h ∘ h₂) s (H.<-resp-≈ refl assoc s<y))
                      (pos-transfer H K (H.<-resp-≈ (H.∘-0 h₂) assoc (H.<-stable h₂ 0<r)))
                      (bx (h ∘ h₂) (r ∘ h₂) (H.<-resp-≈ assoc assoc (H.<-stable h₂ r<x)))))
          where
          eqR : (w ∘ (h ∘ h₂)) K.· (v ∘ (h ∘ h₂)) ≈ ((v ∘ h) K.· (w ∘ h)) ∘ h₂
          eqR = KH.*-comm Δ₂ _ _ ○ KH.*-cong Δ₂ sym-assoc sym-assoc ○ ⟺ (K.∘-· (v ∘ h) (w ∘ h) h₂)
      k₁ᵢ : ∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → H.0# H.< emb H r → emb H r H.< x ∘ h →
            emb H (q ∘ h) H.< emb H r H.· (y ∘ h) → emb K q ∘ h K.< (v K.· w) ∘ h
      k₁ᵢ h r 0<r r<x p₁ = K.<-resp-≈ sym-assoc (⟺ (K.∘-· v w h)) (k₁ h r 0<r r<x p₁)

    core-above : ∀ {Γ} {x y : Γ ⇒ H.Carrier} {v w} → Below x v → Below y w → Above x v → Above y w →
                 H.0# H.< x → H.0# H.< y → (q : Γ ⇒ Qᶜ) → x H.· y H.< emb H q → v K.· w K.< emb K q
    core-above {Γ} {x} {y} {v} {w} bx by ax ay 0<x 0<y q p =
      stepB′ q {a = v K.· w} {b = emb K q} 0<y p k₁ᵢ
      where
      0<v = pos-below bx 0<x
      0<w = pos-below by 0<y
      k₁ : ∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → x ∘ h H.< emb H r →
           emb H r H.· (y ∘ h) H.< emb H (q ∘ h) → (v ∘ h) K.· (w ∘ h) K.< emb K (q ∘ h)
      k₁ {Δ} h r x<r p₁ =
        stepB′ (q ∘ h) {a = (v ∘ h) K.· (w ∘ h)} {b = emb K (q ∘ h)}
          (H.<-trans (pos-∘ H h 0<x) x<r) (H.<-resp-≈ (HH.*-comm Δ _ _) refl p₁) k₂
        where
        k₂ : ∀ {Δ₂} (h₂ : Δ₂ ⇒ Δ) (s : Δ₂ ⇒ Qᶜ) → (y ∘ h) ∘ h₂ H.< emb H s →
             emb H s H.· (emb H r ∘ h₂) H.< emb H ((q ∘ h) ∘ h₂) →
             ((v ∘ h) K.· (w ∘ h)) ∘ h₂ K.< emb K (q ∘ h) ∘ h₂
        k₂ {Δ₂} h₂ s y<s p₂ = K.<-resp-≈ eqL sym-assoc (K.<-trans
          (mul-mono K (pos-∘ K (h ∘ h₂) 0<v) (ax (h ∘ h₂) (r ∘ h₂) (H.<-resp-≈ assoc assoc (H.<-stable h₂ x<r)))
                      (pos-∘ K (h ∘ h₂) 0<w) (ay (h ∘ h₂) s (H.<-resp-≈ assoc refl y<s)))
          (K.<-resp-≈ (KH.*-comm Δ₂ _ _) refl
            (transfer-·′ {s = s} {r = r ∘ h₂} (H.<-resp-≈ (HH.*-congˡ Δ₂ assoc) refl p₂))))
          where
          eqL : (v ∘ (h ∘ h₂)) K.· (w ∘ (h ∘ h₂)) ≈ ((v ∘ h) K.· (w ∘ h)) ∘ h₂
          eqL = KH.*-cong Δ₂ sym-assoc sym-assoc ○ ⟺ (K.∘-· (v ∘ h) (w ∘ h) h₂)
      k₁ᵢ : ∀ {Δ} (h : Δ ⇒ Γ) (r : Δ ⇒ Qᶜ) → x ∘ h H.< emb H r →
            emb H r H.· (y ∘ h) H.< emb H (q ∘ h) → (v K.· w) ∘ h K.< emb K q ∘ h
      k₁ᵢ h r x<r p₁ = K.<-resp-≈ (⟺ (K.∘-· v w h)) sym-assoc (k₁ h r x<r p₁)

    prod-below : ∀ {Γ} {x y : Γ ⇒ H.Carrier} {v w} → Below x v → Below y w →
                 H.0# H.< x → H.0# H.< y → Below (x H.· y) (v K.· w)
    prod-below {x = x} {y} {v} {w} bx by 0<x 0<y g q p =
      K.<-resp-≈ refl (⟺ (K.∘-· v w g))
        (core-below (below-∘ g bx) (below-∘ g by) (pos-∘ H g 0<x) (pos-∘ H g 0<y) q
          (H.<-resp-≈ refl (H.∘-· x y g) p))

    prod-above : ∀ {Γ} {x y : Γ ⇒ H.Carrier} {v w} → Below x v → Below y w → Above x v → Above y w →
                 H.0# H.< x → H.0# H.< y → Above (x H.· y) (v K.· w)
    prod-above {x = x} {y} {v} {w} bx by ax ay 0<x 0<y g q p =
      K.<-resp-≈ (⟺ (K.∘-· v w g)) refl
        (core-above (below-∘ g bx) (below-∘ g by) (above-∘ g ax) (above-∘ g ay)
          (pos-∘ H g 0<x) (pos-∘ H g 0<y) q (H.<-resp-≈ (H.∘-· x y g) refl p))

open Sum using (sum-below; sum-above; prod-below; prod-above; <-glue; pos-∘; pos-transfer; transferQ)

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ)
         (R : DedekindReals isRationals) (F : OrderedField) (arch : IsArchimedean F) where
  private
    module R = DedekindReals R
    module F = OrderedField F
    module ℚ = CommutativeRing ℚ
    Qᶜ = ℚ.Carrier
    RF = R.orderedField

    ⌜_⌝F : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ F.Carrier
    ⌜ q ⌝F = ⌜_⌝ isRationals F q

    ⌜_⌝R : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ R.Carrier
    ⌜ q ⌝R = ⌜_⌝ isRationals RF q

    E = embed isRationals F
    Qo = Ordered.orderedField isRationals
    module Qo = OrderedField Qo
    module HQ (Δ : Obj) = CommutativeRingᴬ (ℚ.homRing Δ)
    module HF (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    module HR (Δ : Obj) = CommutativeRingᴬ (R.homRing Δ)
    ι = fromℕᴿ F.commutativeRing
    ιQ = fromℕᴿ ℚ
    inv : ∀ {Δ} → Δ ⇒ N → Δ ⇒ Qᶜ
    inv m = invℚ isRationals F m

    -- q < q + 1/(m+1) in ℚ.
    ℚ-up : ∀ {Δ} (q : Δ ⇒ Qᶜ) (m : Δ ⇒ N) → q Qo.< q ℚ.+ inv m
    ℚ-up q m = Qo.<-resp-≈ (id-on q) (id-on _) (up isRationals Qo q m)
      where
      id-on : ∀ {Δ} (a : Δ ⇒ Qᶜ) → arr (embed isRationals Qo) ∘ a ≈ a
      id-on a = (IsRationals.unique isRationals (embed isRationals Qo) id⇒ ⟩∘⟨refl) ○ identityˡ

    -- −a < b gives −b < a.
    neg-swap : ∀ {Δ} {a b : Δ ⇒ F.Carrier} → F.- a F.< b → F.- b F.< a
    neg-swap {Δ} {a} {b} p = OFP.0<-⇒< F (F.<-resp-≈ refl eq (OFP.<⇒0<- F p))
      where
      eq : b F.- (F.- a) ≈ a F.- (F.- b)
      eq = HF.+-congˡ Δ (HP.-‿involutive Δ a) ○ HF.+-comm Δ b a ○ HF.+-congˡ Δ (⟺ (HP.-‿involutive Δ b))
        where module HP (Δ : Obj) = RingProperties (CommutativeRingᴬ.ring (F.homRing Δ))

    nat : ∀ {Δ} (n : Δ ⇒ N) → ⌜ ιQ ∘ n ⌝F ≈ ι ∘ n
    nat n = pullˡ (fromℕᴿ-natural E)

  ----------------------------------------------------------------------
  -- Images

  -- v is the image of x: the same rationals lie below, and above.
  record IsImage {Γ} (x : Γ ⇒ F.Carrier) (v : Γ ⇒ R.Carrier) : Set (o ⊔ ℓ ⊔ e) where
    field
      below : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⌜ q ⌝F F.< x ∘ g ⇔ ⌜ q ⌝R R.< v ∘ g
      above : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → x ∘ g F.< ⌜ q ⌝F ⇔ v ∘ g R.< ⌜ q ⌝R

  open IsImage

  image-stable : ∀ {Γ Δ} {x : Γ ⇒ F.Carrier} {v} (h : Δ ⇒ Γ) → IsImage x v → IsImage (x ∘ h) (v ∘ h)
  image-stable h i = record
    { below = λ g q → mk⇔
        (λ p → R.<-resp-≈ refl sym-assoc (to (below i (h ∘ g) q) (F.<-resp-≈ refl assoc p)))
        (λ p → F.<-resp-≈ refl sym-assoc (from (below i (h ∘ g) q) (R.<-resp-≈ refl assoc p)))
    ; above = λ g q → mk⇔
        (λ p → R.<-resp-≈ sym-assoc refl (to (above i (h ∘ g) q) (F.<-resp-≈ assoc refl p)))
        (λ p → F.<-resp-≈ sym-assoc refl (from (above i (h ∘ g) q) (R.<-resp-≈ assoc refl p)))
    }

  image-resp : ∀ {Γ} {x x′ : Γ ⇒ F.Carrier} {v v′} → x ≈ x′ → v ≈ v′ → IsImage x v → IsImage x′ v′
  image-resp x≈ v≈ i = record
    { below = λ g q → mk⇔
        (λ p → R.<-resp-≈ refl (v≈ ⟩∘⟨refl) (to (below i g q) (F.<-resp-≈ refl (⟺ x≈ ⟩∘⟨refl) p)))
        (λ p → F.<-resp-≈ refl (x≈ ⟩∘⟨refl) (from (below i g q) (R.<-resp-≈ refl (⟺ v≈ ⟩∘⟨refl) p)))
    ; above = λ g q → mk⇔
        (λ p → R.<-resp-≈ (v≈ ⟩∘⟨refl) refl (to (above i g q) (F.<-resp-≈ (⟺ x≈ ⟩∘⟨refl) refl p)))
        (λ p → F.<-resp-≈ (x≈ ⟩∘⟨refl) refl (from (above i g q) (R.<-resp-≈ (⟺ v≈ ⟩∘⟨refl) refl p)))
    }

  image-unique : ∀ {Γ} {x : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage x w → v ≈ w
  image-unique {Γ} {x} i j = R.#-tight λ h p →
    let (b , l , r) = to R.#⇔ p
    in initial-glue b (gap i j (h ∘ e₁ b) (R.<-resp-≈ assoc assoc l))
                      (gap j i (h ∘ e₂ b) (R.<-resp-≈ assoc assoc r))
    where
    -- No rational fits between two images of x.
    gap : ∀ {v w} → IsImage x v → IsImage x w → ∀ {Δ} (h : Δ ⇒ Γ) → v ∘ h R.< w ∘ h → IsInitial Δ
    gap {v} {w} i j {Δ} h p = go (density isRationals RF R.isArchimedean {x = v ∘ h} {y = w ∘ h} p)
      where
      go : Dense isRationals RF (v ∘ h) (w ∘ h) → IsInitial Δ
      go (c , q , l , r) = initial-local c (F.<-asym
        (from (above i (h ∘ cover c) q) (R.<-resp-≈ assoc refl l))
        (from (below j (h ∘ cover c) q) (R.<-resp-≈ refl assoc r)))

  image-local : ∀ {Γ} {x : Γ ⇒ F.Carrier} {v} (c : Cover Γ) →
                IsImage (x ∘ cover c) (v ∘ cover c) → IsImage x v
  image-local {Γ} {x} {v} c i = record { below = bl ; above = ab }
    where
    bl : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⌜ q ⌝F F.< x ∘ g ⇔ ⌜ q ⌝R R.< v ∘ g
    bl g q =
      let (d , k , eq) = pullback-cover c g
      in mk⇔
        (λ p → <-local RF d (R.<-resp-≈ sym-assoc (⟺ (square eq v))
                 (to (below i k (q ∘ cover d)) (F.<-resp-≈ assoc (square eq x) (F.<-stable (cover d) p)))))
        (λ p → <-local F d (F.<-resp-≈ sym-assoc (⟺ (square eq x))
                 (from (below i k (q ∘ cover d)) (R.<-resp-≈ assoc (square eq v) (R.<-stable (cover d) p)))))
    ab : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → x ∘ g F.< ⌜ q ⌝F ⇔ v ∘ g R.< ⌜ q ⌝R
    ab g q =
      let (d , k , eq) = pullback-cover c g
      in mk⇔
        (λ p → <-local RF d (R.<-resp-≈ (⟺ (square eq v)) sym-assoc
                 (to (above i k (q ∘ cover d)) (F.<-resp-≈ (square eq x) assoc (F.<-stable (cover d) p)))))
        (λ p → <-local F d (F.<-resp-≈ (⟺ (square eq x)) sym-assoc
                 (from (above i k (q ∘ cover d)) (R.<-resp-≈ (square eq v) assoc (R.<-stable (cover d) p)))))

  ----------------------------------------------------------------------
  -- The cut of x

  Lₓ Uₓ : ∀ {Γ} → Γ ⇒ F.Carrier → Sub (Γ ×ᶜ Qᶜ)
  Lₓ x = ⟨ arr (embed isRationals F) ∘ π₂ , x ∘ π₁ ⟩ ^* F.<ₛ
  Uₓ x = ⟨ x ∘ π₁ , arr (embed isRationals F) ∘ π₂ ⟩ ^* F.<ₛ

  ⊩-Lₓ : ∀ {Γ Δ} {x : Γ ⇒ F.Carrier} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lₓ x ⇔ ⌜ q ⌝F F.< x ∘ g
  ⊩-Lₓ {x = x} g q = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {F.<ₛ}) p))
                          (λ p → from (⊩-^* _ {F.<ₛ}) (⊩-resp-≈ (⟺ eq) p))
    where
    eq : ⟨ arr (embed isRationals F) ∘ π₂ , x ∘ π₁ ⟩ ∘ ⟨ g , q ⟩ ≈ ⟨ ⌜ q ⌝F , x ∘ g ⟩
    eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₂) (pullʳ project₁)

  ⊩-Uₓ : ∀ {Γ Δ} {x : Γ ⇒ F.Carrier} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Uₓ x ⇔ x ∘ g F.< ⌜ q ⌝F
  ⊩-Uₓ {x = x} g q = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {F.<ₛ}) p))
                          (λ p → from (⊩-^* _ {F.<ₛ}) (⊩-resp-≈ (⟺ eq) p))
    where
    eq : ⟨ x ∘ π₁ , arr (embed isRationals F) ∘ π₂ ⟩ ∘ ⟨ g , q ⟩ ≈ ⟨ x ∘ g , ⌜ q ⌝F ⟩
    eq = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (pullʳ project₂)

  cutₓ : ∀ {Γ} (x : Γ ⇒ F.Carrier) → IsCut isRationals (Lₓ x) (Uₓ x)
  cutₓ {Γ} x = record
    { inhabitedL = inhL
    ; inhabitedU = inhU
    ; roundedL   = rL
    ; roundedU   = rU
    ; disjoint   = λ g q pl pu → F.<-asym (to (⊩-Lₓ g q) pl) (to (⊩-Uₓ g q) pu)
    ; located    = loc
    }
    where
    inhL : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Lₓ x
    inhL =
      let (c , n , p) = IsArchimedean.archimedean arch (F.- x)
      in c , ℚ.- (ιQ ∘ n)
           , from (⊩-Lₓ (cover c) _)
               (F.<-resp-≈ (⟺ (arr-neg E _ ○ HF.-‿cong _ (nat n))) refl
                 (neg-swap (F.<-resp-≈ (F.∘-- x (cover c)) refl p)))

    inhU : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Uₓ x
    inhU =
      let (c , n , p) = IsArchimedean.archimedean arch x
      in c , ιQ ∘ n , from (⊩-Uₓ (cover c) _) (F.<-resp-≈ refl (⟺ (nat n)) p)

    rL : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
         ⟨ g , q ⟩ ⊩ Lₓ x ⇔ (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ Lₓ x))
    rL {Δ} g q = mk⇔ (λ p → go (density⁺ isRationals F arch {x = ⌜ q ⌝F} {y = x ∘ g} (to (⊩-Lₓ g q) p))) back
      where
      go : Dense⁺ isRationals F ⌜ q ⌝F (x ∘ g) →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ Lₓ x)
      go (c , q′ , m , l , r) =
        c , q ∘ cover c ℚ.+ inv m , ℚ-up (q ∘ cover c) m
          , from (⊩-Lₓ (g ∘ cover c) _)
              (F.<-resp-≈ (⟺ (arr-+ E _ _)) assoc
                (F.<-trans (F.+-mono-< ⌜ inv m ⌝F (F.<-resp-≈ assoc refl l))
                           (F.<-resp-≈ (arr-+ E _ _) refl r)))
      back : (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c Qo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ Lₓ x)) →
             ⟨ g , q ⟩ ⊩ Lₓ x
      back (c , r , q<r , pr) = from (⊩-Lₓ g q) (<-local F c
        (F.<-resp-≈ sym-assoc sym-assoc
          (F.<-trans (Ordered.hom-< isRationals F E q<r) (to (⊩-Lₓ (g ∘ cover c) r) pr))))

    rU : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
         ⟨ g , q ⟩ ⊩ Uₓ x ⇔ (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ Uₓ x))
    rU {Δ} g q = mk⇔ (λ p → go (density⁺ isRationals F arch {x = x ∘ g} {y = ⌜ q ⌝F} (to (⊩-Uₓ g q) p))) back
      where
      go : Dense⁺ isRationals F (x ∘ g) ⌜ q ⌝F →
           Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ Uₓ x)
      go (c , q′ , m , l , r) =
        c , r₀ , Qo.<-resp-≈ refl sub-add (ℚ-up r₀ m)
          , from (⊩-Uₓ (g ∘ cover c) _)
              (F.<-resp-≈ assoc (⟺ ⌜r₀⌝)
                (F.<-trans l (F.<-resp-≈ (add-sub F _ _) refl
                  (F.+-mono-< (F.- ⌜ inv m ⌝F) (F.<-resp-≈ (arr-+ E _ _) assoc r)))))
        where
        Δ′ = Γ′ c
        r₀ = q ∘ cover c ℚ.- inv m
        sub-add : r₀ ℚ.+ inv m ≈ q ∘ cover c
        sub-add = HQ.+-assoc Δ′ _ _ _ ○ HQ.+-congˡ Δ′ (HQ.-‿inverseˡ Δ′ _) ○ HQ.+-identityʳ Δ′ _
        ⌜r₀⌝ : ⌜ r₀ ⌝F ≈ ⌜ q ∘ cover c ⌝F F.- ⌜ inv m ⌝F
        ⌜r₀⌝ = arr-+ E _ _ ○ HF.+-congˡ Δ′ (arr-neg E _)
      back : (Σ[ c ∈ Cover Δ ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r Qo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ Uₓ x)) →
             ⟨ g , q ⟩ ⊩ Uₓ x
      back (c , r , r<q , pr) = from (⊩-Uₓ g q) (<-local F c
        (F.<-resp-≈ sym-assoc sym-assoc
          (F.<-trans (to (⊩-Uₓ (g ∘ cover c) r) pr) (Ordered.hom-< isRationals F E r<q))))

    loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q Qo.< r →
          Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ Lₓ x × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ Uₓ x)
    loc g {q} {r} q<r =
      let (b , l , u) = F.<-cotrans {x = ⌜ q ⌝F} {y = ⌜ r ⌝F} (Ordered.hom-< isRationals F E q<r) (x ∘ g)
      in b , from (⊩-Lₓ (g ∘ e₁ b) (q ∘ e₁ b)) (F.<-resp-≈ assoc assoc l)
           , from (⊩-Uₓ (g ∘ e₂ b) (r ∘ e₂ b)) (F.<-resp-≈ assoc assoc u)

  -- Locally, the value of the cut is an image.
  image-on-cover : ∀ {Γ} (x : Γ ⇒ F.Carrier) → Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ] IsImage (x ∘ cover c) v
  image-on-cover {Γ} x = go (IsDedekindComplete.value R.isDedekindComplete (Lₓ x) (Uₓ x) (cutₓ x))
    where
    ⊩-⁂ : ∀ {Γ′ Δ} {φ : Sub (Γ ×ᶜ Qᶜ)} (k : Γ′ ⇒ Γ) (g : Δ ⇒ Γ′) (q : Δ ⇒ Qᶜ) →
          ⟨ g , q ⟩ ⊩ (k ⁂ id) ^* φ ⇔ ⟨ k ∘ g , q ⟩ ⊩ φ
    ⊩-⁂ {φ = φ} k g q = mk⇔ (λ p → ⊩-resp-≈ eq (to (⊩-^* _ {φ}) p))
                             (λ p → from (⊩-^* _ {φ}) (⊩-resp-≈ (⟺ eq) p))
      where
      eq : (k ⁂ id) ∘ ⟨ g , q ⟩ ≈ ⟨ k ∘ g , q ⟩
      eq = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

    go : Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ]
           IsCutValue isRationals RF ((cover c ⁂ id) ^* Lₓ x) ((cover c ⁂ id) ^* Uₓ x) v →
         Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ] IsImage (x ∘ cover c) v
    go (c , v , cv) = c , v , record
      { below = λ g q → mk⇔
          (λ p → to (IsCutValue.lower cv g q)
                    (from (⊩-⁂ (cover c) g q) (from (⊩-Lₓ (cover c ∘ g) q) (F.<-resp-≈ refl assoc p))))
          (λ p → F.<-resp-≈ refl sym-assoc
                    (to (⊩-Lₓ (cover c ∘ g) q) (to (⊩-⁂ (cover c) g q) (from (IsCutValue.lower cv g q) p))))
      ; above = λ g q → mk⇔
          (λ p → to (IsCutValue.upper cv g q)
                    (from (⊩-⁂ (cover c) g q) (from (⊩-Uₓ (cover c ∘ g) q) (F.<-resp-≈ assoc refl p))))
          (λ p → F.<-resp-≈ sym-assoc refl
                    (to (⊩-Uₓ (cover c ∘ g) q) (to (⊩-⁂ (cover c) g q) (from (IsCutValue.upper cv g q) p))))
      }

  -- Images exist.
  image : ∀ {Γ} (x : Γ ⇒ F.Carrier) → Σ[ v ∈ Γ ⇒ R.Carrier ] IsImage x v
  image {Γ} x = go (image-on-cover x)
    where
    go : Σ[ c ∈ Cover Γ ] Σ[ v ∈ Γ′ c ⇒ R.Carrier ] IsImage (x ∘ cover c) v → Σ[ v ∈ Γ ⇒ R.Carrier ] IsImage x v
    go (c , v , i) = proj₁ d , image-local c (image-resp refl (⟺ (proj₂ d)) i)
      where
      agree : ∀ {D} (h g : D ⇒ Γ′ c) → cover c ∘ h ≈ cover c ∘ g → v ∘ h ≈ v ∘ g
      agree h g eq = image-unique (image-stable h i)
        (image-resp (assoc ○ (refl⟩∘⟨ ⟺ eq) ○ sym-assoc) refl (image-stable g i))
      d : Σ[ y ∈ Γ ⇒ R.Carrier ] y ∘ cover c ≈ v
      d = descend c v agree

  -- The image map F ⇒ R.
  φ : F.Carrier ⇒ R.Carrier
  φ = proj₁ (image id)

  φ-image : ∀ {Γ} (x : Γ ⇒ F.Carrier) → IsImage x (φ ∘ x)
  φ-image x = image-resp identityˡ refl (image-stable x (proj₂ (image id)))

  ----------------------------------------------------------------------
  -- Images respect the structure

  image-< : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → x F.< y → v R.< w
  image-< {Γ} {x} {y} {v} {w} i j p = go (density isRationals F arch {x = x} {y = y} p)
    where
    go : Dense isRationals F x y → v R.< w
    go (c , q , l , r) = <-local RF c (R.<-trans (to (above i (cover c) q) l) (to (below j (cover c) q) r))

  image-const : ∀ {Γ} (a : Γ ⇒ Qᶜ) → IsImage ⌜ a ⌝F ⌜ a ⌝R
  image-const a = record
    { below = λ g q → mk⇔
        (λ p → R.<-resp-≈ refl sym-assoc (transferQ isRationals F RF (F.<-resp-≈ refl assoc p)))
        (λ p → F.<-resp-≈ refl sym-assoc (transferQ isRationals RF F (R.<-resp-≈ refl assoc p)))
    ; above = λ g q → mk⇔
        (λ p → R.<-resp-≈ sym-assoc refl (transferQ isRationals F RF (F.<-resp-≈ assoc refl p)))
        (λ p → F.<-resp-≈ sym-assoc refl (transferQ isRationals RF F (R.<-resp-≈ assoc refl p)))
    }

  image-0 : ∀ {Γ} → IsImage (F.0# {Γ}) R.0#
  image-0 = image-resp (arr-0# E) (arr-0# (embed isRationals RF)) (image-const ℚ.0#)

  image-1 : ∀ {Γ} → IsImage (F.1# {Γ}) R.1#
  image-1 = image-resp (arr-1# E) (arr-1# (embed isRationals RF)) (image-const ℚ.1#)

  image-+ : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → IsImage (x F.+ y) (v R.+ w)
  image-+ i j = record
    { below = λ g q → mk⇔
        (sum-below isRationals F arch RF (λ g q → to (below i g q)) (λ g q → to (below j g q)) g q)
        (sum-below isRationals RF R.isArchimedean F (λ g q → from (below i g q)) (λ g q → from (below j g q)) g q)
    ; above = λ g q → mk⇔
        (sum-above isRationals F arch RF (λ g q → to (above i g q)) (λ g q → to (above j g q)) g q)
        (sum-above isRationals RF R.isArchimedean F (λ g q → from (above i g q)) (λ g q → from (above j g q)) g q)
    }

  image-pos-· : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → F.0# F.< x → F.0# F.< y →
                IsImage x v → IsImage y w → IsImage (x F.· y) (v R.· w)
  image-pos-· 0<x 0<y i j = record
    { below = λ g q → mk⇔
        (prod-below isRationals F arch RF (λ g q → to (below i g q)) (λ g q → to (below j g q)) 0<x 0<y g q)
        (prod-below isRationals RF R.isArchimedean F (λ g q → from (below i g q)) (λ g q → from (below j g q))
          0<v 0<w g q)
    ; above = λ g q → mk⇔
        (prod-above isRationals F arch RF (λ g q → to (below i g q)) (λ g q → to (below j g q))
          (λ g q → to (above i g q)) (λ g q → to (above j g q)) 0<x 0<y g q)
        (prod-above isRationals RF R.isArchimedean F (λ g q → from (below i g q)) (λ g q → from (below j g q))
          (λ g q → from (above i g q)) (λ g q → from (above j g q)) 0<v 0<w g q)
    }
    where
    0<v = image-< image-0 i 0<x
    0<w = image-< image-0 j 0<y

  -- x·y + (A·(y+B) + B·(x+A)) = (x+A)·(y+B) + A·B in any commutative ring.
  shift-ident : ∀ (G : OrderedField) {Δ} (x y A B : Δ ⇒ OrderedField.Carrier G) →
                let open OrderedField G in
                x · y + (A · (y + B) + B · (x + A)) ≈ (x + A) · (y + B) + A · B
  shift-ident G {Δ} = solve 4 (λ x y A B → x :* y :+ (A :* (y :+ B) :+ B :* (x :+ A))
                                         := (x :+ A) :* (y :+ B) :+ A :* B) refl
    where open Solver (CommutativeRingᴬ.commutativeSemiring (OrderedField.homRing G Δ))

  image-·-at : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → (a b : Γ ⇒ Qᶜ) →
               F.0# F.< ⌜ a ⌝F → F.0# F.< ⌜ b ⌝F →
               F.0# F.< x F.+ ⌜ a ⌝F → F.0# F.< y F.+ ⌜ b ⌝F → IsImage (x F.· y) (v R.· w)
  image-·-at {Γ} {x} {y} {v} {w} i j a b 0<A 0<B 0<X 0<Y =
    image-resp refl u≈vw (proj₂ (image (x F.· y)))
    where
    A = ⌜ a ⌝F
    B = ⌜ b ⌝F
    iA = image-const a
    iB = image-const b
    iX = image-+ i iA
    iY = image-+ j iB
    u = proj₁ (image (x F.· y))
    Z = ⌜ a ⌝R R.· (w R.+ ⌜ b ⌝R) R.+ ⌜ b ⌝R R.· (v R.+ ⌜ a ⌝R)
    L : IsImage ((x F.+ A) F.· (y F.+ B) F.+ A F.· B) (u R.+ Z)
    L = image-resp (shift-ident F x y A B) refl
          (image-+ (proj₂ (image (x F.· y))) (image-+ (image-pos-· 0<A 0<Y iA iY) (image-pos-· 0<B 0<X iB iX)))
    Rt : IsImage ((x F.+ A) F.· (y F.+ B) F.+ A F.· B)
                 ((v R.+ ⌜ a ⌝R) R.· (w R.+ ⌜ b ⌝R) R.+ ⌜ a ⌝R R.· ⌜ b ⌝R)
    Rt = image-+ (image-pos-· 0<X 0<Y iX iY) (image-pos-· 0<A 0<B iA iB)
    uZ : u R.+ Z ≈ (v R.· w) R.+ Z
    uZ = image-unique L Rt ○ ⟺ (shift-ident RF v w ⌜ a ⌝R ⌜ b ⌝R)
    u≈vw : u ≈ v R.· w
    u≈vw = ⟺ (add-sub RF u Z) ○ HR.+-cong Γ uZ refl ○ add-sub RF (v R.· w) Z

  image-· : ∀ {Γ} {x y : Γ ⇒ F.Carrier} {v w} → IsImage x v → IsImage y w → IsImage (x F.· y) (v R.· w)
  -- Locally, a positive rational shifts x to a positive element.
  shift : ∀ {Γ} (x : Γ ⇒ F.Carrier) →
          Σ[ c ∈ Cover Γ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ] (F.0# F.< ⌜ a ⌝F × F.0# F.< x ∘ cover c F.+ ⌜ a ⌝F)
  shift {Γ} x = go (IsArchimedean.archimedean arch (F.- x))
    where
    go : Σ[ c ∈ Cover Γ ] Σ[ n ∈ Γ′ c ⇒ N ] (F.- x) ∘ cover c F.< ι ∘ n →
         Σ[ c ∈ Cover Γ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ] (F.0# F.< ⌜ a ⌝F × F.0# F.< x ∘ cover c F.+ ⌜ a ⌝F)
    go (c , n , p) = c , ιQ ∘ sucᴺ n , F.<-resp-≈ refl (⟺ (nat (sucᴺ n))) (fromℕ-suc-pos F n) ,
      F.<-resp-≈ refl eq (OFP.<⇒0<- F (F.<-trans (F.<-resp-≈ (F.∘-- x (cover c)) refl p) n<sn))
      where
      Δ = Γ′ c
      n<sn : ι ∘ n F.< ⌜ ιQ ∘ sucᴺ n ⌝F
      n<sn = F.<-resp-≈ (HF.+-identityʳ Δ _) (⟺ (fromℕᴿ-suc {F.commutativeRing} n) ○ ⟺ (nat (sucᴺ n)))
               (OFP.+-monoˡ-< F (ι ∘ n) (OFP.0<1′ F))
      eq : ⌜ ιQ ∘ sucᴺ n ⌝F F.- (F.- (x ∘ cover c)) ≈ x ∘ cover c F.+ ⌜ ιQ ∘ sucᴺ n ⌝F
      eq = HF.+-congˡ Δ (HP.-‿involutive Δ _) ○ HF.+-comm Δ _ _
        where module HP (Δ : Obj) = RingProperties (CommutativeRingᴬ.ring (F.homRing Δ))
  image-· {Γ} {x} {y} {v} {w} i j = goX (shift x)
    where
    goX : Σ[ c ∈ Cover Γ ] Σ[ a ∈ Γ′ c ⇒ Qᶜ ] (F.0# F.< ⌜ a ⌝F × F.0# F.< x ∘ cover c F.+ ⌜ a ⌝F) →
          IsImage (x F.· y) (v R.· w)
    goX (c , a , 0<A , 0<XA) = goY (shift (y ∘ cover c))
      where
      goY : Σ[ d ∈ Cover (Γ′ c) ] Σ[ b ∈ Γ′ d ⇒ Qᶜ ] (F.0# F.< ⌜ b ⌝F × F.0# F.< (y ∘ cover c) ∘ cover d F.+ ⌜ b ⌝F) →
            IsImage (x F.· y) (v R.· w)
      goY (d , b , 0<B , 0<YB) = image-local (c ⊙ d)
        (image-resp (⟺ (F.∘-· x y (cover c ∘ cover d))) (⟺ (R.∘-· v w (cover c ∘ cover d)))
          (image-·-at (image-stable (cover c ∘ cover d) i) (image-stable (cover c ∘ cover d) j) (a ∘ cover d) b
            (F.<-resp-≈ refl assoc (pos-∘ isRationals F (cover d) 0<A)) 0<B
            (F.<-resp-≈ refl (F.∘-+ _ _ (cover d) ○ HF.+-cong _ assoc assoc) (pos-∘ isRationals F (cover d) 0<XA))
            (F.<-resp-≈ refl (HF.+-cong _ assoc refl) 0<YB)))

  toDedekind : OrderedField⇒ F RF
  toDedekind = record
    { ring⇒ = record
      { arr           = φ
      ; preserves-add = binary {op = F.add} (image-+ (φ-image π₁) (φ-image π₂))
      ; preserves-mul = binary {op = F.mul} (image-· (φ-image π₁) (φ-image π₂))
      ; preserves-0   = nullary {c = F.zero} image-0
      ; preserves-1   = nullary {c = F.one} image-1
      }
    ; preserves-< = λ {_} {x} {y} p → image-< (φ-image x) (φ-image y) p
    }
    where
    binary : ∀ {op : F.Carrier ×ᶜ F.Carrier ⇒ F.Carrier} {op′ : R.Carrier ×ᶜ R.Carrier ⇒ R.Carrier} →
             IsImage (op ∘ ⟨ π₁ , π₂ ⟩) (op′ ∘ ⟨ φ ∘ π₁ , φ ∘ π₂ ⟩) → φ ∘ op ≈ op′ ∘ (φ ⁂ φ)
    binary i = (refl⟩∘⟨ (⟺ identityʳ ○ (refl⟩∘⟨ ⟺ η))) ○ image-unique (φ-image _) i

    nullary : ∀ {c c′} → IsImage (c ∘ !) (c′ ∘ !) → φ ∘ c ≈ c′
    nullary i = (refl⟩∘⟨ (⟺ identityʳ ○ (refl⟩∘⟨ !-unique₂))) ○ image-unique (φ-image _) i
              ○ (refl⟩∘⟨ !-unique₂) ○ identityʳ
