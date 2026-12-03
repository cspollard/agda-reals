{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The inverse of a positive cut (M7; the standard formula, cf.
-- Troelstra–van Dalen §5.5). For a cut (L, U) whose upper
-- elements are positive and with a positive lower element,
--
--   Lᵢ = { q | ∃ u ∈ U. q · u < 1 },   Uᵢ = { q | ∃ l ∈ L. 0 < l ∧ 1 < q · l }
--
-- is a cut. Locatedness: for q < m < r, locally q < 0 (then q ∈ Lᵢ) or
-- 0 < m; then 1/r < 1/m and locatedness of (L, U) there gives
-- 1/m ∈ U (so q ∈ Lᵢ) or 1/r ∈ L (so, rounding up, r ∈ Uᵢ).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.Inverse
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Witness regular extensive pnno isRationals
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  module RS (Γ : Obj) = RingSolver (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  ----------------------------------------------------------------------
  -- Facts about ℚ

  -- 0 < c, x · c < y · c ⇒ x < y
  reflect : ∀ {D} {x y c : D ⇒ Qᶜ} → ℚ.0# ℚo.< c → x ℚ.· c ℚo.< y ℚ.· c → x ℚo.< y
  reflect {D} {x} {y} {c} 0<c p =
    OFP.0<-⇒< Qf (OFP.pos-cancel Qf 0<c (ℚo.<-resp-≈ refl eq (OFP.<⇒0<- Qf p)))
    where
    eq : y ℚ.· c ℚ.- x ℚ.· c ≈ (y ℚ.- x) ℚ.· c
    eq = solve 3 (λ X Y C → Y :* C :- X :* C := (Y :- X) :* C) refl x y c
      where open RS D

  -- 0 < c, x < y ⇒ c · x < c · y
  mono-l : ∀ {D} {x y c : D ⇒ Qᶜ} → ℚ.0# ℚo.< c → x ℚo.< y → c ℚ.· x ℚo.< c ℚ.· y
  mono-l {D} {x} {y} {c} 0<c p =
    ℚo.<-resp-≈ (QH.*-comm D x c) (QH.*-comm D y c) (OFP.·-monoʳ-< Qf 0<c p)

  S0< : ∀ {D E} {y : D ⇒ Qᶜ} (h : E ⇒ D) → ℚ.0# ℚo.< y → ℚ.0# ℚo.< y ∘ h
  S0< h p = ℚo.<-resp-≈ (ℚ.∘-0 h) refl (ℚo.<-stable h p)

  S<0 : ∀ {D E} {y : D ⇒ Qᶜ} (h : E ⇒ D) → y ℚo.< ℚ.0# → y ∘ h ℚo.< ℚ.0#
  S<0 h p = ℚo.<-resp-≈ refl (ℚ.∘-0 h) (ℚo.<-stable h p)

  S·1 : ∀ {D E} {x y : D ⇒ Qᶜ} (h : E ⇒ D) → x ℚ.· y ≈ ℚ.1# → (x ∘ h) ℚ.· (y ∘ h) ≈ ℚ.1#
  S·1 {x = x} {y} h eq = ⟺ (ℚ.∘-· x y h) ○ (eq ⟩∘⟨refl) ○ ℚ.∘-1 h

  -- positive rationals have positive inverses
  inv : ∀ {D} {x : D ⇒ Qᶜ} → ℚ.0# ℚo.< x → Σ[ y ∈ D ⇒ Qᶜ ] (x ℚ.· y ≈ ℚ.1# × ℚ.0# ℚo.< y)
  inv 0<x = let (y , eq) = ℚo.inverse (ℚo.#-inr 0<x) in y , eq , OFP.inv-pos Qf 0<x eq

  -- u · v ≈ 1 ⇒ (m · v) · u ≈ m
  cancel : ∀ {D} {u v : D ⇒ Qᶜ} (m : D ⇒ Qᶜ) → u ℚ.· v ≈ ℚ.1# → (m ℚ.· v) ℚ.· u ≈ m
  cancel {D} {u} {v} m eq =
      solve 3 (λ M U V → (M :* V) :* U := M :* (U :* V)) refl m u v
    ○ QH.*-congˡ D eq ○ QH.*-identityʳ D m
    where open RS D

  _<′_ _>′_ : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
  a <′ b = a ℚo.< b
  a >′ b = b ℚo.< a

------------------------------------------------------------------------
-- The inverse cut

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U)
  (pos-U : ∀ {Δ} (g : Δ ⇒ Γ) {u : Δ ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ U → ℚ.0# ℚo.< u)
  (pos-L : Σ[ c ∈ Cover Γ ] Σ[ l ∈ Γ′ c ⇒ Qᶜ ] (⟨ cover c , l ⟩ ⊩ L × ℚ.0# ℚo.< l))
  where
  private
    module IC = S.IsCut ic

  Lᵢ Uᵢ : Sub (Γ ×ᶜ Qᶜ)
  Lᵢ = Witₛ U ρ⁻L
  Uᵢ = Witₛ L ρ⁻U

  private
    ------------------------------------------------------------------
    -- Inhabitedness: 0 ∈ Lᵢ; and 2/l ∈ Uᵢ for 0 < l ∈ L.

    inhL : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Lᵢ
    inhL = go IC.inhabitedU
      where
      go : Σ[ c ∈ Cover Γ ] Σ[ u ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , u ⟩ ⊩ U →
           Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Lᵢ
      go (c , u , u∈) = c , ℚ.0# , Wit-intro U ρ⁻L (cover c) ℚ.0# u u∈
        (from (⊩-ρ⁻L ℚ.0# u) (ℚo.<-resp-≈ (QH.sym _ (QH.zeroˡ _ u)) refl (OFP.0<1′ Qf)))

    inhU : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Uᵢ
    inhU = go pos-L
      where
      go : Σ[ c ∈ Cover Γ ] Σ[ l ∈ Γ′ c ⇒ Qᶜ ] (⟨ cover c , l ⟩ ⊩ L × ℚ.0# ℚo.< l) →
           Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Uᵢ
      go (c , l , l∈ , 0<l) = go′ (inv 0<l)
        where
        E = Γ′ c
        go′ : Σ[ w ∈ E ⇒ Qᶜ ] (l ℚ.· w ≈ ℚ.1# × ℚ.0# ℚo.< w) →
              Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ Uᵢ
        go′ (w , lw , _) = c , w ℚ.+ w , Wit-intro L ρ⁻U (cover c) (w ℚ.+ w) l l∈
          (from (⊩-ρ⁻U (w ℚ.+ w) l) (0<l , ℚo.<-resp-≈ refl eq (OFP.<+1 Qf ℚ.1#)))
          where
          eq : ℚ.1# ℚ.+ ℚ.1# ≈ (w ℚ.+ w) ℚ.· l
          eq = QH.sym E (solve 2 (λ W L → (W :+ W) :* L := L :* W :+ L :* W) refl w l
                         ○ QH.+-cong E lw lw)
            where open RS E

    ------------------------------------------------------------------
    -- Roundedness

    shrinkL : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ U → ⟨ q , u ⟩ ⊩ ρ⁻L →
              Σ[ r ∈ D ⇒ Qᶜ ] (q ℚo.< r × ⟨ r , u ⟩ ⊩ ρ⁻L)
    shrinkL {D} g {q} {u} u∈ ρu = go (OFP.dense Qf (to (⊩-ρ⁻L q u) ρu)) (inv 0<u)
      where
      0<u = pos-U g u∈
      go : Σ[ m ∈ D ⇒ Qᶜ ] (q ℚ.· u ℚo.< m × m ℚo.< ℚ.1#) →
           Σ[ v ∈ D ⇒ Qᶜ ] (u ℚ.· v ≈ ℚ.1# × ℚ.0# ℚo.< v) →
           Σ[ r ∈ D ⇒ Qᶜ ] (q ℚo.< r × ⟨ r , u ⟩ ⊩ ρ⁻L)
      go (m , qu<m , m<1) (v , uv , _) =
          m ℚ.· v
        , reflect 0<u (ℚo.<-resp-≈ refl (QH.sym D (cancel m uv)) qu<m)
        , from (⊩-ρ⁻L (m ℚ.· v) u) (ℚo.<-resp-≈ (QH.sym D (cancel m uv)) refl m<1)

    closedL : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ U → ⟨ r , u ⟩ ⊩ ρ⁻L → q ℚo.< r →
              ⟨ q , u ⟩ ⊩ ρ⁻L
    closedL g {q} {r} {u} u∈ ρr q<r = from (⊩-ρ⁻L q u)
      (ℚo.<-trans (OFP.·-monoʳ-< Qf (pos-U g u∈) q<r) (to (⊩-ρ⁻L r u) ρr))

    shrinkU : ∀ {D} (g : D ⇒ Γ) {q l : D ⇒ Qᶜ} → ⟨ g , l ⟩ ⊩ L → ⟨ q , l ⟩ ⊩ ρ⁻U →
              Σ[ r ∈ D ⇒ Qᶜ ] (r ℚo.< q × ⟨ r , l ⟩ ⊩ ρ⁻U)
    shrinkU {D} g {q} {l} l∈ ρl = go (to (⊩-ρ⁻U q l) ρl)
      where
      go : ℚ.0# ℚo.< l × ℚ.1# ℚo.< q ℚ.· l → Σ[ r ∈ D ⇒ Qᶜ ] (r ℚo.< q × ⟨ r , l ⟩ ⊩ ρ⁻U)
      go (0<l , 1<ql) = go′ (OFP.dense Qf 1<ql) (inv 0<l)
        where
        go′ : Σ[ m ∈ D ⇒ Qᶜ ] (ℚ.1# ℚo.< m × m ℚo.< q ℚ.· l) →
              Σ[ v ∈ D ⇒ Qᶜ ] (l ℚ.· v ≈ ℚ.1# × ℚ.0# ℚo.< v) →
              Σ[ r ∈ D ⇒ Qᶜ ] (r ℚo.< q × ⟨ r , l ⟩ ⊩ ρ⁻U)
        go′ (m , 1<m , m<ql) (v , lv , _) =
            m ℚ.· v
          , reflect 0<l (ℚo.<-resp-≈ (QH.sym D (cancel m lv)) refl m<ql)
          , from (⊩-ρ⁻U (m ℚ.· v) l) (0<l , ℚo.<-resp-≈ refl (QH.sym D (cancel m lv)) 1<m)

    closedU : ∀ {D} (g : D ⇒ Γ) {q r l : D ⇒ Qᶜ} → ⟨ g , l ⟩ ⊩ L → ⟨ r , l ⟩ ⊩ ρ⁻U → q >′ r →
              ⟨ q , l ⟩ ⊩ ρ⁻U
    closedU g {q} {r} {l} l∈ ρr r<q = go (to (⊩-ρ⁻U r l) ρr)
      where
      go : ℚ.0# ℚo.< l × ℚ.1# ℚo.< r ℚ.· l → ⟨ q , l ⟩ ⊩ ρ⁻U
      go (0<l , 1<rl) = from (⊩-ρ⁻U q l) (0<l , ℚo.<-trans 1<rl (OFP.·-monoʳ-< Qf 0<l r<q))

    ------------------------------------------------------------------
    -- Disjointness: q ∈ Lᵢ ∩ Uᵢ gives 1 < q · l < q · u < 1.

    disj : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lᵢ → ⟨ g , q ⟩ ⊩ Uᵢ → IsInitial Δ
    disj {Δ} g q l u = go₁ (Wit-elim U ρ⁻L g q l)
      where
      go₁ : Σ[ c ∈ Cover Δ ] Σ[ v ∈ Γ′ c ⇒ Qᶜ ] (⟨ g ∘ cover c , v ⟩ ⊩ U × ⟨ q ∘ cover c , v ⟩ ⊩ ρ⁻L) →
            IsInitial Δ
      go₁ (c , v , v∈ , ρv) =
        initial-local c (go₂ (Wit-elim L ρ⁻U (g ∘ C) (q ∘ C) (Cuts.⊩-later {φ = Uᵢ} C u)))
        where
        C = cover c
        go₂ : Σ[ d ∈ Cover (Γ′ c) ] Σ[ w ∈ Γ′ d ⇒ Qᶜ ]
                (⟨ (g ∘ C) ∘ cover d , w ⟩ ⊩ L × ⟨ (q ∘ C) ∘ cover d , w ⟩ ⊩ ρ⁻U) → IsInitial (Γ′ c)
        go₂ (d , w , w∈ , ρw) = go₃ (to (⊩-ρ⁻U q′ w) ρw)
          where
          D = cover d
          q′ = (q ∘ C) ∘ D
          v′ = v ∘ D
          go₃ : ℚ.0# ℚo.< w × ℚ.1# ℚo.< q′ ℚ.· w → IsInitial (Γ′ c)
          go₃ (0<w , big) = initial-local d (ℚo.<-irrefl (ℚo.<-trans big (ℚo.<-trans mid small)))
            where
            w<v : w ℚo.< v′
            w<v = Cuts.L<U ic ((g ∘ C) ∘ D) w∈ (Cuts.⊩-later {φ = U} D v∈)
            0<q′ : ℚ.0# ℚo.< q′
            0<q′ = OFP.pos-cancel Qf 0<w (ℚo.<-trans (OFP.0<1′ Qf) big)
            mid : q′ ℚ.· w ℚo.< q′ ℚ.· v′
            mid = mono-l 0<q′ w<v
            small : q′ ℚ.· v′ ℚo.< ℚ.1#
            small = ℚo.<-resp-≈ (ℚ.∘-· (q ∘ C) v D) (ℚ.∘-1 D)
                      (ℚo.<-stable D (to (⊩-ρ⁻L (q ∘ C) v) ρv))

    ------------------------------------------------------------------
    -- Locatedness

    -- negative rationals are in Lᵢ
    negL : ∀ {D} (G : D ⇒ Γ) {Q : D ⇒ Qᶜ} → Q ℚo.< ℚ.0# → ⟨ G , Q ⟩ ⊩ Lᵢ
    negL {D} G {Q} Q<0 = go (Cuts.inhabited-at IC.inhabitedU G)
      where
      go : Σ[ d ∈ Cover D ] Σ[ u ∈ Γ′ d ⇒ Qᶜ ] ⟨ G ∘ cover d , u ⟩ ⊩ U → ⟨ G , Q ⟩ ⊩ Lᵢ
      go (d , u , u∈) =
        ⊩-local {a = ⟨ G , Q ⟩} {φ = Lᵢ} d (⊩-resp-≈ {φ = Lᵢ} (⟺ ⟨⟩∘)
          (Wit-intro U ρ⁻L (G ∘ cover d) (Q ∘ cover d) u u∈ (from (⊩-ρ⁻L (Q ∘ cover d) u)
            (ℚo.<-trans
              (ℚo.<-resp-≈ refl (QH.zeroˡ _ u) (OFP.·-monoʳ-< Qf (pos-U (G ∘ cover d) u∈) (S<0 (cover d) Q<0)))
              (OFP.0<1′ Qf)))))

    -- 0 < M, Q < M < R
    posLoc : ∀ {D} (G : D ⇒ Γ) {Q M R : D ⇒ Qᶜ} →
             ℚ.0# ℚo.< M → Q ℚo.< M → M ℚo.< R → Loc Lᵢ Uᵢ G Q R
    posLoc {D} G {Q} {M} {R} 0<M Q<M M<R = go₁ (inv 0<M) (inv (ℚo.<-trans 0<M M<R))
      where
      go₁ : Σ[ a ∈ D ⇒ Qᶜ ] (M ℚ.· a ≈ ℚ.1# × ℚ.0# ℚo.< a) →
            Σ[ w ∈ D ⇒ Qᶜ ] (R ℚ.· w ≈ ℚ.1# × ℚ.0# ℚo.< w) → Loc Lᵢ Uᵢ G Q R
      go₁ (a , Ma , 0<a) (w , Rw , 0<w) = go₂ (IC.located G w<a)
        where
        0<R = ℚo.<-trans 0<M M<R
        -- w · M < w · R = 1 = a · M
        w<a : w ℚo.< a
        w<a = reflect 0<M (ℚo.<-resp-≈ refl
                (QH.*-comm D w R ○ Rw ○ QH.sym D Ma ○ QH.*-comm D M a)
                (mono-l 0<w M<R))

        go₂ : Σ[ b ∈ BinaryCover D ] (⟨ G ∘ e₁ b , w ∘ e₁ b ⟩ ⊩ L × ⟨ G ∘ e₂ b , a ∘ e₂ b ⟩ ⊩ U) →
              Loc Lᵢ Uᵢ G Q R
        go₂ (b , w∈ , a∈) = Loc-glue Lᵢ Uᵢ b
          (go₃ (to (IC.roundedL (G ∘ h₁) (w ∘ h₁)) w∈))
          (Loc-inl Lᵢ Uᵢ (Wit-intro U ρ⁻L (G ∘ h₂) (Q ∘ h₂) (a ∘ h₂) a∈ (from (⊩-ρ⁻L (Q ∘ h₂) (a ∘ h₂))
            (ℚo.<-resp-≈ refl (S·1 h₂ Ma) (OFP.·-monoʳ-< Qf (S0< h₂ 0<a) (ℚo.<-stable h₂ Q<M))))))
          where
          h₁ = e₁ b
          h₂ = e₂ b
          -- w ∈ L: round up to l > w; then 1 = R · w < R · l, so R ∈ Uᵢ
          go₃ : Σ[ d ∈ Cover _ ] Σ[ l ∈ Γ′ d ⇒ Qᶜ ]
                  ((w ∘ h₁) ∘ cover d ℚo.< l × ⟨ (G ∘ h₁) ∘ cover d , l ⟩ ⊩ L) →
                Loc Lᵢ Uᵢ (G ∘ h₁) (Q ∘ h₁) (R ∘ h₁)
          go₃ (d , l , w<l , l∈) = Loc-local Lᵢ Uᵢ d (Loc-inr Lᵢ Uᵢ
            (Wit-intro L ρ⁻U ((G ∘ h₁) ∘ cover d) ((R ∘ h₁) ∘ cover d) l l∈
              (from (⊩-ρ⁻U ((R ∘ h₁) ∘ cover d) l)
                ( ℚo.<-trans (S0< (cover d) (S0< h₁ 0<w)) w<l
                , ℚo.<-resp-≈ (S·1 (cover d) (S·1 h₁ Rw)) refl
                    (mono-l (S0< (cover d) (S0< h₁ 0<R)) w<l) ))))

    loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q ℚo.< r →
          Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ Lᵢ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ Uᵢ)
    loc {Δ} g {q} {r} q<r = Loc-out Lᵢ Uᵢ (go (OFP.dense Qf q<r))
      where
      go : Σ[ m ∈ Δ ⇒ Qᶜ ] (q ℚo.< m × m ℚo.< r) → Loc Lᵢ Uᵢ g q r
      go (m , q<m , m<r) = go′ (ℚo.<-cotrans q<m ℚ.0#)
        where
        go′ : Σ[ b ∈ BinaryCover Δ ] (q ∘ e₁ b ℚo.< ℚ.0# ∘ e₁ b × ℚ.0# ∘ e₂ b ℚo.< m ∘ e₂ b) →
              Loc Lᵢ Uᵢ g q r
        go′ (b , q<0 , 0<m) = Loc-glue Lᵢ Uᵢ b
          (Loc-inl Lᵢ Uᵢ (negL (g ∘ e₁ b) (ℚo.<-resp-≈ refl (ℚ.∘-0 (e₁ b)) q<0)))
          (posLoc (g ∘ e₂ b) (ℚo.<-resp-≈ (ℚ.∘-0 (e₂ b)) refl 0<m)
            (ℚo.<-stable (e₂ b) q<m) (ℚo.<-stable (e₂ b) m<r))

  IsCut-inv : S.IsCut isRationals Lᵢ Uᵢ
  IsCut-inv = record
    { inhabitedL = inhL
    ; inhabitedU = inhU
    ; roundedL   = Wit-rounded {φ = U} {ρ = ρ⁻L} _<′_ (λ h → ℚo.<-stable h) shrinkL closedL
    ; roundedU   = Wit-rounded {φ = L} {ρ = ρ⁻U} _>′_ (λ h → ℚo.<-stable h) shrinkU closedU
    ; disjoint   = disj
    ; located    = loc
    }
