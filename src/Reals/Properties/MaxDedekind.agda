{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The Dedekind reals have binary maxima (Troelstra–van Dalen 5.5.6;
-- HoTT book Def. 11.2.7).
--
-- For x, y the cut of max x y is
--
--   L = { q | ∃ u > q. u < x ∨ u < y }     U = { q | ∃ u < q. x < u ∧ y < u }
--
-- (L_x ∪ L_y and U_x ∩ U_y, made rounded by the witness u; see
-- Witness.agda). Its value v satisfies v < z ⇔ x < z ∧ y < z, which
-- determines it (Lattice.maxOf-unique) and makes it a maximum
-- (Lattice.mkIsMax); so the local values descend to max : R × R ⇒ R.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.MaxDedekind
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.OrderedField.Bounds regular extensive as Bounds
import Categories.Object.OrderedField.Lattice regular extensive as Lattice
open import Categories.Object.NumberObjects cartesian pnno
open import Reals.Specification regular extensive pnno
open import Reals.Properties.Density regular extensive pnno using (density)
open import Reals.Properties.Images regular extensive pnno using (<-local)
import Reals.Properties.Dedekind regular extensive pnno as Ded
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Properties.Witness
import Reals.Properties.Cuts

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂; _⁂_; ⁂∘⟨⟩; g-η) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (R : DedekindReals isRationals) where
  private
    module R = DedekindReals R
    RF = R.orderedField
    arch = R.isArchimedean
    module F = OrderedField RF
    module ℚ = CommutativeRing ℚ
    Qᶜ = ℚ.Carrier
    C = F.Carrier
    Qo = Ordered.orderedField isRationals
    module Qo = OrderedField Qo
    module W = Reals.Properties.Witness regular extensive pnno isRationals
    module Cuts = Reals.Properties.Cuts regular extensive pnno isRationals
    open Lattice RF using (Max; IsMaxOf; maxOf-resp; maxOf-stable; maxOf-unique; maxOf-local; maxOf⇒IsMax)

    ⌜_⌝F : ∀ {Δ} → Δ ⇒ Qᶜ → Δ ⇒ C
    ⌜ q ⌝F = ⌜_⌝ isRationals RF q

    hom< : ∀ {Δ} {q r : Δ ⇒ Qᶜ} → q Qo.< r → ⌜ q ⌝F F.< ⌜ r ⌝F
    hom< = Ordered.hom-< isRationals RF (embed isRationals RF)

    Lₓ Uₓ : ∀ {Γ} → Γ ⇒ C → Sub (Γ ×ᶜ Qᶜ)
    Lₓ = Ded.Lₓ isRationals R RF arch
    Uₓ = Ded.Uₓ isRationals R RF arch

    ⊩-Lₓ : ∀ {Γ Δ} {x : Γ ⇒ C} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lₓ x ⇔ ⌜ q ⌝F F.< x ∘ g
    ⊩-Lₓ = Ded.⊩-Lₓ isRationals R RF arch

    ⊩-Uₓ : ∀ {Γ Δ} {x : Γ ⇒ C} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Uₓ x ⇔ x ∘ g F.< ⌜ q ⌝F
    ⊩-Uₓ = Ded.⊩-Uₓ isRationals R RF arch

    cutₓ : ∀ {Γ} (x : Γ ⇒ C) → IsCut isRationals (Lₓ x) (Uₓ x)
    cutₓ = Ded.cutₓ isRationals R RF arch

    -- ρ>(q, u) ⇔ u < q
    ρ> : Sub (Qᶜ ×ᶜ Qᶜ)
    ρ> = ⟨ π₂ , π₁ ⟩ ^* Qo.<ₛ

    ⊩-ρ> : ∀ {Δ} (q u : Δ ⇒ Qᶜ) → ⟨ q , u ⟩ ⊩ ρ> ⇔ u Qo.< q
    ⊩-ρ> q u = mk⇔ (λ m → ⊩-resp-≈ {φ = Qo.<ₛ} eq (to (⊩-^* ⟨ π₂ , π₁ ⟩ {Qo.<ₛ}) m))
                   (λ m → from (⊩-^* ⟨ π₂ , π₁ ⟩ {Qo.<ₛ}) (⊩-resp-≈ {φ = Qo.<ₛ} (⟺ eq) m))
      where
      eq : ⟨ π₂ , π₁ ⟩ ∘ ⟨ q , u ⟩ ≈ ⟨ u , q ⟩
      eq = ⟨⟩∘ ○ ⟨⟩-cong₂ project₂ project₁

    _>′_ : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
    a >′ b = b Qo.< a

    r3 : ∀ {A B D E X} {f : A ⇒ X} {g : B ⇒ A} {h : D ⇒ B} {k : E ⇒ D} →
         ((f ∘ g) ∘ h) ∘ k ≈ f ∘ ((g ∘ h) ∘ k)
    r3 = assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)

  ----------------------------------------------------------------------
  -- The cut of max x y

  module _ {Γ} (x y : Γ ⇒ C) where
    Lmax Umax : Sub (Γ ×ᶜ Qᶜ)
    Lmax = W.Witₛ (Lₓ x ∨ₛ Lₓ y) Qo.<ₛ
    Umax = W.Witₛ (Uₓ x ∧ₛ Uₓ y) ρ>

    private
      Lxy = Lₓ x ∨ₛ Lₓ y
      Uxy = Uₓ x ∧ₛ Uₓ y

    -- Introduction and elimination

    L-introˡ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⌜ q ⌝F F.< x ∘ g → ⟨ g , q ⟩ ⊩ Lmax
    L-introˡ g q p = go (to (IsCut.roundedL (cutₓ x) g q) (from (⊩-Lₓ g q) p))
      where
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k Qo.< r × ⟨ g ∘ k , r ⟩ ⊩ Lₓ x)) → ⟨ g , q ⟩ ⊩ Lmax
      go (c ▸ (r , q<r , rx)) = ⊩-local⟨⟩ {φ = Lmax} c
        (W.Wit-intro Lxy Qo.<ₛ (g ∘ cover c) (q ∘ cover c) r (⊩-∨₁ {φ = Lₓ x} {Lₓ y} rx) q<r)

    L-introʳ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⌜ q ⌝F F.< y ∘ g → ⟨ g , q ⟩ ⊩ Lmax
    L-introʳ g q p = go (to (IsCut.roundedL (cutₓ y) g q) (from (⊩-Lₓ g q) p))
      where
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k Qo.< r × ⟨ g ∘ k , r ⟩ ⊩ Lₓ y)) → ⟨ g , q ⟩ ⊩ Lmax
      go (c ▸ (r , q<r , ry)) = ⊩-local⟨⟩ {φ = Lmax} c
        (W.Wit-intro Lxy Qo.<ₛ (g ∘ cover c) (q ∘ cover c) r (⊩-∨₂ {φ = Lₓ x} {Lₓ y} ry) q<r)

    L-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lmax → ⟨ g , q ⟩ ⊩ Lxy
    L-elim {Δ} g q h = go (W.Wit-elim Lxy Qo.<ₛ g q h)
      where
      go : Locally (λ k → Σ[ u ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , u ⟩ ⊩ Lxy × ⟨ q ∘ k , u ⟩ ⊩ Qo.<ₛ)) →
           ⟨ g , q ⟩ ⊩ Lxy
      go (c ▸ (u , m , q<u)) =
        ⊩-local⟨⟩ {φ = Lxy} c (go′ (to (⊩-∨ {a = ⟨ g ∘ cover c , u ⟩} {Lₓ x} {Lₓ y}) m))
        where
        G = g ∘ cover c
        Q′ = q ∘ cover c
        go′ : Σ[ b ∈ BinaryCover _ ] (⟨ G , u ⟩ ∘ e₁ b ⊩ Lₓ x × ⟨ G , u ⟩ ∘ e₂ b ⊩ Lₓ y) →
              ⟨ G , Q′ ⟩ ⊩ Lxy
        go′ (b , l , r) = glue⟨⟩ {φ = Lxy} b
          (⊩-∨₁ {φ = Lₓ x} {Lₓ y}
            (Cuts.L-down (cutₓ x) (G ∘ e₁ b) (⊩-resp-≈ {φ = Lₓ x} ⟨⟩∘ l) (Qo.<-stable (e₁ b) q<u)))
          (⊩-∨₂ {φ = Lₓ x} {Lₓ y}
            (Cuts.L-down (cutₓ y) (G ∘ e₂ b) (⊩-resp-≈ {φ = Lₓ y} ⟨⟩∘ r) (Qo.<-stable (e₂ b) q<u)))

    U-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → x ∘ g F.< ⌜ q ⌝F → y ∘ g F.< ⌜ q ⌝F → ⟨ g , q ⟩ ⊩ Umax
    U-intro {Δ} g q a b = go₀ (Bounds.above₂ RF a b)
      where
      go₀ : Σ[ s ∈ Δ ⇒ C ] (x ∘ g F.< s × y ∘ g F.< s × s F.< ⌜ q ⌝F) → ⟨ g , q ⟩ ⊩ Umax
      go₀ (s , xs , ys , sq) =
        go (to (IsCut.roundedU (cutₓ s) id q) (from (⊩-Uₓ id q) (F.<-resp-≈ (⟺ identityʳ) refl sq)))
        where
        go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r Qo.< q ∘ k × ⟨ id ∘ k , r ⟩ ⊩ Uₓ s)) → ⟨ g , q ⟩ ⊩ Umax
        go (c ▸ (r , r<q , rs)) = ⊩-local⟨⟩ {φ = Umax} c
          (W.Wit-intro Uxy ρ> (g ∘ K) (q ∘ K) r
            (from (⊩-∧ {a = ⟨ g ∘ K , r ⟩} {Uₓ x} {Uₓ y})
              ( from (⊩-Uₓ (g ∘ K) r) (F.<-resp-≈ assoc refl (F.<-trans (F.<-stable K xs) s<r))
              , from (⊩-Uₓ (g ∘ K) r) (F.<-resp-≈ assoc refl (F.<-trans (F.<-stable K ys) s<r))))
            (from (⊩-ρ> (q ∘ K) r) r<q))
          where
          K = cover c
          s<r : s ∘ K F.< ⌜ r ⌝F
          s<r = F.<-resp-≈ (refl⟩∘⟨ identityˡ) refl (to (⊩-Uₓ (id ∘ K) r) rs)

    U-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Umax →
             x ∘ g F.< ⌜ q ⌝F × y ∘ g F.< ⌜ q ⌝F
    U-elim {Δ} g q h = go (W.Wit-elim Uxy ρ> g q h)
      where
      go : Locally (λ k → Σ[ u ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , u ⟩ ⊩ Uxy × ⟨ q ∘ k , u ⟩ ⊩ ρ>)) →
           x ∘ g F.< ⌜ q ⌝F × y ∘ g F.< ⌜ q ⌝F
      go (c ▸ (u , m , ρu)) =
          <-local RF c (F.<-resp-≈ sym-assoc sym-assoc (F.<-trans (to (⊩-Uₓ (g ∘ K) u) (proj₁ both)) u<q))
        , <-local RF c (F.<-resp-≈ sym-assoc sym-assoc (F.<-trans (to (⊩-Uₓ (g ∘ K) u) (proj₂ both)) u<q))
        where
        K = cover c
        both = to (⊩-∧ {a = ⟨ g ∘ K , u ⟩} {Uₓ x} {Uₓ y}) m
        u<q : ⌜ u ⌝F F.< ⌜ q ∘ K ⌝F
        u<q = hom< (to (⊩-ρ> (q ∘ K) u) ρu)

    -- The cut

    private
      S∃ : Sub Γ
      S∃ = ∃ₛ π₁ Umax

      ex : ∀ {Δ} (k : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ k , q ⟩ ⊩ Umax → k ⊩ S∃
      ex k q m = ⊩-∃-introᴸ π₁ {Umax} (pureᴸ (⟨ k , q ⟩ , (project₁ ○ ⟺ identityʳ) , m))

      -- a common rational upper bound, from one for each
      both : ∀ {Δ} (k : Δ ⇒ Γ) (q₁ q₂ : Δ ⇒ Qᶜ) → x ∘ k F.< ⌜ q₁ ⌝F → y ∘ k F.< ⌜ q₂ ⌝F → k ⊩ S∃
      both {Δ} k q₁ q₂ a b = go (F.<-cotrans (hom< (OFP.<+1 Qo q₁)) ⌜ q₂ ⌝F)
        where
        q₁′ : Δ ⇒ Qᶜ
        q₁′ = q₁ Qo.+ Qo.1#
        go : Σ[ c ∈ BinaryCover Δ ] (⌜ q₁ ⌝F ∘ e₁ c F.< ⌜ q₂ ⌝F ∘ e₁ c × ⌜ q₂ ⌝F ∘ e₂ c F.< ⌜ q₁′ ⌝F ∘ e₂ c) →
             k ⊩ S∃
        go (c , l , r) = ⊩-glue {a = k} {φ = S∃} c
          (ex (k ∘ e₁ c) (q₂ ∘ e₁ c) (U-intro (k ∘ e₁ c) (q₂ ∘ e₁ c)
            (F.<-resp-≈ assoc assoc (F.<-trans (F.<-stable (e₁ c) a) l))
            (F.<-resp-≈ assoc assoc (F.<-stable (e₁ c) b))))
          (ex (k ∘ e₂ c) (q₁′ ∘ e₂ c) (U-intro (k ∘ e₂ c) (q₁′ ∘ e₂ c)
            (F.<-resp-≈ assoc assoc (F.<-stable (e₂ c) (F.<-trans a (hom< (OFP.<+1 Qo q₁)))))
            (F.<-resp-≈ assoc assoc (F.<-trans (F.<-stable (e₂ c) b) r))))

      inhU : id ⊩ S∃
      inhU = go₁ (IsCut.inhabitedU (cutₓ x))
        where
        go₁ : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ Uₓ x) → id ⊩ S∃
        go₁ (c₁ ▸ (q₁ , m₁)) =
          ⊩-local {a = id} {φ = S∃} c₁ (⊩-resp-≈ {φ = S∃} (⟺ identityˡ) (go₂ (IsCut.inhabitedU (cutₓ (y ∘ C₁)))))
          where
          C₁ = cover c₁
          go₂ : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ Uₓ (y ∘ C₁)) → C₁ ⊩ S∃
          go₂ (c₂ ▸ (q₂ , m₂)) = ⊩-local {a = C₁} {φ = S∃} c₂
            (both (C₁ ∘ C₂) (q₁ ∘ C₂) q₂
              (F.<-resp-≈ assoc assoc (F.<-stable C₂ (to (⊩-Uₓ C₁ q₁) m₁)))
              (F.<-resp-≈ assoc refl (to (⊩-Uₓ C₂ q₂) m₂)))
            where
            C₂ = cover c₂

    cut : IsCut isRationals Lmax Umax
    cut = record
      { inhabitedL = mapᴸ (λ k (q , m) → q , L-introˡ k q (F.<-resp-≈ refl refl (to (⊩-Lₓ k q) m)))
                          (IsCut.inhabitedL (cutₓ x))
      ; inhabitedU = mapᴸ (λ k (b , eq , m) → π₂ ∘ b , ⊩-resp-≈ {φ = Umax} (eqb eq) m)
                          (⊩-∃-elim π₁ {Umax} inhU)
      ; roundedL   = W.Wit-rounded {φ = Lxy} {ρ = Qo.<ₛ} Qo._<_ (λ h → Qo.<-stable h) shrinkL closedL
      ; roundedU   = W.Wit-rounded {φ = Uxy} {ρ = ρ>} _>′_ (λ h → Qo.<-stable h) shrinkU closedU
      ; disjoint   = disj
      ; located    = loc
      }
      where
      eqb : ∀ {Δ} {k : Δ ⇒ Γ} {b : Δ ⇒ Γ ×ᶜ Qᶜ} → π₁ ∘ b ≈ id ∘ k → b ≈ ⟨ k , π₂ ∘ b ⟩
      eqb eq = ⟺ (⟨⟩-cong₂ (⟺ identityˡ ○ ⟺ eq) refl ○ g-η)

      shrinkL : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Lxy → ⟨ q , u ⟩ ⊩ Qo.<ₛ →
                Σ[ r ∈ D ⇒ Qᶜ ] (q Qo.< r × ⟨ r , u ⟩ ⊩ Qo.<ₛ)
      shrinkL g _ ρu = OFP.dense Qo ρu

      closedL : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Lxy → ⟨ r , u ⟩ ⊩ Qo.<ₛ → q Qo.< r →
                ⟨ q , u ⟩ ⊩ Qo.<ₛ
      closedL g _ ρr q<r = Qo.<-trans q<r ρr

      shrinkU : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Uxy → ⟨ q , u ⟩ ⊩ ρ> →
                Σ[ r ∈ D ⇒ Qᶜ ] (q >′ r × ⟨ r , u ⟩ ⊩ ρ>)
      shrinkU g {q} {u} _ ρu =
        let (m , u<m , m<q) = OFP.dense Qo (to (⊩-ρ> q u) ρu) in m , m<q , from (⊩-ρ> m u) u<m

      closedU : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Uxy → ⟨ r , u ⟩ ⊩ ρ> → q >′ r →
                ⟨ q , u ⟩ ⊩ ρ>
      closedU g {q} {r} {u} _ ρr r<q = from (⊩-ρ> q u) (Qo.<-trans (to (⊩-ρ> r u) ρr) r<q)

      disj : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lmax → ⟨ g , q ⟩ ⊩ Umax → IsInitial Δ
      disj g q l u = go (to (⊩-∨ {a = ⟨ g , q ⟩} {Lₓ x} {Lₓ y}) (L-elim g q l))
        where
        ux = proj₁ (U-elim g q u)
        uy = proj₂ (U-elim g q u)
        go : Σ[ b ∈ BinaryCover _ ] (⟨ g , q ⟩ ∘ e₁ b ⊩ Lₓ x × ⟨ g , q ⟩ ∘ e₂ b ⊩ Lₓ y) → IsInitial _
        go (b , l₁ , l₂) = initial-glue b
          (F.<-asym (to (⊩-Lₓ (g ∘ e₁ b) (q ∘ e₁ b)) (⊩-resp-≈ {φ = Lₓ x} ⟨⟩∘ l₁))
                    (F.<-resp-≈ assoc assoc (F.<-stable (e₁ b) ux)))
          (F.<-asym (to (⊩-Lₓ (g ∘ e₂ b) (q ∘ e₂ b)) (⊩-resp-≈ {φ = Lₓ y} ⟨⟩∘ l₂))
                    (F.<-resp-≈ assoc assoc (F.<-stable (e₂ b) uy)))

      loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q Qo.< r →
            Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ Lmax × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ Umax)
      loc {Δ} g {q} {r} q<r = W.Loc-out Lmax Umax (go (F.<-cotrans (hom< q<r) (x ∘ g)))
        where
        go : Σ[ b ∈ BinaryCover Δ ] (⌜ q ⌝F ∘ e₁ b F.< (x ∘ g) ∘ e₁ b × (x ∘ g) ∘ e₂ b F.< ⌜ r ⌝F ∘ e₂ b) →
             W.Loc Lmax Umax g q r
        go (b , l , u) = W.Loc-glue Lmax Umax b
          (W.Loc-inl Lmax Umax (L-introˡ (g ∘ e₁ b) (q ∘ e₁ b) (F.<-resp-≈ assoc assoc l)))
          (go′ (F.<-cotrans (F.<-stable B (hom< q<r)) ((y ∘ g) ∘ B)))
          where
          B = e₂ b
          go′ : Σ[ b′ ∈ BinaryCover _ ] ((⌜ q ⌝F ∘ B) ∘ e₁ b′ F.< ((y ∘ g) ∘ B) ∘ e₁ b′ ×
                                         ((y ∘ g) ∘ B) ∘ e₂ b′ F.< (⌜ r ⌝F ∘ B) ∘ e₂ b′) →
                W.Loc Lmax Umax (g ∘ B) (q ∘ B) (r ∘ B)
          go′ (b′ , l′ , u′) = W.Loc-glue Lmax Umax b′
            (W.Loc-inl Lmax Umax (L-introʳ ((g ∘ B) ∘ e₁ b′) ((q ∘ B) ∘ e₁ b′) (F.<-resp-≈ r3 r3 l′)))
            (W.Loc-inr Lmax Umax (U-intro ((g ∘ B) ∘ e₂ b′) ((r ∘ B) ∘ e₂ b′)
              (F.<-resp-≈ r3 r3 (F.<-stable (e₂ b′) u)) (F.<-resp-≈ r3 r3 u′)))

  ----------------------------------------------------------------------
  -- A value of the cut is a maximum

  private
    ⊩-⁂ : ∀ {Γ Γ′ Δ} {φ : Sub (Γ ×ᶜ Qᶜ)} (k : Γ′ ⇒ Γ) (g : Δ ⇒ Γ′) (q : Δ ⇒ Qᶜ) →
          ⟨ g , q ⟩ ⊩ (k ⁂ id) ^* φ ⇔ ⟨ k ∘ g , q ⟩ ⊩ φ
    ⊩-⁂ {φ = φ} k g q = mk⇔ (λ p → ⊩-resp-≈ {φ = φ} eq (to (⊩-^* _ {φ}) p))
                             (λ p → from (⊩-^* _ {φ}) (⊩-resp-≈ {φ = φ} (⟺ eq) p))
      where
      eq : (k ⁂ id) ∘ ⟨ g , q ⟩ ≈ ⟨ k ∘ g , q ⟩
      eq = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

  value-max : ∀ {Γ Γ′} (x y : Γ ⇒ C) (k : Γ′ ⇒ Γ) (v : Γ′ ⇒ C) →
              IsCutValue isRationals RF ((k ⁂ id) ^* Lmax x y) ((k ⁂ id) ^* Umax x y) v →
              IsMaxOf (x ∘ k) (y ∘ k) v
  value-max {Γ} {Γ′} x y k v cv {Δ} g z = mk⇔ fwd bwd
    where
    up : ∀ {D} (h : D ⇒ Γ′) (q : D ⇒ Qᶜ) → v ∘ h F.< ⌜ q ⌝F ⇔ ⟨ k ∘ h , q ⟩ ⊩ Umax x y
    up h q = mk⇔ (λ p → to (⊩-⁂ {φ = Umax x y} k h q) (from (IsCutValue.upper cv h q) p))
                 (λ m → to (IsCutValue.upper cv h q) (from (⊩-⁂ {φ = Umax x y} k h q) m))

    fwd : v ∘ g F.< z → (x ∘ k) ∘ g F.< z × (y ∘ k) ∘ g F.< z
    fwd p = go (density isRationals RF arch p)
      where
      go : Locally (λ h → Σ[ q ∈ _ ⇒ Qᶜ ] ((v ∘ g) ∘ h F.< ⌜ q ⌝F × ⌜ q ⌝F F.< z ∘ h)) →
           (x ∘ k) ∘ g F.< z × (y ∘ k) ∘ g F.< z
      go (c ▸ (q , a , b)) =
          <-local RF c (F.<-resp-≈ (sym-assoc ○ sym-assoc) refl (F.<-trans (proj₁ xy) b))
        , <-local RF c (F.<-resp-≈ (sym-assoc ○ sym-assoc) refl (F.<-trans (proj₂ xy) b))
        where
        K = cover c
        xy = U-elim x y (k ∘ (g ∘ K)) q (to (up (g ∘ K) q) (F.<-resp-≈ assoc refl a))

    bwd : (x ∘ k) ∘ g F.< z × (y ∘ k) ∘ g F.< z → v ∘ g F.< z
    bwd (a , b) = go₀ (Bounds.above₂ RF a b)
      where
      go₀ : Σ[ s ∈ Δ ⇒ C ] ((x ∘ k) ∘ g F.< s × (y ∘ k) ∘ g F.< s × s F.< z) → v ∘ g F.< z
      go₀ (s , xs , ys , s<z) = go (density isRationals RF arch s<z)
        where
        go : Locally (λ h → Σ[ q ∈ _ ⇒ Qᶜ ] (s ∘ h F.< ⌜ q ⌝F × ⌜ q ⌝F F.< z ∘ h)) → v ∘ g F.< z
        go (c ▸ (q , sq , qz)) = <-local RF c (F.<-resp-≈ sym-assoc refl (F.<-trans vq qz))
          where
          K = cover c
          vq : v ∘ (g ∘ K) F.< ⌜ q ⌝F
          vq = from (up (g ∘ K) q) (U-intro x y (k ∘ (g ∘ K)) q
                 (F.<-resp-≈ (assoc ○ assoc) refl (F.<-trans (F.<-stable K xs) sq))
                 (F.<-resp-≈ (assoc ○ assoc) refl (F.<-trans (F.<-stable K ys) sq)))

  ----------------------------------------------------------------------
  -- The maximum

  -- The local values, uniformly in x and y. (Taking the value of the
  -- cut already specialised to π₁, π₂ and then applying value-max
  -- made a conversion check unfold the cut formula: 4–17 min instead
  -- of 14 s; see Logic.md §4.)
  max-at : ∀ {Γ} (x y : Γ ⇒ C) →
           Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (x ∘ k) (y ∘ k) v)
  max-at x y = mapᴸ (λ k (v , cv) → v , value-max x y k v cv)
    (IsDedekindComplete.value R.isDedekindComplete (Lmax x y) (Umax x y) (cut x y))

  private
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

  dedekind-max : Max
  dedekind-max = go (max-at π₁ π₂)
    where
    go : Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsMaxOf (π₁ ∘ k) (π₂ ∘ k) v) → Max
    go (c ▸ (v , M)) = max-from c v M
