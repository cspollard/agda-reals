{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Suprema of located sets in the Dedekind reals (Bishop–Bridges,
-- Constructive Analysis 2.4.3; Troelstra–van Dalen 5.5.6).
--
-- A set of reals with parameters Γ is a subobject S of Γ × R. If S is
-- inhabited, bounded above and upper located,
--
--   α < β  ⇒  β is an upper bound of S  ∨  ∃ s ∈ S. α < s,
--
-- then it has a supremum (sup): an upper bound v that every z < v is
-- below some element of S (IsSupOf), and so the least upper bound
-- (sup-least). Bishop bisects with countable choice; the Dedekind reals
-- need none: the sup is the value of the cut
--
--   L = { q | ∃ u > q. ∃ s ∈ S. u < s }
--   U = { q | ∃ u < q. ¬ ∃ s ∈ S. u < s }
--
-- (made rounded by the witness u, as in MaxDedekind). U uses ¬, so the
-- subobjects must form a Heyting category (H); a topos is one. Upper
-- locatedness is what makes the cut located. MaxDedekind is the case
-- S = {x, y}, which needs no Heyting structure.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Properties.SupDedekind
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
import Categories.Internal.Formula as Formula
open Formula regular extensive
  using (∙; _▹_; Formula; coherent; heyting; Var; var; ∃ⁿ; _∧ᶠ_; _∈ᶠ_; ¬ᶠ_; ⟦_⟧ᶠ; _⊨_; sound)
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.NumberObjects cartesian pnno
open import Reals.Specification regular extensive pnno
open import Reals.Properties.Density regular extensive pnno using (density)
import Reals.Properties.Dedekind regular extensive pnno as Ded
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Properties.Witness

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open Equivalence using (to; from)

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (R : DedekindReals isRationals)
         (H : HeytingSubobjects) where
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
  -- Located sets

  module _ {Γ} (S : Sub (Γ ×ᶜ C)) where
    -- s ∈ S at the parameters g
    Mem : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ C → Set (ℓ ⊔ e)
    Mem g s = ⟨ g , s ⟩ ⊩ S

    -- some element of S lies above y
    Above : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ C → Set (o ⊔ ℓ ⊔ e)
    Above g y = Locally (λ k → Σ[ s ∈ _ ⇒ C ] (Mem (g ∘ k) s × y ∘ k F.< s))

    UpperBound : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ C → Set (o ⊔ ℓ ⊔ e)
    UpperBound {Δ} g b = ∀ {E} (h : E ⇒ Δ) (s : E ⇒ C) → Mem (g ∘ h) s → s F.≤ b ∘ h

    Inhabited BoundedAbove UpperLocated : Set (o ⊔ ℓ ⊔ e)
    Inhabited    = Locally (λ k → Σ[ s ∈ _ ⇒ C ] Mem k s)
    BoundedAbove = Locally (λ k → Σ[ b ∈ _ ⇒ C ] UpperBound k b)
    UpperLocated = ∀ {Δ} (g : Δ ⇒ Γ) {α β : Δ ⇒ C} → α F.< β →
                   Σ[ c ∈ BinaryCover Δ ] (UpperBound (g ∘ e₁ c) (β ∘ e₁ c) × Above (g ∘ e₂ c) (α ∘ e₂ c))

    record IsSupOf {Δ} (g : Δ ⇒ Γ) (v : Δ ⇒ C) : Set (o ⊔ ℓ ⊔ e) where
      field
        upper  : UpperBound g v
        approx : ∀ {E} (h : E ⇒ Δ) {z : E ⇒ C} → z F.< v ∘ h → Above (g ∘ h) z

    -- Moving along stages and equations

    mem-resp : ∀ {Δ} {g g′ : Δ ⇒ Γ} {s} → g ≈ g′ → Mem g s → Mem g′ s
    mem-resp eq = ⊩-resp-≈ {φ = S} (⟨⟩-cong₂ eq refl)

    mem-stable : ∀ {Δ E} {g : Δ ⇒ Γ} {s} (h : E ⇒ Δ) → Mem g s → Mem (g ∘ h) (s ∘ h)
    mem-stable h m = ⊩-resp-≈ {φ = S} ⟨⟩∘ (⊩-stable {φ = S} h m)

    above-cong : ∀ {Δ} {g g′ : Δ ⇒ Γ} {y y′} → g ≈ g′ → y ≈ y′ → Above g y → Above g′ y′
    above-cong eg ey = mapᴸ λ k (s , m , l) → s , mem-resp (eg ⟩∘⟨refl) m , F.<-resp-≈ (ey ⟩∘⟨refl) refl l

    above-down : ∀ {Δ} {g : Δ ⇒ Γ} {y y′} → y′ F.< y → Above g y → Above g y′
    above-down lt = mapᴸ λ k (s , m , l) → s , m , F.<-trans (F.<-stable k lt) l

    above-local : ∀ {Δ} {g : Δ ⇒ Γ} {y} (c : Cover Δ) → Above (g ∘ cover c) (y ∘ cover c) → Above g y
    above-local {g = g} {y} c a =
      joinᴸ {P = λ k → Σ[ s ∈ _ ⇒ C ] (Mem (g ∘ k) s × y ∘ k F.< s)}
        (c ▸ mapᴸ (λ j (s , m , l) → s , mem-resp assoc m , F.<-resp-≈ assoc refl l) a)

    ub-stable : ∀ {Δ E} {g : Δ ⇒ Γ} {b} (h : E ⇒ Δ) → UpperBound g b → UpperBound (g ∘ h) (b ∘ h)
    ub-stable h ub j s m = OFP.≤-resp-≈ RF refl sym-assoc (ub (h ∘ j) s (mem-resp assoc m))

    ub-mono : ∀ {Δ} {g : Δ ⇒ Γ} {b b′} → b F.≤ b′ → UpperBound g b → UpperBound g b′
    ub-mono {b = b} {b′} (F.mk≤ f) ub h s m =
      F.≤-trans (ub h s m) (F.mk≤ λ j p → f (h ∘ j) (F.<-resp-≈ assoc assoc p))

    -- An upper bound has nothing of S above it.
    ub-not-above : ∀ {Δ E} {g : Δ ⇒ Γ} {b} (k : E ⇒ Δ) → UpperBound g b → Above (g ∘ k) (b ∘ k) → IsInitial E
    ub-not-above k ub (c ▸ (s , m , lt)) = initial-local c
      (F.<-irrefl (F.<-≤-trans (F.<-resp-≈ assoc refl lt) (ub (k ∘ cover c) s (mem-resp assoc m))))

    ------------------------------------------------------------------
    -- The cut

    private
      γ : Var 0
      γ = var 0
      u : Var 1
      u = var 1

      -- ∃ s ∈ S. ⌜u⌝ < s, over (γ, u)
      Aboveᶠ : ∀ {fr} → Formula fr (∙ ▹ Γ ▹ Qᶜ)
      Aboveᶠ = ∃ᶠ[ s ∶ C ] ‵⟨ γ , s ⟩ ∈ᶠ S ∧ᶠ ‵⟨ ‵⌜_⌝ isRationals RF u , s ⟩ ∈ᶠ F.<ₛ

      ⊨Above : ∀ {fr} {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ((tt , g) , q) ⊨ Aboveᶠ {fr} ⇔ Above g ⌜ q ⌝F
      ⊨Above g q = mk⇔ (mapᴸ λ k (s , m , l) → s , m , F.<-resp-≈ sym-assoc refl l)
                       (mapᴸ λ k (s , m , l) → s , m , F.<-resp-≈ assoc refl l)

      NotAbove : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ C → Set (o ⊔ ℓ ⊔ e)
      NotAbove {Δ} g y = ∀ {E} (k : E ⇒ Δ) → Above (g ∘ k) (y ∘ k) → IsInitial E

    opaque
      Lpre Upre : Sub (Γ ×ᶜ Qᶜ)
      Lpre = ⟦ Aboveᶠ {coherent} ⟧ᶠ
      Upre = ⟦ ¬ᶠ_ {H = H} (Aboveᶠ {heyting H}) ⟧ᶠ

      ⊩-Lpre : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Lpre ⇔ Above g ⌜ q ⌝F
      ⊩-Lpre g q = mk⇔ (λ p → to (⊨Above {coherent} g q) (to (sound (Aboveᶠ {coherent}) ((tt , g) , q)) p))
                       (λ a → from (sound (Aboveᶠ {coherent}) ((tt , g) , q)) (from (⊨Above {coherent} g q) a))

      Upre-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → NotAbove g ⌜ q ⌝F → ⟨ g , q ⟩ ⊩ Upre
      Upre-intro g q na = from (sound (¬ᶠ_ {H = H} (Aboveᶠ {heyting H})) ((tt , g) , q)) λ k a →
        na k (above-cong refl sym-assoc (to (⊨Above {heyting H} (g ∘ k) (q ∘ k)) a))

      Upre-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Upre → NotAbove g ⌜ q ⌝F
      Upre-elim g q p k a = to (sound (¬ᶠ_ {H = H} (Aboveᶠ {heyting H})) ((tt , g) , q)) p k
        (from (⊨Above {heyting H} (g ∘ k) (q ∘ k)) (above-cong refl assoc a))

    L U : Sub (Γ ×ᶜ Qᶜ)
    L = W.Witₛ Lpre Qo.<ₛ
    U = W.Witₛ Upre ρ>

    L-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (s : Δ ⇒ C) → Mem g s → ⌜ q ⌝F F.< s → ⟨ g , q ⟩ ⊩ L
    L-intro {Δ} g q s m lt =
      go (to (IsCut.roundedL (cutₓ s) id q) (from (⊩-Lₓ id q) (F.<-resp-≈ refl (⟺ identityʳ) lt)))
      where
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k Qo.< r × ⟨ id ∘ k , r ⟩ ⊩ Lₓ s)) → ⟨ g , q ⟩ ⊩ L
      go (c ▸ (r , q<r , rs)) = ⊩-local⟨⟩ {φ = L} c
        (W.Wit-intro Lpre Qo.<ₛ (g ∘ K) (q ∘ K) r
          (from (⊩-Lpre (g ∘ K) r)
            (pureᴸ (s ∘ K , mem-resp (⟺ identityʳ) (mem-stable K m)
                   , F.<-resp-≈ (⟺ identityʳ) (refl⟩∘⟨ identityˡ) (to (⊩-Lₓ (id ∘ K) r) rs))))
          q<r)
        where
        K = cover c

    L-above : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Above g ⌜ q ⌝F → ⟨ g , q ⟩ ⊩ L
    L-above g q (c ▸ (s , m , lt)) =
      ⊩-local⟨⟩ {φ = L} c (L-intro (g ∘ cover c) (q ∘ cover c) s m (F.<-resp-≈ assoc refl lt))

    L-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L → Above g ⌜ q ⌝F
    L-elim g q h = go (W.Wit-elim Lpre Qo.<ₛ g q h)
      where
      go : Locally (λ k → Σ[ u ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , u ⟩ ⊩ Lpre × ⟨ q ∘ k , u ⟩ ⊩ Qo.<ₛ)) → Above g ⌜ q ⌝F
      go (c ▸ (u , m , q<u)) = above-local c
        (above-down (F.<-resp-≈ sym-assoc refl (hom< q<u)) (to (⊩-Lpre (g ∘ cover c) u) m))

    U-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) (b : Δ ⇒ C) → UpperBound g b → b F.< ⌜ q ⌝F → ⟨ g , q ⟩ ⊩ U
    U-intro g q b ub lt =
      go (to (IsCut.roundedU (cutₓ b) id q) (from (⊩-Uₓ id q) (F.<-resp-≈ (⟺ identityʳ) refl lt)))
      where
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r Qo.< q ∘ k × ⟨ id ∘ k , r ⟩ ⊩ Uₓ b)) → ⟨ g , q ⟩ ⊩ U
      go (c ▸ (r , r<q , rb)) = ⊩-local⟨⟩ {φ = U} c
        (W.Wit-intro Upre ρ> (g ∘ K) (q ∘ K) r (Upre-intro (g ∘ K) r na) (from (⊩-ρ> (q ∘ K) r) r<q))
        where
        K = cover c
        b<r : b ∘ K F.< ⌜ r ⌝F
        b<r = F.<-resp-≈ (refl⟩∘⟨ identityˡ) refl (to (⊩-Uₓ (id ∘ K) r) rb)
        na : NotAbove (g ∘ K) ⌜ r ⌝F
        na k = ub-not-above k (ub-mono (F.<⇒≤ b<r) (ub-stable K ub))

    cut : Inhabited → BoundedAbove → UpperLocated → IsCut isRationals L U
    cut inh bd ul = record
      { inhabitedL = joinᴸ (mapᴸ inL inh)
      ; inhabitedU = joinᴸ (mapᴸ inU bd)
      ; roundedL   = W.Wit-rounded {φ = Lpre} {ρ = Qo.<ₛ} Qo._<_ (λ h → Qo.<-stable h) shrinkL closedL
      ; roundedU   = W.Wit-rounded {φ = Upre} {ρ = ρ>} _>′_ (λ h → Qo.<-stable h) shrinkU closedU
      ; disjoint   = disj
      ; located    = loc
      }
      where
      inL : ∀ {Δ} (k : Δ ⇒ Γ) → Σ[ s ∈ Δ ⇒ C ] Mem k s →
            Locally (λ j → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k ∘ j , q ⟩ ⊩ L)
      inL k (s , m) = mapᴸ (λ j (q , ql) → q , L-intro (k ∘ j) q (s ∘ j) (mem-stable j m) (to (⊩-Lₓ j q) ql))
                           (IsCut.inhabitedL (cutₓ s))

      inU : ∀ {Δ} (k : Δ ⇒ Γ) → Σ[ b ∈ Δ ⇒ C ] UpperBound k b →
            Locally (λ j → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k ∘ j , q ⟩ ⊩ U)
      inU k (b , ub) = mapᴸ (λ j (q , qu) → q , U-intro (k ∘ j) q (b ∘ j) (ub-stable j ub) (to (⊩-Uₓ j q) qu))
                            (IsCut.inhabitedU (cutₓ b))

      shrinkL : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Lpre → ⟨ q , u ⟩ ⊩ Qo.<ₛ →
                Σ[ r ∈ D ⇒ Qᶜ ] (q Qo.< r × ⟨ r , u ⟩ ⊩ Qo.<ₛ)
      shrinkL g _ ρu = OFP.dense Qo ρu

      closedL : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Lpre → ⟨ r , u ⟩ ⊩ Qo.<ₛ → q Qo.< r →
                ⟨ q , u ⟩ ⊩ Qo.<ₛ
      closedL g _ ρr q<r = Qo.<-trans q<r ρr

      shrinkU : ∀ {D} (g : D ⇒ Γ) {q u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Upre → ⟨ q , u ⟩ ⊩ ρ> →
                Σ[ r ∈ D ⇒ Qᶜ ] (q >′ r × ⟨ r , u ⟩ ⊩ ρ>)
      shrinkU g {q} {u} _ ρu =
        let (m , u<m , m<q) = OFP.dense Qo (to (⊩-ρ> q u) ρu) in m , m<q , from (⊩-ρ> m u) u<m

      closedU : ∀ {D} (g : D ⇒ Γ) {q r u : D ⇒ Qᶜ} → ⟨ g , u ⟩ ⊩ Upre → ⟨ r , u ⟩ ⊩ ρ> → q >′ r →
                ⟨ q , u ⟩ ⊩ ρ>
      closedU g {q} {r} {u} _ ρr r<q = from (⊩-ρ> q u) (Qo.<-trans (to (⊩-ρ> r u) ρr) r<q)

      disj : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L → ⟨ g , q ⟩ ⊩ U → IsInitial Δ
      disj g q l uq = go (W.Wit-elim Upre ρ> g q uq)
        where
        go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ Upre × ⟨ q ∘ k , r ⟩ ⊩ ρ>)) → IsInitial _
        go (c ▸ (r , nr , ρr)) = initial-local c
          (Upre-elim (g ∘ K) r nr id (above-cong (⟺ identityʳ) (⟺ identityʳ)
            (above-down (hom< (to (⊩-ρ> (q ∘ K) r) ρr))
              (L-elim (g ∘ K) (q ∘ K) (⊩-resp-≈ {φ = L} ⟨⟩∘ (⊩-stable {φ = L} K l))))))
          where
          K = cover c

      loc : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q Qo.< r →
            Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ L × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ U)
      loc {Δ} g {q} {r} q<r = go (OFP.dense Qo q<r)
        where
        go : Σ[ m ∈ Δ ⇒ Qᶜ ] (q Qo.< m × m Qo.< r) →
             Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ L × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ U)
        go (m , q<m , m<r) = W.Loc-out L U (go′ (ul g (hom< q<m)))
          where
          go′ : Σ[ b ∈ BinaryCover Δ ] (UpperBound (g ∘ e₁ b) (⌜ m ⌝F ∘ e₁ b) × Above (g ∘ e₂ b) (⌜ q ⌝F ∘ e₂ b)) →
                W.Loc L U g q r
          go′ (b , ub , ab) = W.Loc-glue L U b
            (W.Loc-inr L U (U-intro (g ∘ e₁ b) (r ∘ e₁ b) (⌜ m ⌝F ∘ e₁ b) ub
              (F.<-resp-≈ refl assoc (F.<-stable (e₁ b) (hom< m<r)))))
            (W.Loc-inl L U (L-above (g ∘ e₂ b) (q ∘ e₂ b) (above-cong refl assoc ab)))

    -- A supremum is the least upper bound.
    sup-least : ∀ {Δ} {g : Δ ⇒ Γ} {v b : Δ ⇒ C} → IsSupOf g v → UpperBound g b → v F.≤ b
    sup-least sv ub = F.mk≤ λ j lt → ub-not-above j ub (IsSupOf.approx sv j lt)

  ----------------------------------------------------------------------
  -- A value of the cut is a supremum

  private
    ⊩-⁂ : ∀ {Γ Γ′ Δ} {φ : Sub (Γ ×ᶜ Qᶜ)} (k : Γ′ ⇒ Γ) (g : Δ ⇒ Γ′) (q : Δ ⇒ Qᶜ) →
          ⟨ g , q ⟩ ⊩ (k ⁂ id) ^* φ ⇔ ⟨ k ∘ g , q ⟩ ⊩ φ
    ⊩-⁂ {φ = φ} k g q = mk⇔ (λ p → ⊩-resp-≈ {φ = φ} eq (to (⊩-^* _ {φ}) p))
                             (λ p → from (⊩-^* _ {φ}) (⊩-resp-≈ {φ = φ} (⟺ eq) p))
      where
      eq : (k ⁂ id) ∘ ⟨ g , q ⟩ ≈ ⟨ k ∘ g , q ⟩
      eq = ⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ

  value-sup : ∀ {Γ Γ′} (S : Sub (Γ ×ᶜ C)) (inh : Inhabited S) (bd : BoundedAbove S) (ul : UpperLocated S)
              (k : Γ′ ⇒ Γ) (v : Γ′ ⇒ C) →
              IsCutValue isRationals RF ((k ⁂ id) ^* L S) ((k ⁂ id) ^* U S) v → IsSupOf S k v
  value-sup {Γ} {Γ′} S inh bd ul k v cv = record { upper = up ; approx = ap }
    where
    lowerᵛ : ∀ {D} (h : D ⇒ Γ′) (q : D ⇒ Qᶜ) → ⌜ q ⌝F F.< v ∘ h → ⟨ k ∘ h , q ⟩ ⊩ L S
    lowerᵛ h q p = to (⊩-⁂ {φ = L S} k h q) (from (IsCutValue.lower cv h q) p)

    upperᵛ : ∀ {D} (h : D ⇒ Γ′) (q : D ⇒ Qᶜ) → v ∘ h F.< ⌜ q ⌝F → ⟨ k ∘ h , q ⟩ ⊩ U S
    upperᵛ h q p = to (⊩-⁂ {φ = U S} k h q) (from (IsCutValue.upper cv h q) p)

    up : UpperBound S k v
    up h s m = F.mk≤ λ j lt → go j (density isRationals RF arch lt)
      where
      go : ∀ {D} (j : D ⇒ _) →
           Locally (λ i → Σ[ q ∈ _ ⇒ Qᶜ ] (((v ∘ h) ∘ j) ∘ i F.< ⌜ q ⌝F × ⌜ q ⌝F F.< (s ∘ j) ∘ i)) →
           IsInitial D
      go j (c ▸ (q , vq , qs)) = initial-local c
        (IsCut.disjoint (cut S inh bd ul) (k ∘ ((h ∘ j) ∘ K)) q
          (L-intro S (k ∘ ((h ∘ j) ∘ K)) q ((s ∘ j) ∘ K) (mem-resp S r3 (mem-stable S K (mem-stable S j m))) qs)
          (upperᵛ ((h ∘ j) ∘ K) q (F.<-resp-≈ r3 refl vq)))
        where
        K = cover c

    ap : ∀ {E} (h : E ⇒ Γ′) {z : E ⇒ C} → z F.< v ∘ h → Above S (k ∘ h) z
    ap h {z} lt = go (density isRationals RF arch lt)
      where
      go : Locally (λ i → Σ[ q ∈ _ ⇒ Qᶜ ] (z ∘ i F.< ⌜ q ⌝F × ⌜ q ⌝F F.< (v ∘ h) ∘ i)) → Above S (k ∘ h) z
      go (c ▸ (q , zq , qv)) = above-local S c
        (above-cong S sym-assoc refl
          (above-down S zq (L-elim S (k ∘ (h ∘ K)) q (lowerᵛ (h ∘ K) q (F.<-resp-≈ refl assoc qv)))))
        where
        K = cover c

  ----------------------------------------------------------------------
  -- The supremum

  -- An inhabited, bounded above, upper located set has a supremum.
  sup : ∀ {Γ} (S : Sub (Γ ×ᶜ C)) → Inhabited S → BoundedAbove S → UpperLocated S →
        Locally (λ k → Σ[ v ∈ _ ⇒ C ] IsSupOf S k v)
  sup S inh bd ul = mapᴸ (λ k (v , cv) → v , value-sup S inh bd ul k v cv)
    (IsDedekindComplete.value R.isDedekindComplete (L S) (U S) (cut S inh bd ul))
