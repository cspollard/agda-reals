{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The sum of two cuts (HoTT book §11.2.1):
--
--   L₊ = { q | ∃ r. r ∈ L₁ ∧ q − r ∈ L₂ },   U₊ = { q | ∃ r. r ∈ U₁ ∧ q − r ∈ U₂ }
--
-- is a cut. Locatedness uses Locate: for q < r pick 0 < ε < r − q and
-- a ∈ L₁ with a + ε ∈ U₁; then q − a < r − (a + ε), and locatedness of
-- the second cut there decides q ∈ L₊ or r ∈ U₊.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.Sum
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Data.Unit.Polymorphic.Base using (tt)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Relation.Binary.PropositionalEquality using () renaming (refl to ≡-refl)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField; ‵⟨_,_⟩)
import Categories.Internal.Formula as Formula
open Formula regular extensive using (∙; _▹_; Fm; Var; var; ∃ⁿ; _∧ᶠ_; _∈ᶠ_; ⟦_⟧ᶠ; sound)
open import Categories.Internal.Proof.Named regular extensive
  using ( Lemma; fact; Theorem; suppose; theorem; at-elements; get; find
        ; _>>=_; done; cases; inl; inr; _,,_; fstᵖ; sndᵖ
        ; _⟹_; _∧ⱽ_; _∨ⱽ_; ⊤ⱽ; ⊥ⱽ; _≐ⱽ_; ∃ⱽ)
  renaming (eq to equation)
import Categories.Object.OrderedField.Properties regular extensive as OFP
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
import Categories.Object.Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Categories.Object.Reals.Properties.CutFacts regular extensive pnno isRationals
  using (_[_,_]; module CutFacts)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  Qᶜ = ℚ.Carrier
  Qf = Ordered.orderedField isRationals

  open import Categories.Object.OrderedField.Named regular extensive Qf
    using (_<ⱽ_; <⇒0<-; dense; add-diff)

  variable
    Γ Δ : Obj

  ----------------------------------------------------------------------
  -- Ring facts

  shift : ∀ {D} (a b : D ⇒ Qᶜ) → a ℚ.+ (b ℚ.- a) ≈ b
  shift = OFP.add-diff Qf

  diff : ∀ {D} {r s q : D ⇒ Qᶜ} → r ℚ.+ s ≈ q → q ℚ.- r ≈ s
  diff = OFP.diff-eq Qf

  cancelʳ : ∀ {D} (y x : D ⇒ Qᶜ) → (y ℚ.- x) ℚ.+ x ≈ y
  cancelʳ = OFP.sub-add Qf

------------------------------------------------------------------------
-- The formula "∃ r. r ∈ φ ∧ q − r ∈ ψ" in (γ, q).

module _ {Γ} (φ ψ : Sub (Γ ×ᶜ Qᶜ)) where
  private
    γ : Var 0
    γ = var 0
    q : Var 1
    q = var 1

  Sumᶠ : Fm (∙ ▹ Γ ▹ Qᶜ)
  Sumᶠ = ∃ᶠ[ r ∶ Qᶜ ] ‵⟨ γ , r ⟩ ∈ᶠ φ ∧ᶠ ‵⟨ γ , q ℚ.‵- r ⟩ ∈ᶠ ψ

  opaque
    Sumₛ : Sub (Γ ×ᶜ Qᶜ)
    Sumₛ = ⟦ Sumᶠ ⟧ᶠ

    Sum-intro : ∀ {Δ} (g : Δ ⇒ Γ) (q r : Δ ⇒ Qᶜ) →
                ⟨ g , r ⟩ ⊩ φ → ⟨ g , q ℚ.- r ⟩ ⊩ ψ → ⟨ g , q ⟩ ⊩ Sumₛ
    Sum-intro {Δ} g q r l m = from (sound Sumᶠ ((tt , g) , q)) (pureᴸ (r
      , ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ identityʳ) refl) l
      , ⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ (⟺ identityʳ) (QH.+-congʳ Δ (⟺ identityʳ))) m))

    Sum-elim : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Sumₛ →
               Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ φ × ⟨ g ∘ k , q ∘ k ℚ.- r ⟩ ⊩ ψ))
    Sum-elim g q h = to (sound Sumᶠ ((tt , g) , q)) h

  Sum-intro′ : ∀ {Δ} (g : Δ ⇒ Γ) {q r s : Δ ⇒ Qᶜ} →
               ⟨ g , r ⟩ ⊩ φ → ⟨ g , s ⟩ ⊩ ψ → r ℚ.+ s ≈ q → ⟨ g , q ⟩ ⊩ Sumₛ
  Sum-intro′ g {q} {r} l m eq =
    Sum-intro g q r l (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ refl (⟺ (diff eq))) m)

  -- Sum-elim and Sum-intro′ for the proof language

  split : Lemma
  split = fact (∙ ▹ Γ ▹ Qᶜ)
    (λ p q → Sumₛ [ p , q ] ⟹ ∃[ r ∶ Qᶜ ] (φ [ p , r ] ∧ⱽ ψ [ p , q ℚ.‵- r ])) ≡-refl
    λ p q → Sum-elim p q

  join : Lemma
  join = fact (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
    (λ p r s q → φ [ p , r ] ∧ⱽ (ψ [ p , s ] ∧ⱽ (r ℚ.‵+ s) ≐ⱽ q) ⟹ Sumₛ [ p , q ]) ≡-refl
    λ p r s q (l , m , r+s≈q) → Sum-intro′ p l m r+s≈q

------------------------------------------------------------------------
-- Roundedness, for either direction R of the order: if ψ is closed
-- under R-predecessors and rounded, so is the sum.

module _ {Γ} {φ ψ : Sub (Γ ×ᶜ Qᶜ)}
  (R : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e))
  (R-resp : ∀ {D} {x x′ y y′ : D ⇒ Qᶜ} → x ≈ x′ → y ≈ y′ → R x y → R x′ y′)
  (R-+ : ∀ {D} (z : D ⇒ Qᶜ) {x y : D ⇒ Qᶜ} → R x y → R (z ℚ.+ x) (z ℚ.+ y))
  (R-stable : ∀ {D E} {x y : D ⇒ Qᶜ} (h : E ⇒ D) → R x y → R (x ∘ h) (y ∘ h))
  (rounded : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ ψ →
             Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R (q ∘ k) r × ⟨ g ∘ k , r ⟩ ⊩ ψ)))
  (closed : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → ⟨ g , r ⟩ ⊩ ψ → R q r → ⟨ g , q ⟩ ⊩ ψ)
  where
  private
    Rnd : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Set (o ⊔ ℓ ⊔ e)
    Rnd {Δ} g q = Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (R (q ∘ k) r × ⟨ g ∘ k , r ⟩ ⊩ Sumₛ φ ψ))

    up : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Sumₛ φ ψ → Rnd g q
    up {Δ} g q m = go₁ (Sum-elim φ ψ g q m)
      where
      go₁ : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ φ × ⟨ g ∘ k , q ∘ k ℚ.- r ⟩ ⊩ ψ)) → Rnd g q
      go₁ (c ▸ (r , l₁ , l₂)) = go₂ (rounded (g ∘ cover c) (q ∘ cover c ℚ.- r) l₂)
        where
        C = cover c
        go₂ : Locally (λ k → Σ[ t ∈ _ ⇒ Qᶜ ] (R ((q ∘ C ℚ.- r) ∘ k) t × ⟨ (g ∘ C) ∘ k , t ⟩ ⊩ ψ)) → Rnd g q
        go₂ (d ▸ (t , lt , l₂′)) =
            c ⊙ d ▸ (r ∘ D ℚ.+ t
          , R-resp eq refl (R-+ (r ∘ D) lt)
          , ⊩-resp-≈ {φ = Sumₛ φ ψ} (⟨⟩-cong₂ assoc refl)
              (Sum-intro′ φ ψ ((g ∘ C) ∘ D) (⊩-later {φ = φ} D l₁) l₂′ refl))
          where
          D = cover d
          eq : r ∘ D ℚ.+ (q ∘ C ℚ.- r) ∘ D ≈ q ∘ (C ∘ D)
          eq = QH.+-congˡ _ (ℚ.∘-− (q ∘ C) r D) ○ shift (r ∘ D) ((q ∘ C) ∘ D) ○ assoc

    down : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → Rnd g q → ⟨ g , q ⟩ ⊩ Sumₛ φ ψ
    down {Δ} g q (c ▸ (q′ , lt , m)) =
      ⊩-local {a = ⟨ g , q ⟩} {φ = Sumₛ φ ψ} c
        (⊩-resp-≈ {φ = Sumₛ φ ψ} (⟺ ⟨⟩∘) (go (Sum-elim φ ψ (g ∘ C) q′ m)))
      where
      C = cover c
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ (g ∘ C) ∘ k , r ⟩ ⊩ φ × ⟨ (g ∘ C) ∘ k , q′ ∘ k ℚ.- r ⟩ ⊩ ψ)) →
           ⟨ g ∘ C , q ∘ C ⟩ ⊩ Sumₛ φ ψ
      go (d ▸ (r , l₁ , l₂)) =
        ⊩-local {a = ⟨ g ∘ C , q ∘ C ⟩} {φ = Sumₛ φ ψ} d
          (⊩-resp-≈ {φ = Sumₛ φ ψ} (⟺ ⟨⟩∘)
            (Sum-intro φ ψ ((g ∘ C) ∘ D) ((q ∘ C) ∘ D) r l₁ (closed ((g ∘ C) ∘ D) l₂ lt′)))
        where
        D = cover d
        lt′ : R ((q ∘ C) ∘ D ℚ.- r) (q′ ∘ D ℚ.- r)
        lt′ = R-resp (QH.+-comm _ (ℚ.- r) ((q ∘ C) ∘ D)) (QH.+-comm _ (ℚ.- r) (q′ ∘ D))
                (R-+ (ℚ.- r) (R-stable D lt))

  Sum-rounded : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ Sumₛ φ ψ ⇔ Rnd g q
  Sum-rounded g q = mk⇔ (up g q) (down g q)

------------------------------------------------------------------------
-- Inhabitedness

Sum-inhabited : ∀ {Γ} {φ ψ : Sub (Γ ×ᶜ Qᶜ)} →
                Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ φ) →
                Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ ψ) →
                Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ Sumₛ φ ψ)
Sum-inhabited {φ = φ} {ψ} (c ▸ (r , m₁)) h₂ = go (Cuts.inhabited-at h₂ (cover c))
  where
  go : Locally (λ k → Σ[ s ∈ _ ⇒ Qᶜ ] ⟨ cover c ∘ k , s ⟩ ⊩ ψ) →
       Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ Sumₛ φ ψ)
  go (d ▸ (s , m₂)) =
    c ⊙ d ▸ (r ∘ cover d ℚ.+ s ,
    Sum-intro′ φ ψ (cover c ∘ cover d) (⊩-later {φ = φ} (cover d) m₁) m₂ refl)

------------------------------------------------------------------------
-- The sum of two cuts is a cut.

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where
  private
    module IC₁ = S.IsCut ic₁
    module IC₂ = S.IsCut ic₂

  L₊ U₊ : Sub (Γ ×ᶜ Qᶜ)
  L₊ = Sumₛ L₁ L₂
  U₊ = Sumₛ U₁ U₂

  private
    module C₁ = CutFacts ic₁
    module C₂ = CutFacts ic₂

    -- the two summands of q cannot both increase
    halves : Lemma
    halves = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
      (λ q r r′ → r <ⱽ r′ ∧ⱽ (q ℚ.‵- r) <ⱽ (q ℚ.‵- r′) ⟹ ⊥ⱽ) ≡-refl
      λ q r r′ (r<r′ , s<s′) →
        ℚo.<-irrefl (ℚo.<-resp-≈ (shift r q) (shift r′ q) (OFP.+-mono-<-< Qf r<r′ s<s′))

    disjoint₊ᵖ : Theorem (∙ ▹ Γ ▹ Qᶜ) (λ p q → L₊ [ p , q ] ∧ⱽ U₊ [ p , q ] ⟹ ⊥ⱽ)
    disjoint₊ᵖ = suppose λ p q h → do
      (r , l)  ← find (get (split L₁ L₂) p q (fstᵖ h))
      (r′ , u) ← find (get (split U₁ U₂) p q (sndᵖ h))
      r<r′     ← get C₁.L<U p r r′ (fstᵖ l ,, fstᵖ u)
      s<s′     ← get C₂.L<U p (q ℚ.‵- r) (q ℚ.‵- r′) (sndᵖ l ,, sndᵖ u)
      no       ← get halves q r r′ (r<r′ ,, s<s′)
      done no

    disjoint₊ˡ : Lemma
    disjoint₊ˡ = theorem disjoint₊ᵖ ≡-refl ≡-refl ≡-refl

    disjoint₊ : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L₊ → ⟨ g , q ⟩ ⊩ U₊ → IsInitial Δ
    disjoint₊ g q l u = at-elements disjoint₊ˡ g q (l , u)

    -- if ε < r − q then q − a < (r − ε) − a
    room : Lemma
    room = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
      (λ q r a ε → ε <ⱽ (r ℚ.‵- q) ⟹ (q ℚ.‵- a) <ⱽ ((r ℚ.‵- ε) ℚ.‵- a)) ≡-refl
      λ q r a ε ε<r-q → ℚo.+-mono-< (ℚ.- a) (ℚo.<-resp-≈ (diff refl) refl
        (ℚo.+-mono-< (ℚ.- ε) (ℚo.<-resp-≈ refl (cancelʳ r q) (ℚo.+-mono-< q ε<r-q))))

    -- (a + ε) + ((r − ε) − a) ≈ r
    rest : Lemma
    rest = fact (∙ ▹ Qᶜ ▹ Qᶜ ▹ Qᶜ)
      (λ r a ε → ⊤ⱽ ⟹ ((a ℚ.‵+ ε) ℚ.‵+ ((r ℚ.‵- ε) ℚ.‵- a)) ≐ⱽ r) ≡-refl
      λ r a ε _ → QH.+-congˡ _ (QH.+-comm _ (r ℚ.- ε) (ℚ.- a))
        ○ QH.sym _ (QH.+-assoc _ (a ℚ.+ ε) (ℚ.- a) (r ℚ.- ε))
        ○ QH.+-congʳ _ (diff refl) ○ shift ε r

    located₊ᵖ : Theorem (∙ ▹ Γ ▹ Qᶜ ▹ Qᶜ) (λ p q r → q <ⱽ r ⟹ L₊ [ p , q ] ∨ⱽ U₊ [ p , r ])
    located₊ᵖ = suppose λ p q r q<r → do
      0<r-q      ← get <⇒0<- q r q<r
      (ε , mid)  ← find (get dense ℚ.‵0 (r ℚ.‵- q) 0<r-q)
      (a , near) ← find (get C₁.gap p ε (fstᵖ mid))
      lt         ← get room q r a ε (sndᵖ mid)
      side       ← get C₂.located p (q ℚ.‵- a) ((r ℚ.‵- ε) ℚ.‵- a) lt
      cases side
        (λ low → do
          sum ← get (join L₁ L₂) p a (q ℚ.‵- a) q (fstᵖ near ,, (low ,, equation add-diff a q))
          done (inl sum))
        (λ high → do
          sum ← get (join U₁ U₂) p (a ℚ.‵+ ε) ((r ℚ.‵- ε) ℚ.‵- a) r
                    (sndᵖ near ,, (high ,, equation rest r a ε))
          done (inr sum))

    located₊ˡ : Lemma
    located₊ˡ = theorem located₊ᵖ ≡-refl ≡-refl ≡-refl

    located₊ : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q ℚo.< r →
               Σ[ b ∈ BinaryCover Δ ] (⟨ g ∘ e₁ b , q ∘ e₁ b ⟩ ⊩ L₊ × ⟨ g ∘ e₂ b , r ∘ e₂ b ⟩ ⊩ U₊)
    located₊ g {q} {r} = at-elements located₊ˡ g q r

    _<′_ _>′_ : ∀ {D} → D ⇒ Qᶜ → D ⇒ Qᶜ → Set (ℓ ⊔ e)
    a <′ b = a ℚo.< b
    a >′ b = b ℚo.< a

  IsCut-+ : S.IsCut isRationals L₊ U₊
  IsCut-+ = record
    { inhabitedL = Sum-inhabited IC₁.inhabitedL IC₂.inhabitedL
    ; inhabitedU = Sum-inhabited IC₁.inhabitedU IC₂.inhabitedU
    ; roundedL   = Sum-rounded {φ = L₁} {ψ = L₂} _<′_ ℚo.<-resp-≈ (λ z → OFP.+-monoˡ-< Qf z) (λ h → ℚo.<-stable h)
                     (λ g q → to (IC₂.roundedL g q)) (Cuts.L-down ic₂)
    ; roundedU   = Sum-rounded {φ = U₁} {ψ = U₂} _>′_ (λ ex ey → ℚo.<-resp-≈ ey ex)
                     (λ z → OFP.+-monoˡ-< Qf z) (λ h → ℚo.<-stable h)
                     (λ g q → to (IC₂.roundedU g q)) (λ g u lt → Cuts.U-up ic₂ g u lt)
    ; disjoint   = disjoint₊
    ; located    = located₊
    }

------------------------------------------------------------------------
-- Moving the summands along a map, and commutativity.

module _ {Γ Δ} (h : Δ ⇒ Γ) {φ ψ : Sub (Γ ×ᶜ Qᶜ)} {φ′ ψ′ : Sub (Δ ×ᶜ Qᶜ)}
  (eφ : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ φ)
  (eψ : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ ψ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ ψ)
  where
  private
    fwd : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′ → ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ
    fwd {D} g s m = go (Sum-elim φ′ ψ′ g s m)
      where
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ φ′ × ⟨ g ∘ k , s ∘ k ℚ.- r ⟩ ⊩ ψ′)) →
           ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ
      go (c ▸ (r , l , k)) = ⊩-local {a = ⟨ h ∘ g , s ⟩} {φ = Sumₛ φ ψ} c
        (⊩-resp-≈ {φ = Sumₛ φ ψ} (⟨⟩-cong₂ sym-assoc refl ○ ⟺ ⟨⟩∘)
          (Sum-intro φ ψ (h ∘ (g ∘ cover c)) (s ∘ cover c) r
            (to (eφ (g ∘ cover c) r) l) (to (eψ (g ∘ cover c) (s ∘ cover c ℚ.- r)) k)))

    bwd : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
    bwd {D} g s m = go (Sum-elim φ ψ (h ∘ g) s m)
      where
      go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ (h ∘ g) ∘ k , r ⟩ ⊩ φ × ⟨ (h ∘ g) ∘ k , s ∘ k ℚ.- r ⟩ ⊩ ψ)) →
           ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
      go (c ▸ (r , l , k)) = ⊩-local {a = ⟨ g , s ⟩} {φ = Sumₛ φ′ ψ′} c
        (⊩-resp-≈ {φ = Sumₛ φ′ ψ′} (⟺ ⟨⟩∘)
          (Sum-intro φ′ ψ′ (g ∘ cover c) (s ∘ cover c) r
            (from (eφ (g ∘ cover c) r) (⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ assoc refl) l))
            (from (eψ (g ∘ cover c) (s ∘ cover c ℚ.- r)) (⊩-resp-≈ {φ = ψ} (⟨⟩-cong₂ assoc refl) k))))

  Sum-shift : ∀ {D} (g : D ⇒ Δ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′ ⇔ ⟨ h ∘ g , s ⟩ ⊩ Sumₛ φ ψ
  Sum-shift g s = mk⇔ (fwd g s) (bwd g s)

Sum-comm : ∀ {Γ} (φ ψ : Sub (Γ ×ᶜ Qᶜ)) {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
           ⟨ g , q ⟩ ⊩ Sumₛ φ ψ → ⟨ g , q ⟩ ⊩ Sumₛ ψ φ
Sum-comm φ ψ {Δ} g q m = go (Sum-elim φ ψ g q m)
  where
  go : Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (⟨ g ∘ k , r ⟩ ⊩ φ × ⟨ g ∘ k , q ∘ k ℚ.- r ⟩ ⊩ ψ)) →
       ⟨ g , q ⟩ ⊩ Sumₛ ψ φ
  go (c ▸ (r , l , k)) = ⊩-local {a = ⟨ g , q ⟩} {φ = Sumₛ ψ φ} c
    (⊩-resp-≈ {φ = Sumₛ ψ φ} (⟺ ⟨⟩∘)
      (Sum-intro′ ψ φ (g ∘ cover c) k l (cancelʳ (q ∘ cover c) r)))

Sum-cong : ∀ {Γ} {φ ψ φ′ ψ′ : Sub (Γ ×ᶜ Qᶜ)} →
           (∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ φ ⇔ ⟨ g , s ⟩ ⊩ φ′) →
           (∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ ψ ⇔ ⟨ g , s ⟩ ⊩ ψ′) →
           ∀ {D} (g : D ⇒ Γ) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ ψ ⇔ ⟨ g , s ⟩ ⊩ Sumₛ φ′ ψ′
Sum-cong {φ = φ} {ψ} {φ′} {ψ′} eφ eψ g s =
  mk⇔ (λ m → ⊩-resp-≈ {φ = Sumₛ φ′ ψ′} (⟨⟩-cong₂ identityˡ refl) (to (sh g s) m))
      (λ m → from (sh g s) (⊩-resp-≈ {φ = Sumₛ φ′ ψ′} (⟨⟩-cong₂ (⟺ identityˡ) refl) m))
  where
  idl : ∀ {χ : Sub (_ ×ᶜ Qᶜ)} {D} (g : D ⇒ _) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ χ ⇔ ⟨ id ∘ g , s ⟩ ⊩ χ
  idl {χ} g s = mk⇔ (⊩-resp-≈ {φ = χ} (⟨⟩-cong₂ (⟺ identityˡ) refl)) (⊩-resp-≈ {φ = χ} (⟨⟩-cong₂ identityˡ refl))
  sh : ∀ {D} (g : D ⇒ _) (s : D ⇒ Qᶜ) → ⟨ g , s ⟩ ⊩ Sumₛ φ ψ ⇔ ⟨ id ∘ g , s ⟩ ⊩ Sumₛ φ′ ψ′
  sh = Sum-shift id (λ g s → mk⇔ (λ m → to (idl {χ = φ′} g s) (to (eφ g s) m)) (λ m → from (eφ g s) (from (idl {χ = φ′} g s) m)))
                    (λ g s → mk⇔ (λ m → to (idl {χ = ψ′} g s) (to (eψ g s) m)) (λ m → from (eψ g s) (from (idl {χ = ψ′} g s) m)))
