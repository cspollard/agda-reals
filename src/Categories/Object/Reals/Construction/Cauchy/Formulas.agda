{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8, part 3: the subobjects of regular sequences, of null pairs and of
-- ordered pairs, as formulas over the object of sequences.
--
-- With an object of sequences S = F^N (SequenceObject), an element
-- s : Γ ⇒ S is the sequence seq s = ev ∘ (s ⁂ id). Three formulas, in
-- the style of Dedekind.Cut, define
--
--   Regₛ ⊆ S       ∃K ≥ 0. ∀m n. |s m − s n| ≤ K (1/(m+1) + 1/(n+1))
--   Nullₛ ⊆ R × R  ∀ε > 0. ∃M. ∀j. |(x − y)(M + j)| ≤ ε
--   Ltₛ ⊆ R × R    ∃ε ∃M. 0 < ε ∧ ∀j. ε ≤ (y − x)(M + j)
--
-- with R = domₛ Regₛ, and each forcing clause is the corresponding
-- external notion of Sequences and Positive: LinReg (locally in K),
-- Null and Pos.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Internal.Sequence as Seq
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Construction.Cauchy.Formulas
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  (F : OF.OrderedField regular extensive)
  (seqs : Seq.SequenceObject regular extensive pnno (OF.OrderedField.Carrier F))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)
open import Data.Unit.Polymorphic.Base using (tt)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
import Categories.Internal.Formula regular extensive as Formula
open Formula
  using ( Ctx; ∙; _▹_; Formula; Fmᴴ; Tmᶠ; Env; _∈ᶠ_; _∧ᶠ_; _⇒ᶠ_; ¬ᶠ_; ⊥ᶠ; ∃ᶠ; ∀ᶠ
        ; Var; var; _∘ᵉ_; ∃ⁿ; ∀ⁿ; Λⁿ; ⟦_⟧ᶠ; _⊨_; _⟨_⟩ᵗ; ⟨⟩ᵗ-∘; sound )
open OF regular extensive using (cartesian)
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩; _⊚_)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F hiding (ι)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Sequences regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Positive regular extensive pnno F
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Seq.SequenceObject seqs public using (S; ev; curry; ev-curry; ev-ext)

private
  variable
    Γ Δ E : Obj

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F

  r : Γ ⇒ N → Γ ⇒ Carrier
  r n = Spec.1/[1+_] F n

------------------------------------------------------------------------
-- The sequence of an element of S

seq : Γ ⇒ S → Γ ×ᶜ N ⇒ Carrier
seq s = ev ∘ (s ⁂ id)

seq-at : ∀ (s : Γ ⇒ S) (g : Δ ⇒ Γ) (n : Δ ⇒ N) → seq s ∘ ⟨ g , n ⟩ ≈ ev ∘ ⟨ s ∘ g , n ⟩
seq-at s g n = pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ)

seq-∘ : ∀ (s : Γ ⇒ S) (h : Δ ⇒ Γ) → seq (s ∘ h) ≈ seq s ∘ (h ⁂ id)
seq-∘ s h = ⟺ (pullʳ (⁂∘⁂ ○ ⁂-cong₂ refl identity²))

seq-curry : ∀ (x : Γ ×ᶜ N ⇒ Carrier) → seq (curry x) ≈ x
seq-curry = ev-curry

------------------------------------------------------------------------
-- Atoms: ≤ and Within as formulas

module _ {Ξ : Ctx} where
  infix 5 _‵≤_
  _‵≤_ : Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Fmᴴ heyting Ξ
  s ‵≤ t = ¬ᶠ (t ‵< s)

  Wᶠ : Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Fmᴴ heyting Ξ
  Wᶠ ε a b = (a ‵- b ‵≤ ε) ∧ᶠ (b ‵- a ‵≤ ε)

  ≤ᶠ : ∀ (s t : Tmᶠ Ξ Carrier) (ρ : Env Δ Ξ) → ρ ⊨ s ‵≤ t ⇔ s ⟨ ρ ⟩ᵗ ≤ t ⟨ ρ ⟩ᵗ
  ≤ᶠ s t ρ = mk⇔
    (λ h → mk≤ λ {D} g lt → h g (<-resp-≈ (⟨⟩ᵗ-∘ t ρ g) (⟨⟩ᵗ-∘ s ρ g) lt))
    (λ (mk≤ f) {D} g lt → f g (<-resp-≈ (⟺ (⟨⟩ᵗ-∘ t ρ g)) (⟺ (⟨⟩ᵗ-∘ s ρ g)) lt))

  Wᶠ-⇔ : ∀ (ε a b : Tmᶠ Ξ Carrier) (ρ : Env Δ Ξ) → ρ ⊨ Wᶠ ε a b ⇔ W (ε ⟨ ρ ⟩ᵗ) (a ⟨ ρ ⟩ᵗ) (b ⟨ ρ ⟩ᵗ)
  Wᶠ-⇔ ε a b ρ = mk⇔
    (λ w → mkWithin (to (≤ᶠ (a ‵- b) ε ρ) (λ {D} → proj₁ w {D})) (to (≤ᶠ (b ‵- a) ε ρ) (λ {D} → proj₂ w {D})))
    (λ w → (λ {D} → from (≤ᶠ (a ‵- b) ε ρ) (Within.upper w) {D}) , (λ {D} → from (≤ᶠ (b ‵- a) ε ρ) (Within.lower w) {D}))

------------------------------------------------------------------------
-- Regular sequences

-- the term s n, for s : S and n : N
infixl 9 _‵at_
_‵at_ : ∀ {Ξ} → Tmᶠ Ξ S → Tmᶠ Ξ N → Tmᶠ Ξ Carrier
s ‵at n = ev ⊚ ‵⟨ s , n ⟩

‵r : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ Carrier
‵r n = Spec.‵1/[1+_] F n

‵+ᴺ : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ N
‵+ᴺ m n = ℕ.add ⊚ ‵⟨ m , n ⟩

Regᶠ : Fmᴴ heyting (∙ ▹ S)
Regᶠ = Λᶠ[ s ∶ S ] ∃ᶠ[ K ∶ Carrier ] (‵0 ‵≤ K)
         ∧ᶠ (∀ᶠ[ m ∶ N ] ∀ᶠ[ n ∶ N ] Wᶠ (K ‵· (‵r m ‵+ ‵r n)) (s ‵at m) (s ‵at n))

opaque
  Regₛ : Sub S
  Regₛ = ⟦ Regᶠ ⟧ᶠ

-- s is K-regular for some K ≥ 0, locally
IsReg : Γ ⇒ S → Set (o ⊔ ℓ ⊔ e)
IsReg s = Locally (λ k → Σ[ K ∈ _ ⇒ Carrier ] (0# ≤ K × LinReg K (seq (s ∘ k))))

private
  module RegPf (s : Γ ⇒ S) where
    Kt mt nt : Tmᶠ (∙ ▹ S ▹ Carrier ▹ N ▹ N) Carrier
    Kt = var 1 ‵· (‵r (var 2) ‵+ ‵r (var 3))
    mt = var 0 ‵at var 2
    nt = var 0 ‵at var 3

    Body : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ Carrier → Set _
    Body k K = ((tt , s ∘ k) , K) ⊨ ((‵0 ‵≤ var 1) ∧ᶠ (∀ᶠ[ m ∶ N ] ∀ᶠ[ n ∶ N ]
                 Wᶠ (var 1 ‵· (‵r m ‵+ ‵r n)) (var 0 ‵at m) (var 0 ‵at n)))

    body-to : ∀ {Δ} (k : Δ ⇒ Γ) (K : Δ ⇒ Carrier) → Body k K → 0# ≤ K × LinReg K (seq (s ∘ k))
    body-to k K (p , h) = to (≤ᶠ ‵0 (var 1) ((tt , s ∘ k) , K)) p , mkLinReg λ g m n →
      within-resp (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ identityʳ) refl))
                  ((refl⟩∘⟨ ⟨⟩-cong₂ identityʳ identityʳ) ○ ⟺ (seq-at (s ∘ k) g m))
                  ((refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl) ○ ⟺ (seq-at (s ∘ k) g n))
                  (to (Wᶠ-⇔ Kt mt nt _) (h g m id n))

    body-from : ∀ {Δ} (k : Δ ⇒ Γ) (K : Δ ⇒ Carrier) → 0# ≤ K → LinReg K (seq (s ∘ k)) → Body k K
    body-from k K p rg = from (≤ᶠ ‵0 (var 1) ((tt , s ∘ k) , K)) p , λ j m j′ n →
      from (Wᶠ-⇔ Kt mt nt _)
        (within-resp (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl)
                     (seq-at (s ∘ k) (j ∘ j′) (m ∘ j′) ○ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl))
                     (seq-at (s ∘ k) (j ∘ j′) n ○ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl))
                     (linreg rg (j ∘ j′) (m ∘ j′) n))

opaque
  unfolding Regₛ
  reg-⇔ : ∀ (s : Γ ⇒ S) → s ⊩ Regₛ ⇔ IsReg s
  reg-⇔ s = mk⇔ (λ h → mapᴸ (λ k (K , b) → K , body-to k K b) h)
                (λ h → mapᴸ (λ k (K , p , rg) → K , body-from k K p rg) h)
          ⇔-∘ sound Regᶠ (tt , s)
    where open RegPf s

------------------------------------------------------------------------
-- The object of regular sequences

R : Obj
R = domₛ Regₛ

ιᴿ : R ⇒ S
ιᴿ = ιₛ Regₛ

-- the sequence of an element of R
rep : Γ ⇒ R → Γ ×ᶜ N ⇒ Carrier
rep x = seq (ιᴿ ∘ x)

rep-reg : ∀ (x : Γ ⇒ R) → IsReg (ιᴿ ∘ x)
rep-reg x = to (reg-⇔ (ιᴿ ∘ x)) (mk⊩ x refl)

rep-at : ∀ (x : Γ ⇒ R) (g : Δ ⇒ Γ) (n : Δ ⇒ N) → rep x ∘ ⟨ g , n ⟩ ≈ ev ∘ ⟨ ιᴿ ∘ (x ∘ g) , n ⟩
rep-at x g n = seq-at (ιᴿ ∘ x) g n ○ (refl⟩∘⟨ ⟨⟩-cong₂ assoc refl)

rep-∘ : ∀ (x : Γ ⇒ R) (h : Δ ⇒ Γ) → rep (x ∘ h) ≈ rep x ∘ (h ⁂ id)
rep-∘ x h = (refl⟩∘⟨ ⁂-cong₂ sym-assoc refl) ○ seq-∘ (ιᴿ ∘ x) h

-- the element of R named by a regular s
elem : ∀ (s : Γ ⇒ S) → IsReg s → Γ ⇒ R
elem s p = _⊩_.witness (from (reg-⇔ s) p)

ι-elem : ∀ (s : Γ ⇒ S) (p : IsReg s) → ιᴿ ∘ elem s p ≈ s
ι-elem s p = _⊩_.factors (from (reg-⇔ s) p)

rep-elem : ∀ (s : Γ ⇒ S) (p : IsReg s) → rep (elem s p) ≈ seq s
rep-elem s p = refl⟩∘⟨ ⁂-cong₂ (ι-elem s p) refl

rep-ext : ∀ {x y : Γ ⇒ R} → rep x ≈ rep y → x ≈ y
rep-ext {x = x} {y} p = ιₛ-mono Regₛ x y (ev-ext p)

------------------------------------------------------------------------
-- The null relation and the strict order on R

‵rep : ∀ {Ξ} → Tmᶠ Ξ R → Tmᶠ Ξ N → Tmᶠ Ξ Carrier
‵rep a n = (ιᴿ ⊚ a) ‵at n

private
  -- in the context (x , y , …), the terms (x − y)(M + j)
  module Ctx₂ where
    C₂ = ∙ ▹ R ▹ R

    -- x , y : R; ε : F; M , j : N
    εN dN : Tmᶠ (C₂ ▹ Carrier ▹ N ▹ N) Carrier
    εN = var 2
    dN = ‵rep (var 0) (‵+ᴺ (var 3) (var 4)) ‵- ‵rep (var 1) (‵+ᴺ (var 3) (var 4))

    NullBody : Fmᴴ heyting (C₂ ▹ Carrier ▹ N ▹ N)
    NullBody = Wᶠ εN dN ‵0

    -- x , y : R; (ε , M) : F × N; j : N
    εL dL : Tmᶠ (C₂ ▹ (Carrier ×ᶜ N) ▹ N) Carrier
    εL = π₁ ⊚ var 2
    dL = ‵rep (var 1) (‵+ᴺ (π₂ ⊚ var 2) (var 3)) ‵- ‵rep (var 0) (‵+ᴺ (π₂ ⊚ var 2) (var 3))

    LtBody : Fmᴴ heyting (C₂ ▹ (Carrier ×ᶜ N) ▹ N)
    LtBody = εL ‵≤ dL
  open Ctx₂

Nullᶠ : Fmᴴ heyting (∙ ▹ R ▹ R)
Nullᶠ = ∀ᶠ Carrier ((‵0 ‵< var 2) ⇒ᶠ ∃ᶠ N (∀ᶠ N NullBody))

Ltᶠ : Fmᴴ heyting (∙ ▹ R ▹ R)
Ltᶠ = ∃ᶠ (Carrier ×ᶜ N) ((‵0 ‵< π₁ ⊚ var 2) ∧ᶠ ∀ᶠ N LtBody)

opaque
  Nullₛ Ltₛ : Sub (R ×ᶜ R)
  Nullₛ = ⟦ Nullᶠ ⟧ᶠ
  Ltₛ = ⟦ Ltᶠ ⟧ᶠ

private
  diff-at : ∀ (x y : Γ ⇒ R) (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
            (rep x - rep y) ∘ ⟨ g , n ⟩ ≈ ev ∘ ⟨ ιᴿ ∘ (x ∘ g) , n ⟩ - ev ∘ ⟨ ιᴿ ∘ (y ∘ g) , n ⟩
  diff-at x y g n = ∘-− (rep x) (rep y) ⟨ g , n ⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-at x g n) (refl⟩∘⟨ rep-at y g n))

  dcong : ∀ {X X′ Y Y′ : Δ ⇒ R} {P P′ : Δ ⇒ N} → X ≈ X′ → Y ≈ Y′ → P ≈ P′ →
          ev ∘ ⟨ ιᴿ ∘ X , P ⟩ - ev ∘ ⟨ ιᴿ ∘ Y , P ⟩ ≈ ev ∘ ⟨ ιᴿ ∘ X′ , P′ ⟩ - ev ∘ ⟨ ιᴿ ∘ Y′ , P′ ⟩
  dcong pX pY pP = refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ pX) pP)
                                     (refl⟩∘⟨ (refl⟩∘⟨ ⟨⟩-cong₂ (refl⟩∘⟨ pY) pP))

  module NullPf (x y : Γ ⇒ R) where
    ρ : Env Γ (∙ ▹ R ▹ R)
    ρ = (tt , x) , y

    a4 : ∀ (z : Γ ⇒ R) {C D′ D″} {g : C ⇒ Γ} {k : D′ ⇒ C} {h : D″ ⇒ D′} →
         (((z ∘ g) ∘ id) ∘ k) ∘ h ≈ z ∘ ((g ∘ k) ∘ h)
    a4 z = ((identityʳ ⟩∘⟨refl) ⟩∘⟨refl) ○ assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)

    a3 : ∀ (z : Γ ⇒ R) {C D′ D″ D‴} {k : C ⇒ Γ} {k′ : D′ ⇒ C} {k″ : D″ ⇒ D′} {h : D‴ ⇒ D″} →
         z ∘ (((k ∘ k′) ∘ k″) ∘ h) ≈ (((z ∘ k) ∘ k′) ∘ k″) ∘ h
    a3 z = sym-assoc ○ (sym-assoc ⟩∘⟨refl) ○ ((sym-assoc ⟩∘⟨refl) ⟩∘⟨refl)

    fwd : ρ ⊨ Nullᶠ → Null (rep x) (rep y)
    fwd h g ε p = mapᴸ (λ k (M , t) → M , mkTail λ h′ j → within-resp ((identityʳ ⟩∘⟨refl) ⟩∘⟨refl)
                    (dcong (a4 x) (a4 y) refl ○ ⟺ (diff-at x y ((g ∘ k) ∘ h′) (M ∘ h′ ℕ.+ j))) (⟺ (∘-0 _))
                    (to (Wᶠ-⇔ εN dN ‵0 ((((ρ ∘ᵉ g , ε) ∘ᵉ id) ∘ᵉ k , M) ∘ᵉ h′ , j)) (t h′ j)))
                  (h g ε id (<-resp-≈ refl (⟺ identityʳ) p))

    bwd : Null (rep x) (rep y) → ρ ⊨ Nullᶠ
    bwd n k ε k′ p = mapᴸ (λ k″ (M , t) → M , λ h′ j →
                       from (Wᶠ-⇔ εN dN ‵0 ((((ρ ∘ᵉ k , ε) ∘ᵉ k′) ∘ᵉ k″ , M) ∘ᵉ h′ , j))
                         (within-resp refl (diff-at x y (((k ∘ k′) ∘ k″) ∘ h′) (M ∘ h′ ℕ.+ j) ○ dcong (a3 x) (a3 y) refl)
                                      (∘-0 _) (tail t h′ j)))
                     (n (k ∘ k′) (ε ∘ k′) p)

  module LtPf (x y : Γ ⇒ R) where
    ρ : Env Γ (∙ ▹ R ▹ R)
    ρ = (tt , x) , y

    fwd : ρ ⊨ Ltᶠ → Pos (rep y - rep x)
    fwd h = mapᴸ (λ k (p , pos , ab) → π₁ ∘ p , π₂ ∘ p , mkPosAt pos λ h′ j →
              ≤-resp-≈ F sym-assoc (dcong assoc assoc (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl) ○ ⟺ (diff-at y x (k ∘ h′) _)) (to (≤ᶠ εL dL ((ρ ∘ᵉ k , p) ∘ᵉ h′ , j)) (ab h′ j))) h

    bwd : Pos (rep y - rep x) → ρ ⊨ Ltᶠ
    bwd h = mapᴸ (λ k (ε , M , pa) → ⟨ ε , M ⟩ , <-resp-≈ refl (⟺ project₁) (pos-ε pa) , λ h′ j →
              from (≤ᶠ εL dL ((ρ ∘ᵉ k , ⟨ ε , M ⟩) ∘ᵉ h′ , j))
                (≤-resp-≈ F (⟺ (pullˡ project₁)) (diff-at y x (k ∘ h′) _ ○ dcong sym-assoc sym-assoc (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (pullˡ project₂)) refl)) (above pa h′ j))) h

opaque
  unfolding Nullₛ
  null-⇔ : ∀ (x y : Γ ⇒ R) → ⟨ x , y ⟩ ⊩ Nullₛ ⇔ Null (rep x) (rep y)
  null-⇔ x y = mk⇔ fwd bwd ⇔-∘ sound Nullᶠ ρ
    where open NullPf x y

opaque
  unfolding Ltₛ
  lt-⇔ : ∀ (x y : Γ ⇒ R) → ⟨ x , y ⟩ ⊩ Ltₛ ⇔ Pos (rep y - rep x)
  lt-⇔ x y = mk⇔ fwd bwd ⇔-∘ sound Ltᶠ ρ
    where open LtPf x y
