{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The subobject Iₐ ⊆ I of rationally approximable elements of an
-- Archimedean ordered field object I, and its closure under the
-- ordered-field operations (0, 1, -, +, ·, and inverses of apart
-- elements).
--
-- Ambient structure: regular + extensive + PNNO, HeytingSubobjects
-- (for ∀), and SequenceObject ℚ (for ℚ^N). No EffectiveQuotients
-- and no CountableChoice are used here.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Internal.Sequence as Seq
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO
import Categories.Object.Reals.Specification as Spec

module Categories.Object.Reals.Universal.Subfield.Base
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  (ℚ^N : Seq.SequenceObject regular extensive pnno (OF.CommutativeRing.Carrier {regular = regular} {extensive = extensive} ℚ))
  (I : OF.OrderedField regular extensive)
  (archI : Spec.IsArchimedean regular extensive pnno I)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism 𝒞 using (Mono)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ)

open Logic regular extensive
import Categories.Internal.Formula regular extensive as Formula
open Formula
  using ( Ctx; ∙; _▹_; Fmᴴ; Tmᶠ; Env; _∧ᶠ_; ¬ᶠ_; ∃ᶠ; ∀ᶠ
        ; Var; var; ∃ⁿ; ∀ⁿ; Λⁿ; ⟦_⟧ᶠ; _⊨_; _⟨_⟩ᵗ; ⟨⟩ᵗ-∘; sound )
open OF regular extensive using (cartesian; module CommutativeRing; CommutativeRing⇒)
open NO cartesian pnno using (arr-+; arr-neg; arr-·; fromℕᴿ-suc; fromℕᴿ-zero)
open import Categories.Internal.Term cartesian using (‵⟨_,_⟩; _⊚_)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; ≤⇒0≤-; 0≤-⇒≤; neg-≤; neg-pos; inv-pos; <⇒0<-; <+1; ·-monoˡ-<)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
open Spec regular extensive pnno
  using (Within; mkWithin; IsRegular; IsLimit; IsArchimedean; embed; ⌜_⌝; ‵⌜_⌝; ‵1/[1+_]; 1/[1+0]; fromℕ-suc-pos)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno I
  using (ι; 1/[1+_]; inv-at; r-pos; within-sym; within-resp; within-stable; within-mono;
         within-neg; within-refl; within-trans; within-+)
open import Categories.Object.Reals.Analysis.Estimates regular extensive I
  using (0≤-·; ·-monoˡ-≤; ·-monoʳ-≤; 0≤-half)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno I
  using (r-anti; r-scale; r-odd; ι-suc; ι-mono; ι-nonneg; ι-+; ι-·)
import Categories.Internal.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂; η)
  renaming (_×_ to _×ᶜ_)
open BinaryCover using (e₁; e₂)
open Cover using (cover)
open CommutativeRing⇒ using (arr)
open OF.OrderedField I
open Seq.SequenceObject ℚ^N public using (S; ev; curry; ev-curry; ev-ext)

private
  module ℚ = CommutativeRing ℚ
  Qᶜ = ℚ.Carrier
  ℚF = Ordered.orderedField isRationals
  module ℚF = OF.OrderedField ℚF
  module IH (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  emb : CommutativeRing⇒ ℚ commutativeRing
  emb = embed isRationals I

  emb-arr : Qᶜ ⇒ Carrier
  emb-arr = arr emb

  ⌜_⌝I : ∀ {Γ} → Γ ⇒ Qᶜ → Γ ⇒ Carrier
  ⌜ q ⌝I = emb-arr ∘ q

  variable
    Γ Δ : Obj

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within I

------------------------------------------------------------------------
-- External predicate for rational approximability at a stage

IsApprox : (x : Γ ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
IsApprox {Γ} x =
  Locally (λ k → Σ[ q ∈ _ ×ᶜ N ⇒ Qᶜ ] (IsRegular I (emb-arr ∘ q) × IsLimit I (emb-arr ∘ q) (x ∘ k)))

lim⇒reg : ∀ {x : Γ ×ᶜ N ⇒ Carrier} {l : Γ ⇒ Carrier} → IsLimit I x l → IsRegular I x
lim⇒reg lim = record { modulus = λ g m n →
  within-trans (IsLimit.converges lim g m) (within-sym (IsLimit.converges lim g n)) }

------------------------------------------------------------------------
-- Sequences in ℚ^N

seqℚ : Γ ⇒ S → Γ ×ᶜ N ⇒ Qᶜ
seqℚ s = ev ∘ (s ⁂ id)

seqℚ-at : ∀ (s : Γ ⇒ S) (g : Δ ⇒ Γ) (n : Δ ⇒ N) → seqℚ s ∘ ⟨ g , n ⟩ ≈ ev ∘ ⟨ s ∘ g , n ⟩
seqℚ-at s g n = pullʳ ⁂∘⟨⟩ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl identityˡ)

------------------------------------------------------------------------
-- The internal subobject Approxₛ ⊆ I.Carrier

private
  module _ {Ξ : Ctx} where
    infix 5 _‵≤_
    _‵≤_ : Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Fmᴴ heyting Ξ
    s ‵≤ t = ¬ᶠ (t ‵< s)

    Wᶠ : Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Tmᶠ Ξ Carrier → Fmᴴ heyting Ξ
    Wᶠ ε a b = (a ‵- b ‵≤ ε) ∧ᶠ (b ‵- a ‵≤ ε)

    ≤ᶠ : ∀ {Δ} (s t : Tmᶠ Ξ Carrier) (ρ : Env Δ Ξ) → ρ ⊨ s ‵≤ t ⇔ s ⟨ ρ ⟩ᵗ ≤ t ⟨ ρ ⟩ᵗ
    ≤ᶠ s t ρ = mk⇔
      (λ h → mk≤ λ {D} g lt → h g (<-resp-≈ (⟨⟩ᵗ-∘ t ρ g) (⟨⟩ᵗ-∘ s ρ g) lt))
      (λ (mk≤ f) {D} g lt → f g (<-resp-≈ (⟺ (⟨⟩ᵗ-∘ t ρ g)) (⟺ (⟨⟩ᵗ-∘ s ρ g)) lt))

    Wᶠ-⇔ : ∀ {Δ} (ε a b : Tmᶠ Ξ Carrier) (ρ : Env Δ Ξ) → ρ ⊨ Wᶠ ε a b ⇔ W (ε ⟨ ρ ⟩ᵗ) (a ⟨ ρ ⟩ᵗ) (b ⟨ ρ ⟩ᵗ)
    Wᶠ-⇔ ε a b ρ = mk⇔
      (λ w → mkWithin (to (≤ᶠ (a ‵- b) ε ρ) (λ {D} → proj₁ w {D}))
                      (to (≤ᶠ (b ‵- a) ε ρ) (λ {D} → proj₂ w {D})))
      (λ w → (λ {D} → from (≤ᶠ (a ‵- b) ε ρ) (Within.upper w) {D}) ,
             (λ {D} → from (≤ᶠ (b ‵- a) ε ρ) (Within.lower w) {D}))

  infixl 9 _‵at_
  _‵at_ : ∀ {Ξ} → Tmᶠ Ξ S → Tmᶠ Ξ N → Tmᶠ Ξ Qᶜ
  s ‵at n = ev ⊚ ‵⟨ s , n ⟩

  ‵r : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ Carrier
  ‵r n = ‵1/[1+_] I n

  ‵q : ∀ {Ξ} → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ Carrier
  ‵q t = emb-arr ⊚ t

  Approxᶠ : Fmᴴ heyting (∙ ▹ Carrier)
  Approxᶠ = ∃ᶠ[ s ∶ S ]
    ((∀ᶠ[ m ∶ N ] ∀ᶠ[ n ∶ N ] Wᶠ (‵r m ‵+ ‵r n) (‵q (s ‵at m)) (‵q (s ‵at n)))
     ∧ᶠ (∀ᶠ[ n ∶ N ] Wᶠ (‵r n) (‵q (s ‵at n)) (var 0)))

opaque
  Approxₛ : Sub Carrier
  Approxₛ = ⟦ Approxᶠ ⟧ᶠ

private
  module ApproxPf (x : Γ ⇒ Carrier) where
    Body : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ S → Set _
    Body k s = ((tt , x ∘ k) , s) ⊨
      ((∀ᶠ[ m ∶ N ] ∀ᶠ[ n ∶ N ] Wᶠ (‵r m ‵+ ‵r n) (‵q (var 1 ‵at m)) (‵q (var 1 ‵at n)))
       ∧ᶠ (∀ᶠ[ n ∶ N ] Wᶠ (‵r n) (‵q (var 1 ‵at n)) (var 0)))

    body-to : ∀ {Δ} (k : Δ ⇒ Γ) (s : Δ ⇒ S) → Body k s →
              Σ[ q ∈ Δ ×ᶜ N ⇒ Qᶜ ] (IsRegular I (emb-arr ∘ q) × IsLimit I (emb-arr ∘ q) (x ∘ k))
    body-to k s (hr , hl) = seqℚ s , reg , lim
      where
      reg : IsRegular I (emb-arr ∘ seqℚ s)
      reg = record { modulus = λ {E} g m n →
        within-resp (IH.+-cong E (refl⟩∘⟨ identityʳ) refl)
                    ((refl⟩∘⟨ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ identityʳ)) ○ (refl⟩∘⟨ ⟺ (seqℚ-at s g m)) ○ sym-assoc)
                    ((refl⟩∘⟨ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ refl)) ○ (refl⟩∘⟨ ⟺ (seqℚ-at s g n)) ○ sym-assoc)
                    (to (Wᶠ-⇔ {Ξ = ∙ ▹ Carrier ▹ S ▹ N ▹ N}
                              (‵r (var 2) ‵+ ‵r (var 3))
                              (‵q (var 1 ‵at var 2))
                              (‵q (var 1 ‵at var 3))
                              ((((tt , ((x ∘ k) ∘ g) ∘ id) , (s ∘ g) ∘ id) , m ∘ id) , n))
                        (hr g m id n)) }
      lim : IsLimit I (emb-arr ∘ seqℚ s) (x ∘ k)
      lim = record { converges = λ {E} g n →
        within-resp refl
                    ((refl⟩∘⟨ ⟺ (seqℚ-at s g n)) ○ sym-assoc)
                    refl
                    (to (Wᶠ-⇔ {Ξ = ∙ ▹ Carrier ▹ S ▹ N}
                              (‵r (var 2))
                              (‵q (var 1 ‵at var 2))
                              (var 0)
                              (((tt , (x ∘ k) ∘ g) , s ∘ g) , n))
                        (hl g n)) }

    body-from : ∀ {Δ₀} (k : Δ₀ ⇒ Γ) (q : Δ₀ ×ᶜ N ⇒ Qᶜ) →
                IsRegular I (emb-arr ∘ q) → IsLimit I (emb-arr ∘ q) (x ∘ k) → Body k (curry q)
    body-from {Δ₀} k q reg lim =
      (λ j m j′ n →
        from (Wᶠ-⇔ {Ξ = ∙ ▹ Carrier ▹ S ▹ N ▹ N}
                   (‵r (var 2) ‵+ ‵r (var 3))
                   (‵q (var 1 ‵at var 2))
                   (‵q (var 1 ‵at var 3))
                   ((((tt , ((x ∘ k) ∘ j) ∘ j′) , (s ∘ j) ∘ j′) , m ∘ j′) , n))
          (within-resp refl
                       (⟺ (sq-at (j ∘ j′) (m ∘ j′)) ○ (refl⟩∘⟨ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl)))
                       (⟺ (sq-at (j ∘ j′) n) ○ (refl⟩∘⟨ (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc refl)))
                       (IsRegular.modulus reg (j ∘ j′) (m ∘ j′) n))) ,
      (λ j n →
        from (Wᶠ-⇔ {Ξ = ∙ ▹ Carrier ▹ S ▹ N}
                   (‵r (var 2))
                   (‵q (var 1 ‵at var 2))
                   (var 0)
                   (((tt , (x ∘ k) ∘ j) , s ∘ j) , n))
          (within-resp refl
                       (⟺ (sq-at j n))
                       refl
                       (IsLimit.converges lim j n)))
      where
      s = curry q
      sq-at : ∀ {E} (g : E ⇒ Δ₀) (n : E ⇒ N) → emb-arr ∘ (ev ∘ ⟨ s ∘ g , n ⟩) ≈ (emb-arr ∘ q) ∘ ⟨ g , n ⟩
      sq-at g n = (refl⟩∘⟨ (⟺ (seqℚ-at s g n) ○ (ev-curry q ⟩∘⟨refl))) ○ sym-assoc

opaque
  unfolding Approxₛ
  ⊩-Approx : ∀ (x : Γ ⇒ Carrier) → x ⊩ Approxₛ ⇔ IsApprox x
  ⊩-Approx x = mk⇔ (λ h → mapᴸ (λ k (s , b) → body-to k s b) h)
                   (λ h → mapᴸ (λ k (q , rg , lm) → curry q , body-from k q rg lm) h)
             ⇔-∘ sound Approxᶠ (tt , x)
    where open ApproxPf x

------------------------------------------------------------------------
-- The carrier Iₐ and its monic inclusion ιₐ : Iₐ ↣ I

Iₐ : Obj
Iₐ = domₛ Approxₛ

ιₐ : Iₐ ⇒ Carrier
ιₐ = ιₛ Approxₛ

ιₐ-mono : Mono ιₐ
ιₐ-mono = ιₛ-mono Approxₛ

------------------------------------------------------------------------
-- Small algebraic helpers for Within

private
  -- |a| ≤ ε and |u - v| ≤ δ give |u·a - v·a| ≤ ε·δ (constructive, via 0≤-half).
  within-·ʳ : ∀ {ε δ a u v : Γ ⇒ Carrier} →
              0# ≤ ε → 0# ≤ δ → W ε a 0# → W δ u v → W (ε · δ) (u · a) (v · a)
  within-·ʳ {Γ} {ε} {δ} {a} {u} {v} ε≥0 δ≥0 (mkWithin a≤ε -a≤ε) (mkWithin t≤δ -t≤δ) =
    mkWithin (≤-resp-≈ I (solve 3 (λ u v a → (u :- v) :* a := u :* a :- v :* a) refl u v a) refl
               (0≤-⇒≤ I (0≤-half (≤-resp-≈ I refl (eq t) (sum t t≤δ -t≤δ′)))))
             (≤-resp-≈ I (solve 3 (λ u v a → (:- (u :- v)) :* a := v :* a :- u :* a) refl u v a) refl
               (0≤-⇒≤ I (0≤-half (≤-resp-≈ I refl (eq (- t)) (sum (- t) -t≤δ′ (≤-resp-≈ I (⟺ neg-neg) refl t≤δ))))))
    where
    open RS Γ
    t = u - v
    -t≤δ′ : - t ≤ δ
    -t≤δ′ = ≤-resp-≈ I (solve 2 (λ u v → v :- u := :- (u :- v)) refl u v) refl -t≤δ
    neg-neg : - (- t) ≈ t
    neg-neg = solve 1 (λ x → :- (:- x) := x) refl t
    a≤ε′ : a ≤ ε
    a≤ε′ = ≤-resp-≈ I (solve 1 (λ a → a :- con (+ 0) := a) refl a) refl a≤ε
    -a≤ε′ : - a ≤ ε
    -a≤ε′ = ≤-resp-≈ I (solve 1 (λ a → con (+ 0) :- a := :- a) refl a) refl -a≤ε
    sum : ∀ (w : Γ ⇒ Carrier) → w ≤ δ → - w ≤ δ →
          0# ≤ (δ - w) · (ε + a) + (δ + w) · (ε - a)
    sum w w≤ -w≤ =
      ≤-resp-≈ I (IH.+-identityʳ Γ 0#) refl
        (+-mono-≤ I
          (0≤-· (≤⇒0≤- I w≤)
                (≤-resp-≈ I (IH.-‿inverseˡ Γ a) refl (+-mono-≤ I -a≤ε′ (≤-refl {x = a}))))
          (0≤-· (≤-resp-≈ I (IH.-‿inverseˡ Γ w) refl (+-mono-≤ I -w≤ (≤-refl {x = w})))
                (≤⇒0≤- I a≤ε′)))
    eq : ∀ (w : Γ ⇒ Carrier) → (δ - w) · (ε + a) + (δ + w) · (ε - a) ≈ (ε · δ - w · a) + (ε · δ - w · a)
    eq w = solve 4 (λ d e w a → (d :- w) :* (e :+ a) :+ (d :+ w) :* (e :- a)
                              := (e :* d :- w :* a) :+ (e :* d :- w :* a)) refl δ ε w a

  within-·ʳ′ : ∀ {ε δ a u v : Γ ⇒ Carrier} →
               0# ≤ ε → 0# ≤ δ → W ε a 0# → W δ u v → W (ε · δ) (u · a) (v · a)
  within-·ʳ′ = within-·ʳ

  -- Factoring (u·a - v·a) = (u - v)·a inside Within
  within-·ˡ : ∀ {ε δ a u v : Γ ⇒ Carrier} →
              0# ≤ ε → 0# ≤ δ → W ε a 0# → W δ u v → W (ε · δ) (a · u) (a · v)
  within-·ˡ ε≥0 δ≥0 wa wuv =
    within-resp refl (IH.*-comm _ _ _) (IH.*-comm _ _ _) (within-·ʳ ε≥0 δ≥0 wa wuv)

  -- Index helper: idx P n = (P · (n + 1)) + n
  idx : ∀ {Γ} → Γ ⇒ N → Γ ⇒ N → Γ ⇒ N
  idx P n = (P ℕ.· ℕ.suc n) ℕ.+ n

  idx-at : ∀ {Δ E} (P : Δ ⇒ N) (g : E ⇒ Δ) (n : E ⇒ N) → (idx (P ∘ π₁) π₂) ∘ ⟨ g , n ⟩ ≈ idx (P ∘ g) n
  idx-at P g n = ℕ.∘-+ _ _ _ ○ ℕ.+-cong (ℕ.∘-· _ _ _ ○ ℕ.·-cong (pullʳ project₁) (pullʳ project₂)) project₂

  -- The odd index 2n + 1
  O : ∀ {Γ} → Γ ⇒ N → Γ ⇒ N
  O n = ℕ.suc (n ℕ.+ n)

  O-at : ∀ {Δ E} (h : E ⇒ Δ) (n : E ⇒ N) → (O π₂) ∘ ⟨ h , n ⟩ ≈ O n
  O-at h n = pullʳ (ℕ.∘-+ π₂ π₂ _ ○ ℕ.+-cong project₂ project₂)

  -- Stability, locality, and congruence of IsApprox follow directly from ⊩-Approx.
  IsApprox-stable : ∀ {x : Γ ⇒ Carrier} (h : Δ ⇒ Γ) → IsApprox x → IsApprox (x ∘ h)
  IsApprox-stable h ax = to (⊩-Approx _) (⊩-stable h (from (⊩-Approx _) ax))

  IsApprox-local : ∀ {x : Γ ⇒ Carrier} (c : Cover Γ) → IsApprox (x ∘ cover c) → IsApprox x
  IsApprox-local c ax = to (⊩-Approx _) (⊩-local c (from (⊩-Approx _) ax))

  IsApprox-glue : ∀ {x : Γ ⇒ Carrier} (c : BinaryCover Γ) →
                  IsApprox (x ∘ e₁ c) → IsApprox (x ∘ e₂ c) → IsApprox x
  IsApprox-glue c ax₁ ax₂ = to (⊩-Approx _) (⊩-glue c (from (⊩-Approx _) ax₁) (from (⊩-Approx _) ax₂))

  IsApprox-resp : ∀ {x y : Γ ⇒ Carrier} → x ≈ y → IsApprox x → IsApprox y
  IsApprox-resp eq ax = to (⊩-Approx _) (⊩-resp-≈ eq (from (⊩-Approx _) ax))

  -- Helper: bound |x| ≤ ι ∘ M locally using Archimedean property on x and -x.
  bound-nat : ∀ (x : Γ ⇒ Carrier) → Locally (λ k → Σ[ M ∈ _ ⇒ N ] W (ι ∘ M) (x ∘ k) 0#)
  bound-nat x =
    IsArchimedean.archimedean archI x >>=ᴸ λ k₁ (M₁ , h₁) →
    mapᴸ (λ {Δ} k₂ (M₂ , h₂) →
      let open RS Δ
          M = M₁ ∘ k₂ ℕ.+ M₂
          x₁ : x ∘ k₁ ∘ k₂ - 0# ≤ ι ∘ M
          x₁ = ≤-resp-≈ I (solve 1 (λ a → a := a :- con (+ 0)) refl _) refl
                 (≤-trans (<⇒≤ (<-resp-≈ assoc assoc (<-stable k₂ h₁)))
                          (ι-mono (M₁ ∘ k₂) M₂))
          x₂ : 0# - x ∘ k₁ ∘ k₂ ≤ ι ∘ M
          x₂ = ≤-resp-≈ I (solve 1 (λ a → :- a := con (+ 0) :- a) refl _) refl
                 (≤-trans (<⇒≤ (<-resp-≈ (∘-- (x ∘ k₁) k₂ ○ (refl⟩∘⟨ assoc)) refl h₂))
                          (≤-resp-≈ I refl (refl⟩∘⟨ ℕ.+-comm M₂ (M₁ ∘ k₂)) (ι-mono M₂ (M₁ ∘ k₂))))
      in M , mkWithin x₁ x₂)
      (IsArchimedean.archimedean archI (- (x ∘ k₁)))

------------------------------------------------------------------------
-- Closure under 0, 1, -, +, ·, and inverses of apart elements

approx-const : ∀ (q : Γ ⇒ Qᶜ) → IsApprox ⌜ q ⌝I
approx-const {Γ} q = pureᴸ (q ∘ π₁ , lim⇒reg lim , lim)
  where
  lim : IsLimit I (emb-arr ∘ (q ∘ π₁)) (⌜ q ⌝I ∘ id)
  lim = record { converges = λ g n →
    within-resp refl
      (⟺ (assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ project₁))) ○ sym-assoc ○ (⟺ identityʳ ⟩∘⟨refl)))
      refl
      (within-refl {a = (⌜ q ⌝I ∘ id) ∘ g} (<⇒≤ (r-pos n))) }

approx-0 : IsApprox (0# {Γ})
approx-0 {Γ} = IsApprox-resp (pullˡ (CommutativeRing⇒.preserves-0 emb)) (approx-const (ℚ.0# {Γ}))

approx-1 : IsApprox (1# {Γ})
approx-1 {Γ} = IsApprox-resp (pullˡ (CommutativeRing⇒.preserves-1 emb)) (approx-const (ℚ.1# {Γ}))

approx-neg : ∀ {x : Γ ⇒ Carrier} → IsApprox x → IsApprox (- x)
approx-neg {x = x} ax = mapᴸ (λ k (q , _ , lim) →
  let q′ = ℚ.- q
      lim′ : IsLimit I (emb-arr ∘ q′) ((- x) ∘ k)
      lim′ = record { converges = λ g n →
        within-resp refl
          (IH.-‿cong _ assoc ○ ⟺ (arr-neg emb (q ∘ ⟨ g , n ⟩))
           ○ (refl⟩∘⟨ ⟺ (ℚF.∘-- q ⟨ g , n ⟩)) ○ sym-assoc)
          (IH.-‿cong _ assoc ○ ⟺ (∘-- x (k ∘ g)) ○ sym-assoc)
          (within-neg (IsLimit.converges lim g n)) }
  in q′ , lim⇒reg lim′ , lim′) ax

approx-+ : ∀ {x y : Γ ⇒ Carrier} → IsApprox x → IsApprox y → IsApprox (x + y)
approx-+ {Γ} {x} {y} ax ay =
  ax >>=ᴸ λ {Δ₁} k₁ (q , _ , limq) →
  mapᴸ (λ {Δ₂} k₂ (r , _ , limr) →
    let s₁ = q ∘ ⟨ k₂ ∘ π₁ , O π₂ ⟩
        s₂ = r ∘ ⟨ π₁ , O π₂ ⟩
        s  = s₁ ℚ.+ s₂
    in s , lim⇒reg (lim′ k₁ k₂ q r limq limr) , lim′ k₁ k₂ q r limq limr)
    (IsApprox-stable k₁ ay)
  where
  lim′ : ∀ {Δ₁ Δ₂} (k₁ : Δ₁ ⇒ Γ) (k₂ : Δ₂ ⇒ Δ₁)
         (q : Δ₁ ×ᶜ N ⇒ Qᶜ) (r : Δ₂ ×ᶜ N ⇒ Qᶜ) →
         IsLimit I (emb-arr ∘ q) (x ∘ k₁) →
         IsLimit I (emb-arr ∘ r) ((y ∘ k₁) ∘ k₂) →
         IsLimit I (emb-arr ∘ ((q ∘ ⟨ k₂ ∘ π₁ , O π₂ ⟩) ℚ.+ (r ∘ ⟨ π₁ , O π₂ ⟩))) ((x + y) ∘ (k₁ ∘ k₂))
  lim′ k₁ k₂ q r limq limr = record { converges = λ {E} g n →
    let s₁ = q ∘ ⟨ k₂ ∘ π₁ , O π₂ ⟩
        s₂ = r ∘ ⟨ π₁ , O π₂ ⟩
        q-eq : (emb-arr ∘ q) ∘ ⟨ k₂ ∘ g , O n ⟩ ≈ emb-arr ∘ (s₁ ∘ ⟨ g , n ⟩)
        q-eq = assoc ○ (refl⟩∘⟨ ⟺ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (O-at g n)))))
        r-eq : (emb-arr ∘ r) ∘ ⟨ g , O n ⟩ ≈ emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)
        r-eq = assoc ○ (refl⟩∘⟨ ⟺ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (O-at g n)))))
        wq : W 1/[1+ O n ] (emb-arr ∘ (s₁ ∘ ⟨ g , n ⟩)) (x ∘ (k₁ ∘ k₂) ∘ g)
        wq = within-resp refl q-eq (assoc ○ (refl⟩∘⟨ sym-assoc))
               (IsLimit.converges limq (k₂ ∘ g) (O n))
        wr : W 1/[1+ O n ] (emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)) (y ∘ (k₁ ∘ k₂) ∘ g)
        wr = within-resp refl r-eq (assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc))
               (IsLimit.converges limr g (O n))
        lhs-eq = ⟺ (arr-+ emb (s₁ ∘ ⟨ g , n ⟩) (s₂ ∘ ⟨ g , n ⟩))
               ○ (refl⟩∘⟨ ⟺ (ℚF.∘-+ s₁ s₂ ⟨ g , n ⟩)) ○ sym-assoc
        rhs-eq = ⟺ (∘-+ x y ((k₁ ∘ k₂) ∘ g)) ○ sym-assoc
    in within-resp (r-odd n) lhs-eq rhs-eq (within-+ wq wr) }

approx-· : ∀ {x y : Γ ⇒ Carrier} → IsApprox x → IsApprox y → IsApprox (x · y)
approx-· {Γ} {x} {y} ax ay =
  ax >>=ᴸ λ k₁ (q , _ , limq) →
  IsApprox-stable k₁ ay >>=ᴸ λ k₂ (r , _ , limr) →
  bound-nat (x ∘ (k₁ ∘ k₂)) >>=ᴸ λ k₃ (Mx , wMx) →
  mapᴸ (λ k₄ (My , wMy) →
    let M  = (Mx ∘ k₄) ℕ.+ My
        B  = ℕ.suc M
        P  = B ℕ.+ B
        Iₙ = idx (P ∘ π₁) π₂
        s₁ = q ∘ ⟨ (k₂ ∘ k₃ ∘ k₄) ∘ π₁ , Iₙ ⟩
        s₂ = r ∘ ⟨ (k₃ ∘ k₄) ∘ π₁ , Iₙ ⟩
        s  = s₁ ℚ.· s₂
        lm = lim′ k₁ k₂ k₃ k₄ q r limq limr Mx wMx My wMy
    in s , lim⇒reg lm , lm)
    (bound-nat (y ∘ (k₁ ∘ k₂ ∘ k₃)))
  where
  lim′ : ∀ {Δ₁ Δ₂ Δ₃ Δ₄}
         (k₁ : Δ₁ ⇒ Γ) (k₂ : Δ₂ ⇒ Δ₁) (k₃ : Δ₃ ⇒ Δ₂) (k₄ : Δ₄ ⇒ Δ₃)
         (q : Δ₁ ×ᶜ N ⇒ Qᶜ) (r : Δ₂ ×ᶜ N ⇒ Qᶜ) →
         IsLimit I (emb-arr ∘ q) (x ∘ k₁) →
         IsLimit I (emb-arr ∘ r) ((y ∘ k₁) ∘ k₂) →
         (Mx : Δ₃ ⇒ N) → W (ι ∘ Mx) ((x ∘ (k₁ ∘ k₂)) ∘ k₃) 0# →
         (My : Δ₄ ⇒ N) → W (ι ∘ My) ((y ∘ (k₁ ∘ k₂ ∘ k₃)) ∘ k₄) 0# →
         let M = (Mx ∘ k₄) ℕ.+ My
             B = ℕ.suc M
             P = B ℕ.+ B
             Iₙ = idx (P ∘ π₁) π₂
         in IsLimit I (emb-arr ∘ ((q ∘ ⟨ (k₂ ∘ k₃ ∘ k₄) ∘ π₁ , Iₙ ⟩) ℚ.· (r ∘ ⟨ (k₃ ∘ k₄) ∘ π₁ , Iₙ ⟩)))
                      ((x · y) ∘ (k₁ ∘ k₂ ∘ k₃ ∘ k₄))
  lim′ k₁ k₂ k₃ k₄ q r limq limr Mx wMx My wMy = record { converges = λ {E} g n →
    let open RS E
        K  = k₁ ∘ k₂ ∘ k₃ ∘ k₄
        M  = (Mx ∘ k₄) ℕ.+ My
        B  = ℕ.suc M
        P  = B ℕ.+ B
        Iₙ = idx (P ∘ π₁) π₂
        iₙ = idx (P ∘ g) n
        s₁ = q ∘ ⟨ (k₂ ∘ k₃ ∘ k₄) ∘ π₁ , Iₙ ⟩
        s₂ = r ∘ ⟨ (k₃ ∘ k₄) ∘ π₁ , Iₙ ⟩
        i-eq = idx-at P g n
        q-eq : (emb-arr ∘ q) ∘ ⟨ (k₂ ∘ k₃ ∘ k₄) ∘ g , iₙ ⟩ ≈ emb-arr ∘ (s₁ ∘ ⟨ g , n ⟩)
        q-eq = assoc ○ (refl⟩∘⟨ ⟺ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) i-eq))))
        r-eq : (emb-arr ∘ r) ∘ ⟨ (k₃ ∘ k₄) ∘ g , iₙ ⟩ ≈ emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)
        r-eq = assoc ○ (refl⟩∘⟨ ⟺ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) i-eq))))
        wq : W 1/[1+ iₙ ] (emb-arr ∘ (s₁ ∘ ⟨ g , n ⟩)) (x ∘ K ∘ g)
        wq = within-resp refl q-eq (assoc ○ (refl⟩∘⟨ sym-assoc))
               (IsLimit.converges limq ((k₂ ∘ k₃ ∘ k₄) ∘ g) iₙ)
        wr : W 1/[1+ iₙ ] (emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)) (y ∘ K ∘ g)
        wr = within-resp refl r-eq (begin
               ((y ∘ k₁) ∘ k₂) ∘ ((k₃ ∘ k₄) ∘ g) ≈⟨ assoc ⟩
               (y ∘ k₁) ∘ (k₂ ∘ (k₃ ∘ k₄) ∘ g)   ≈⟨ assoc ⟩
               y ∘ (k₁ ∘ (k₂ ∘ (k₃ ∘ k₄) ∘ g))   ≈⟨ refl⟩∘⟨ (refl⟩∘⟨ sym-assoc) ⟩
               y ∘ (k₁ ∘ (k₂ ∘ k₃ ∘ k₄) ∘ g)     ≈⟨ refl⟩∘⟨ sym-assoc ⟩
               y ∘ (k₁ ∘ k₂ ∘ k₃ ∘ k₄) ∘ g       ∎)
               (IsLimit.converges limr ((k₃ ∘ k₄) ∘ g) iₙ)
        M∘g : M ∘ g ≈ (Mx ∘ k₄ ∘ g) ℕ.+ (My ∘ g)
        M∘g = ℕ.∘-+ (Mx ∘ k₄) My g ○ ℕ.+-cong assoc refl
        B∘g : B ∘ g ≈ ℕ.suc (M ∘ g)
        B∘g = assoc
        P∘g : P ∘ g ≈ (B ∘ g) ℕ.+ (B ∘ g)
        P∘g = ℕ.∘-+ B B g
        wx : W (ι ∘ (B ∘ g)) (x ∘ K ∘ g) 0#
        wx = within-mono
               (≤-trans (≤-resp-≈ I refl (refl⟩∘⟨ ⟺ M∘g) (ι-mono (Mx ∘ k₄ ∘ g) (My ∘ g)))
                        (≤-resp-≈ I refl (refl⟩∘⟨ (ℕ.+-sucʳ (M ∘ g) ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ (M ∘ g)) ○ ⟺ B∘g))
                                  (ι-mono (M ∘ g) (ℕ.suc ℕ.zero))))
               (within-resp assoc (begin
                 ((x ∘ (k₁ ∘ k₂)) ∘ k₃) ∘ (k₄ ∘ g) ≈⟨ assoc ⟩
                 (x ∘ (k₁ ∘ k₂)) ∘ (k₃ ∘ k₄ ∘ g)   ≈⟨ assoc ⟩
                 x ∘ ((k₁ ∘ k₂) ∘ (k₃ ∘ k₄ ∘ g))   ≈⟨ refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ (refl⟩∘⟨ sym-assoc)) ○ (refl⟩∘⟨ sym-assoc) ○ sym-assoc) ⟩
                 x ∘ (k₁ ∘ k₂ ∘ k₃ ∘ k₄) ∘ g       ∎) (∘-0 _)
                 (within-stable (k₄ ∘ g) wMx))
        wy : W (ι ∘ (My ∘ g)) (y ∘ K ∘ g) 0#
        wy = within-resp assoc (begin
               ((y ∘ (k₁ ∘ k₂ ∘ k₃)) ∘ k₄) ∘ g ≈⟨ assoc ⟩
               (y ∘ (k₁ ∘ k₂ ∘ k₃)) ∘ (k₄ ∘ g) ≈⟨ assoc ⟩
               y ∘ ((k₁ ∘ k₂ ∘ k₃) ∘ (k₄ ∘ g)) ≈⟨ refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ sym-assoc) ○ sym-assoc)) ○ sym-assoc) ⟩
               y ∘ (k₁ ∘ k₂ ∘ k₃ ∘ k₄) ∘ g     ∎) (∘-0 _)
               (within-stable g wMy)
        r≤1 : W (1# {E}) (emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)) (y ∘ K ∘ g)
        r≤1 = within-mono (≤-resp-≈ I (refl⟩∘⟨ ℕ.+-identityˡ iₙ) (1/[1+0] I) (r-anti ℕ.zero iₙ)) wr
        1+My≤B : 1# + ι ∘ (My ∘ g) ≤ ι ∘ (B ∘ g)
        1+My≤B = ≤-resp-≈ I (IH.+-comm E _ _) (⟺ (ι-suc (M ∘ g)) ○ (refl⟩∘⟨ ⟺ B∘g))
                   (+-mono-≤ I (≤-resp-≈ I refl (refl⟩∘⟨ (ℕ.+-comm (My ∘ g) (Mx ∘ k₄ ∘ g) ○ ⟺ M∘g))
                                 (ι-mono (My ∘ g) (Mx ∘ k₄ ∘ g)))
                               ≤-refl)
        wrB : W (ι ∘ (B ∘ g)) (emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)) 0#
        wrB = within-mono 1+My≤B (within-trans r≤1 wy)
        t₁ = within-·ʳ (ι-nonneg (B ∘ g)) (<⇒≤ (r-pos iₙ)) wrB wq
        t₂ = within-·ˡ (ι-nonneg (B ∘ g)) (<⇒≤ (r-pos iₙ)) wx wr
        t  = within-trans t₁ t₂
        B≤ : (ι ∘ (B ∘ g)) + (ι ∘ (B ∘ g)) ≤ ι ∘ ℕ.suc (P ∘ g)
        B≤ = ≤-resp-≈ I ((refl⟩∘⟨ P∘g) ○ ι-+ (B ∘ g) (B ∘ g))
                        (refl⟩∘⟨ (ℕ.+-sucʳ (P ∘ g) ℕ.zero ○ (refl⟩∘⟨ ℕ.+-zeroʳ (P ∘ g))))
                        (ι-mono (P ∘ g) (ℕ.suc ℕ.zero))
        eq-add : (ι ∘ (B ∘ g)) · 1/[1+ iₙ ] + (ι ∘ (B ∘ g)) · 1/[1+ iₙ ]
               ≈ 1/[1+ iₙ ] · ((ι ∘ (B ∘ g)) + (ι ∘ (B ∘ g)))
        eq-add = solve 2 (λ b e → b :* e :+ b :* e := e :* (b :+ b)) refl _ _
        ε≤ : (ι ∘ (B ∘ g)) · 1/[1+ iₙ ] + (ι ∘ (B ∘ g)) · 1/[1+ iₙ ] ≤ 1/[1+ n ]
        ε≤ = ≤-trans (≤-resp-≈ I (⟺ eq-add) refl ≤-refl) (r-scale n B≤)
        lhs-eq : (emb-arr ∘ (s₁ ∘ ⟨ g , n ⟩)) · (emb-arr ∘ (s₂ ∘ ⟨ g , n ⟩)) ≈ (emb-arr ∘ (s₁ ℚ.· s₂)) ∘ ⟨ g , n ⟩
        lhs-eq = ⟺ (arr-· emb (s₁ ∘ ⟨ g , n ⟩) (s₂ ∘ ⟨ g , n ⟩))
               ○ (refl⟩∘⟨ ⟺ (ℚF.∘-· s₁ s₂ ⟨ g , n ⟩)) ○ sym-assoc
        rhs-eq : (x ∘ K ∘ g) · (y ∘ K ∘ g) ≈ (x · y) ∘ K ∘ g
        rhs-eq = ⟺ (∘-· x y (K ∘ g))
    in within-resp refl lhs-eq (rhs-eq ○ sym-assoc) (within-mono ε≤ t) }

-- Positive case of approx-inv: if 0 < x, x · y ≈ 1, and IsApprox x, then IsApprox y.
private
  approx-inv-pos : ∀ {x y : Γ ⇒ Carrier} → 0# < x → x · y ≈ 1# → IsApprox x → IsApprox y
  approx-inv-pos {Γ} {x} {y} 0<x xy=1 ax =
    ax >>=ᴸ λ k₁ (q , _ , limq) →
    mapᴸ (λ k₂ (M , y<M) →
      let s = inv-seq k₁ k₂ q limq M y<M
          lm = inv-lim k₁ k₂ q limq M y<M
      in s , lim⇒reg lm , lm)
      (IsArchimedean.archimedean archI (y ∘ k₁))
    where
    0<y : 0# < y
    0<y = inv-pos I 0<x xy=1

    module InvStep {Δ₁ Δ₂} (k₁ : Δ₁ ⇒ Γ) (k₂ : Δ₂ ⇒ Δ₁)
                   (q : Δ₁ ×ᶜ N ⇒ Qᶜ) (limq : IsLimit I (emb-arr ∘ q) (x ∘ k₁))
                   (M : Δ₂ ⇒ N) (y<M : (y ∘ k₁) ∘ k₂ < ι ∘ M) where
      K : Δ₂ ⇒ N
      K = ℕ.suc M

      P : Δ₂ ⇒ N
      P = O M ℕ.+ ((K ℕ.· K) ℕ.+ (K ℕ.· K))

      Iₙ : Δ₂ ×ᶜ N ⇒ N
      Iₙ = idx (P ∘ π₁) π₂

      qk : Δ₂ ×ᶜ N ⇒ Qᶜ
      qk = q ∘ ⟨ k₂ ∘ π₁ , Iₙ ⟩

      1/[1+M]<x : 1/[1+ M ] < x ∘ (k₁ ∘ k₂)
      1/[1+M]<x =
        let x′ = x ∘ (k₁ ∘ k₂)
            y′ = y ∘ (k₁ ∘ k₂)
            x′y′=1 : x′ · y′ ≈ 1#
            x′y′=1 = ⟺ (∘-· x y (k₁ ∘ k₂)) ○ (xy=1 ⟩∘⟨refl) ○ ∘-1 _
            rM = 1/[1+ M ]
            y<K : y′ < ι ∘ K
            y<K = <-resp-≈ assoc (⟺ (ι-suc M))
                    (<-trans y<M (<+1 I (ι ∘ M)))
            rMy<1 : rM · y′ < 1#
            rMy<1 = <-resp-≈ refl (IH.*-comm _ _ _ ○ inv-at M) (·-monoˡ-< I (r-pos M) y<K)
            open RS Δ₂
        in <-resp-≈ (solve 3 (λ rM x′ y′ → x′ :* (rM :* y′) := rM :* (x′ :* y′)) refl rM x′ y′
                     ○ IH.*-congˡ _ x′y′=1 ○ IH.*-identityʳ _ _)
                    (IH.*-identityʳ _ _)
                    (·-monoˡ-< I (<-resp-≈ (∘-0 _) refl (<-stable (k₁ ∘ k₂) 0<x)) rMy<1)

      -- P · suc n + n = O M + (2K² + P · n + n)
      idx-ge-O : ∀ {E} (g : E ⇒ Δ₂) (n : E ⇒ N) →
                 idx (P ∘ g) n ≈ O (M ∘ g) ℕ.+ ((((K ∘ g) ℕ.· (K ∘ g)) ℕ.+ ((K ∘ g) ℕ.· (K ∘ g))) ℕ.+ ((P ∘ g) ℕ.· n ℕ.+ n))
      idx-ge-O g n =
        ℕ.+-cong (ℕ.·-sucʳ (P ∘ g) n ○ ℕ.+-comm ((P ∘ g) ℕ.· n) (P ∘ g)) refl
        ○ ℕ.+-assoc (P ∘ g) ((P ∘ g) ℕ.· n) n
        ○ ℕ.+-cong (ℕ.∘-+ (O M) ((K ℕ.· K) ℕ.+ (K ℕ.· K)) g
                    ○ ℕ.+-cong (assoc ○ (refl⟩∘⟨ ℕ.∘-+ M M g))
                               (ℕ.∘-+ (K ℕ.· K) (K ℕ.· K) g ○ ℕ.+-cong (ℕ.∘-· K K g) (ℕ.∘-· K K g)))
                   refl
        ○ ℕ.+-assoc (O (M ∘ g)) _ _

      qk-lb : ∀ {E} (g : E ⇒ Δ₂) (n : E ⇒ N) → 1/[1+ O (M ∘ g) ] < (emb-arr ∘ qk) ∘ ⟨ g , n ⟩
      qk-lb {E} g n =
        let open RS E
            iₙ = idx (P ∘ g) n
            q-eq : (emb-arr ∘ q) ∘ ⟨ k₂ ∘ g , iₙ ⟩ ≈ (emb-arr ∘ qk) ∘ ⟨ g , n ⟩
            q-eq = assoc ○ (refl⟩∘⟨ ⟺ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (idx-at P g n))))) ○ sym-assoc
            close : x ∘ (k₁ ∘ k₂) ∘ g - (emb-arr ∘ qk) ∘ ⟨ g , n ⟩ ≤ 1/[1+ iₙ ]
            close = Within.lower (within-resp refl q-eq (assoc ○ (refl⟩∘⟨ sym-assoc))
                                   (IsLimit.converges limq (k₂ ∘ g) iₙ))
            iₙ≥O : 1/[1+ iₙ ] ≤ 1/[1+ O (M ∘ g) ]
            iₙ≥O = ≤-resp-≈ I (refl⟩∘⟨ ⟺ (idx-ge-O g n)) refl (r-anti (O (M ∘ g)) _)
            rO<x-rO : 1/[1+ O (M ∘ g) ] < x ∘ (k₁ ∘ k₂) ∘ g - 1/[1+ O (M ∘ g) ]
            rO<x-rO = <-resp-≈ (solve 1 (λ r → (r :+ r) :- r := r) refl (1/[1+ O (M ∘ g) ])) refl
                        (+-mono-< (- 1/[1+ O (M ∘ g) ])
                          (<-resp-≈ (assoc ○ ⟺ (r-odd (M ∘ g))) assoc (<-stable g 1/[1+M]<x)))
        in <-≤-trans rO<x-rO
             (≤-resp-≈ I refl (solve 2 (λ xk q → xk :- (xk :- q) := q) refl (x ∘ (k₁ ∘ k₂) ∘ g) ((emb-arr ∘ qk) ∘ ⟨ g , n ⟩))
               (+-mono-≤ I ≤-refl (neg-≤ I (≤-trans close iₙ≥O))))

      0<qk-ℚ : ℚF.0# ℚF.< qk
      0<qk-ℚ = Ordered.hom-reflect isRationals I emb
                 (<-resp-≈ (⟺ (pullˡ (CommutativeRing⇒.preserves-0 emb))) refl
                   (<-resp-≈ refl ((refl⟩∘⟨ η) ○ identityʳ)
                     (<-trans (r-pos (O (M ∘ π₁))) (qk-lb π₁ π₂))))

      s-inv = ℚF.inverse (ℚF.#-inr 0<qk-ℚ)
      s : Δ₂ ×ᶜ N ⇒ Qᶜ
      s = proj₁ s-inv
      s-eq : qk ℚ.· s ≈ ℚ.1#
      s-eq = proj₂ s-inv

      lim : IsLimit I (emb-arr ∘ s) (y ∘ (k₁ ∘ k₂))
      lim = record { converges = λ {E} g n →
        let open RS E
            iₙ = idx (P ∘ g) n
            q-eq : (emb-arr ∘ q) ∘ ⟨ k₂ ∘ g , iₙ ⟩ ≈ emb-arr ∘ (qk ∘ ⟨ g , n ⟩)
            q-eq = assoc ○ (refl⟩∘⟨ ⟺ (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ project₁) (idx-at P g n)))))
            wq : W 1/[1+ iₙ ] (emb-arr ∘ (qk ∘ ⟨ g , n ⟩)) (x ∘ (k₁ ∘ k₂) ∘ g)
            wq = within-resp refl q-eq (assoc ○ (refl⟩∘⟨ sym-assoc))
                   (IsLimit.converges limq (k₂ ∘ g) iₙ)
            sn = emb-arr ∘ (s ∘ ⟨ g , n ⟩)
            qkn = emb-arr ∘ (qk ∘ ⟨ g , n ⟩)
            xk = x ∘ (k₁ ∘ k₂) ∘ g
            yk = y ∘ (k₁ ∘ k₂) ∘ g
            qks=1 : qkn · sn ≈ 1#
            qks=1 = ⟺ (arr-· emb (qk ∘ ⟨ g , n ⟩) (s ∘ ⟨ g , n ⟩))
                  ○ (refl⟩∘⟨ ⟺ (ℚF.∘-· qk s ⟨ g , n ⟩))
                  ○ (refl⟩∘⟨ ((s-eq ⟩∘⟨refl) ○ ℚF.∘-1 ⟨ g , n ⟩))
                  ○ pullˡ (CommutativeRing⇒.preserves-1 emb)
            0<qkn : 0# < qkn
            0<qkn = <-trans (r-pos (O (M ∘ g))) (<-resp-≈ refl assoc (qk-lb g n))
            0<sn : 0# < sn
            0<sn = inv-pos I 0<qkn qks=1
            2K = ι ∘ ((K ∘ g) ℕ.+ (K ∘ g))
            2K-eq : 2K ≈ ι ∘ ℕ.suc (O (M ∘ g))
            2K-eq = refl⟩∘⟨ (ℕ.+-cong assoc assoc ○ ℕ.+-sucʳ _ _ ○ (refl⟩∘⟨ ℕ.+-sucˡ (M ∘ g) (M ∘ g)))
            sn<2K : sn < 2K
            sn<2K =
              let rO = 1/[1+ O (M ∘ g) ]
                  rO·2K : rO · 2K ≈ 1#
                  rO·2K = IH.*-congˡ _ 2K-eq ○ IH.*-comm _ _ _ ○ inv-at (O (M ∘ g))
              in <-resp-≈ (solve 3 (λ sn rO b → (sn :* b) :* rO := sn :* (rO :* b)) refl sn rO 2K
                           ○ IH.*-congˡ _ rO·2K ○ IH.*-identityʳ _ _)
                          (solve 3 (λ sn qkn b → (sn :* b) :* qkn := (qkn :* sn) :* b) refl sn qkn 2K
                           ○ IH.*-congʳ _ qks=1 ○ IH.*-identityˡ _ _)
                          (·-monoˡ-< I (·-pos 0<sn (<-resp-≈ refl (⟺ 2K-eq) (fromℕ-suc-pos I (O (M ∘ g)))))
                            (<-resp-≈ refl assoc (qk-lb g n)))
            y′<K : yk < ι ∘ (K ∘ g)
            y′<K = <-resp-≈ (assoc ○ assoc ○ (refl⟩∘⟨ sym-assoc)) (⟺ (ι-suc (M ∘ g)) ○ (refl⟩∘⟨ sym-assoc))
                     (<-trans (<-stable g y<M) (<-resp-≈ sym-assoc refl (<+1 I (ι ∘ (M ∘ g)))))
            0<y′ : 0# < yk
            0<y′ = <-resp-≈ (∘-0 _) refl (<-stable ((k₁ ∘ k₂) ∘ g) 0<y)
            2K²≤sucP : 2K · (ι ∘ (K ∘ g)) ≤ ι ∘ ℕ.suc (P ∘ g)
            2K²≤sucP = ≤-resp-≈ I
                         (refl⟩∘⟨ (⟺ (ℕ.·-distribʳ (K ∘ g) (K ∘ g) (K ∘ g))) ○ ι-· ((K ∘ g) ℕ.+ (K ∘ g)) (K ∘ g))
                         (refl⟩∘⟨ (ℕ.+-comm _ (ℕ.suc (O (M ∘ g)))
                                   ○ ℕ.+-sucˡ (O (M ∘ g)) _
                                   ○ (refl⟩∘⟨ (ℕ.+-cong (⟺ (assoc ○ (refl⟩∘⟨ ℕ.∘-+ M M g)))
                                                       (⟺ (ℕ.∘-+ (K ℕ.· K) (K ℕ.· K) g ○ ℕ.+-cong (ℕ.∘-· K K g) (ℕ.∘-· K K g)))
                                               ○ ⟺ (ℕ.∘-+ (O M) ((K ℕ.· K) ℕ.+ (K ℕ.· K)) g)))))
                         (ι-mono (((K ∘ g) ℕ.· (K ∘ g)) ℕ.+ ((K ∘ g) ℕ.· (K ∘ g))) (ℕ.suc (O (M ∘ g))))
            sy≤sucP : sn · yk ≤ ι ∘ ℕ.suc (P ∘ g)
            sy≤sucP = ≤-trans (·-monoˡ-≤ (<⇒≤ 0<sn) (<⇒≤ y′<K))
                              (≤-trans (·-monoʳ-≤ (ι-nonneg (K ∘ g)) (<⇒≤ sn<2K)) 2K²≤sucP)
            wsy : W (ι ∘ ℕ.suc (P ∘ g)) (sn · yk) 0#
            wsy = mkWithin (≤-resp-≈ I (solve 1 (λ a → a := a :- con (+ 0)) refl _) refl sy≤sucP)
                           (≤-trans (≤-resp-≈ I (solve 1 (λ a → :- a := con (+ 0) :- a) refl _) refl
                                      (neg-≤ I (0≤-· (<⇒≤ 0<sn) (<⇒≤ 0<y′))))
                                    (≤-resp-≈ I (solve 0 (con (+ 0) := :- con (+ 0)) refl) refl
                                      (ι-nonneg (ℕ.suc (P ∘ g)))))
            t = within-·ˡ (ι-nonneg (ℕ.suc (P ∘ g))) (<⇒≤ (r-pos iₙ)) wsy (within-sym wq)
            ε≤ : (ι ∘ ℕ.suc (P ∘ g)) · 1/[1+ iₙ ] ≤ 1/[1+ n ]
            ε≤ = ≤-resp-≈ I (IH.*-comm _ _ _) refl (r-scale n ≤-refl)
            x′y′=1 : xk · yk ≈ 1#
            x′y′=1 = ⟺ (∘-· x y ((k₁ ∘ k₂) ∘ g)) ○ (xy=1 ⟩∘⟨refl) ○ ∘-1 _
        in within-resp refl sym-assoc sym-assoc
             (within-mono ε≤ (within-resp refl
               (solve 3 (λ sn yk xk → (sn :* yk) :* xk := sn :* (xk :* yk)) refl sn yk xk
                ○ IH.*-congˡ E x′y′=1 ○ IH.*-identityʳ E sn)
               (solve 3 (λ sn yk qkn → (sn :* yk) :* qkn := (qkn :* sn) :* yk) refl sn yk qkn
                ○ IH.*-congʳ E qks=1 ○ IH.*-identityˡ E yk)
               t)) }

    inv-seq : ∀ {Δ₁ Δ₂} (k₁ : Δ₁ ⇒ Γ) (k₂ : Δ₂ ⇒ Δ₁)
              (q : Δ₁ ×ᶜ N ⇒ Qᶜ) (limq : IsLimit I (emb-arr ∘ q) (x ∘ k₁))
              (M : Δ₂ ⇒ N) (y<M : (y ∘ k₁) ∘ k₂ < ι ∘ M) → Δ₂ ×ᶜ N ⇒ Qᶜ
    inv-seq k₁ k₂ q limq M y<M = InvStep.s k₁ k₂ q limq M y<M

    inv-lim : ∀ {Δ₁ Δ₂} (k₁ : Δ₁ ⇒ Γ) (k₂ : Δ₂ ⇒ Δ₁)
              (q : Δ₁ ×ᶜ N ⇒ Qᶜ) (limq : IsLimit I (emb-arr ∘ q) (x ∘ k₁))
              (M : Δ₂ ⇒ N) (y<M : (y ∘ k₁) ∘ k₂ < ι ∘ M) →
              IsLimit I (emb-arr ∘ inv-seq k₁ k₂ q limq M y<M) (y ∘ (k₁ ∘ k₂))
    inv-lim k₁ k₂ q limq M y<M = InvStep.lim k₁ k₂ q limq M y<M

approx-inv : ∀ {x y : Γ ⇒ Carrier} → x # 0# → x · y ≈ 1# → IsApprox x → IsApprox y
approx-inv {Γ} {x} {y} x#0 xy=1 ax = go (to #⇔ x#0)
  where
  go : Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < 0# ∘ e₁ c × 0# ∘ e₂ c < x ∘ e₂ c) → IsApprox y
  go (c , l , r) = IsApprox-glue c neg-case pos-case
    where
    open RS _
    neg-mul : (- (x ∘ e₁ c)) · (- (y ∘ e₁ c)) ≈ 1#
    neg-mul = solve 2 (λ a b → (:- a) :* (:- b) := a :* b) refl _ _
            ○ ⟺ (∘-· x y (e₁ c)) ○ (xy=1 ⟩∘⟨refl) ○ ∘-1 _
    solve-neg : - (- (y ∘ e₁ c)) ≈ y ∘ e₁ c
    solve-neg = solve 1 (λ a → :- (:- a) := a) refl _
    neg-case : IsApprox (y ∘ e₁ c)
    neg-case = IsApprox-resp solve-neg (approx-neg (approx-inv-pos
                 (neg-pos I (<-resp-≈ refl (∘-0 _) l))
                 neg-mul
                 (approx-neg (IsApprox-stable (e₁ c) ax))))
    pos-case : IsApprox (y ∘ e₂ c)
    pos-case = approx-inv-pos
                 (<-resp-≈ (∘-0 _) refl r)
                 (⟺ (∘-· x y (e₂ c)) ○ (xy=1 ⟩∘⟨refl) ○ ∘-1 _)
                 (IsApprox-stable (e₂ c) ax)
