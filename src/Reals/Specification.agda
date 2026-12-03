{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Real numbers objects: the specification (PLAN.md §3.3).
--
-- Three separate predicates on an ordered field object F (M3), in a
-- regular extensive category with a PNNO N and a rationals object ℚ:
--
--   IsArchimedean       ∀ x ∃ n : N. x < n
--   IsCauchyComplete    every regular Cauchy sequence has a limit
--   IsDedekindComplete  every two-sided cut of ℚ has a value
--
-- (and IsRationallyCauchyComplete, for regular sequences of rationals
-- only: all that the initiality of the Cauchy reals uses).
--
-- They are independent: ℝ((ε)) realises every cut of ℚ but is not
-- Archimedean, and a non-Archimedean field can be sequentially Cauchy
-- complete (e.g. an ℵ₁-saturated ultrapower of ℝ, where every Cauchy
-- sequence is eventually constant). For Archimedean fields Dedekind
-- completeness implies Cauchy completeness; the converse holds under
-- countable choice or excluded middle but fails in general, e.g. in
-- sheaves on a space (Johnstone, Elephant D4.7; Mac Lane–Moerdijk VI.8;
-- Lubarsky, MLQ 53 (2007); Lubarsky–Rathjen, Logic and Analysis 1 (2008)).
-- The axioms follow the HoTT book (Univalent Foundations Program 2013),
-- ch. 11: Def. 11.2.1 (cuts), §11.2 (Dedekind reals, terminal among
-- Archimedean ordered fields), §11.3–11.4 (Cauchy reals, comparison).
--
-- Each axiom is the Kripke–Joyal reading at a stage Γ (Logic): ∃ and ∨
-- hold on a cover of Γ, and ∀ ranges over all stages Δ ⇒ Γ. Sequences
-- and cuts are parametrised by the stage (Γ × N ⇒ F, subobjects of
-- Γ × ℚ), so no exponentials or power objects are needed; in a topos
-- this is equivalent to the internal statements.
--
-- Bundles:
--   DedekindReals  Archimedean + Dedekind complete: terminal among
--                  Archimedean ordered fields.
--   CauchyReals    Cauchy complete + every element is a limit of
--                  rationals: initial among Archimedean Cauchy-complete
--                  ordered fields. (Without approximability the Dedekind
--                  reals would qualify, and they need not be initial.)
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Reals.Specification
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno
  using (N; s) renaming (zero to zeroᴺ; suc to sucᴺ)
open import Categories.Object.OrderedField.Naturals regular extensive pnno public
  using (fromℕ-suc-pos; positivesInvertible)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; _⁂_; π₂; project₂; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open CommutativeRing⇒ using (arr)

private
  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- The naturals in an ordered field, and their inverses

module _ (F : OrderedField) where
  private
    module F = OrderedField F

  -- n · 1
  ⌜_⌝ℕ : Γ ⇒ N → Γ ⇒ F.Carrier
  ⌜ n ⌝ℕ = fromℕᴿ F.commutativeRing ∘ n

  -- 1 / (n + 1)
  1/[1+_] : Γ ⇒ N → Γ ⇒ F.Carrier
  1/[1+ n ] = proj₁ (positivesInvertible F) ∘ n

  -- The same as term formers (Categories.Internal.Term), for formulas:
  -- ⟦ ‵⌜ t ⌝ℕ ⟧ and ⟦ ‵1/[1+ t ] ⟧ are ⌜ ⟦ t ⟧ ⌝ℕ and 1/[1+ ⟦ t ⟧ ].
  ‵⌜_⌝ℕ ‵1/[1+_] : ∀ {v} {V : Obj → Set v} → Term V N → Term V F.Carrier
  ‵⌜ n ⌝ℕ = fromℕᴿ F.commutativeRing ⊚ n
  ‵1/[1+ n ] = proj₁ (positivesInvertible F) ⊚ n

  -- 1 / (0 + 1) = 1
  1/[1+0] : 1/[1+ zeroᴺ ] ≈ F.1# {Γ}
  1/[1+0] {Γ} = begin
    ε                                    ≈⟨ H.*-identityˡ ε ⟨
    F.1# F.· ε                           ≈⟨ H.*-congʳ one ⟨
    (ι ∘ s) ∘ zeroᴺ F.· ε                ≈⟨ F.∘-· (ι ∘ s) r zeroᴺ ⟨
    ((ι ∘ s) F.· r) ∘ zeroᴺ              ≈⟨ proj₂ (positivesInvertible F) ⟩∘⟨refl ⟩
    F.1# ∘ zeroᴺ                         ≈⟨ F.∘-1 zeroᴺ ⟩
    F.1#                                 ∎
    where
    module H = CommutativeRingᴬ (F.homRing Γ)
    ι = fromℕᴿ F.commutativeRing
    r = proj₁ (positivesInvertible F)
    ε = r ∘ zeroᴺ {Γ}
    one : (ι ∘ s) ∘ zeroᴺ ≈ F.1#
    one = assoc ○ fromℕᴿ-suc {F.commutativeRing} zeroᴺ
        ○ H.+-congʳ (fromℕᴿ-zero {F.commutativeRing}) ○ H.+-identityˡ F.1#

  -- |a − b| ≤ ε, as two inequalities.
  record Within {Γ} (ε a b : Γ ⇒ F.Carrier) : Set (o ⊔ ℓ ⊔ e) where
    constructor mkWithin
    field
      upper : a F.- b F.≤ ε
      lower : b F.- a F.≤ ε

  ----------------------------------------------------------------------
  -- Archimedean

  record IsArchimedean : Set (o ⊔ ℓ ⊔ e) where
    field
      archimedean : ∀ {Γ} (x : Γ ⇒ F.Carrier) →
                    Locally (λ k → Σ[ n ∈ _ ⇒ N ] x ∘ k F.< ⌜ n ⌝ℕ)

  ----------------------------------------------------------------------
  -- Cauchy completeness (Bishop's regular sequences, as in M1)

  -- |xₘ − xₙ| ≤ 1/(m+1) + 1/(n+1), at every stage over Γ.
  record IsRegular {Γ} (x : Γ ×ᶜ N ⇒ F.Carrier) : Set (o ⊔ ℓ ⊔ e) where
    field
      modulus : ∀ {Δ} (g : Δ ⇒ Γ) (m n : Δ ⇒ N) →
                Within (1/[1+ m ] F.+ 1/[1+ n ]) (x ∘ ⟨ g , m ⟩) (x ∘ ⟨ g , n ⟩)

  -- |xₙ − l| ≤ 1/(n+1).
  record IsLimit {Γ} (x : Γ ×ᶜ N ⇒ F.Carrier) (l : Γ ⇒ F.Carrier) : Set (o ⊔ ℓ ⊔ e) where
    field
      converges : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → Within 1/[1+ n ] (x ∘ ⟨ g , n ⟩) (l ∘ g)

  -- Limits exist locally (internal ∃). In an Archimedean field they are
  -- unique, so they descend to Γ.
  record IsCauchyComplete : Set (o ⊔ ℓ ⊔ e) where
    field
      limit : ∀ {Γ} (x : Γ ×ᶜ N ⇒ F.Carrier) → IsRegular x →
              Locally (λ k → Σ[ l ∈ _ ⇒ F.Carrier ] IsLimit (x ∘ (k ⁂ id)) l)

------------------------------------------------------------------------
-- Predicates that mention a rationals object ℚ

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where
  private
    module ℚ = CommutativeRing ℚ
    module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
    Qᶜ = ℚ.Carrier

  ----------------------------------------------------------------------
  -- Cuts: a pair of subobjects L, U of Γ × ℚ (HoTT book Def. 11.2.1;
  -- Troelstra–van Dalen, Constructivism in Mathematics §5.5; Elephant D4.7)

  record IsCut {Γ} (L U : Sub (Γ ×ᶜ Qᶜ)) : Set (o ⊔ ℓ ⊔ e) where
    field
      inhabitedL : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ L)
      inhabitedU : Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] ⟨ k , q ⟩ ⊩ U)
      -- q ∈ L ⇔ ∃ r > q. r ∈ L, and dually for U.
      roundedL   : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
                   ⟨ g , q ⟩ ⊩ L ⇔
                   Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (q ∘ k ℚo.< r × ⟨ g ∘ k , r ⟩ ⊩ L))
      roundedU   : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) →
                   ⟨ g , q ⟩ ⊩ U ⇔
                   Locally (λ k → Σ[ r ∈ _ ⇒ Qᶜ ] (r ℚo.< q ∘ k × ⟨ g ∘ k , r ⟩ ⊩ U))
      disjoint   : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L → ⟨ g , q ⟩ ⊩ U → IsInitial Δ
      -- q < r → q ∈ L ∨ r ∈ U
      located    : ∀ {Δ} (g : Δ ⇒ Γ) {q r : Δ ⇒ Qᶜ} → q ℚo.< r →
                   Σ[ c ∈ BinaryCover Δ ] (⟨ g ∘ e₁ c , q ∘ e₁ c ⟩ ⊩ L × ⟨ g ∘ e₂ c , r ∘ e₂ c ⟩ ⊩ U)

  module _ (F : OrderedField) where
    private
      module F = OrderedField F

    -- The unique ring map ℚ ⇒ F.
    embed : CommutativeRing⇒ ℚ F.commutativeRing
    embed = IsRationals.hom isRationals F.commutativeRing (positivesInvertible F)

    ⌜_⌝ : Γ ⇒ Qᶜ → Γ ⇒ F.Carrier
    ⌜ q ⌝ = arr embed ∘ q

    -- The same as a term former: ⟦ ‵⌜ t ⌝ ⟧ is ⌜ ⟦ t ⟧ ⌝.
    ‵⌜_⌝ : ∀ {v} {V : Obj → Set v} → Term V Qᶜ → Term V F.Carrier
    ‵⌜ q ⌝ = arr embed ⊚ q

    --------------------------------------------------------------------
    -- Dedekind completeness

    -- x is the value of the cut: L = {q | q < x}, U = {q | x < q}.
    record IsCutValue {Γ} (L U : Sub (Γ ×ᶜ Qᶜ)) (x : Γ ⇒ F.Carrier) : Set (o ⊔ ℓ ⊔ e) where
      field
        lower : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ L ⇔ ⌜ q ⌝ F.< x ∘ g
        upper : ∀ {Δ} (g : Δ ⇒ Γ) (q : Δ ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ U ⇔ x ∘ g F.< ⌜ q ⌝

    record IsDedekindComplete : Set (o ⊔ ℓ ⊔ e) where
      field
        value : ∀ {Γ} (L U : Sub (Γ ×ᶜ Qᶜ)) → IsCut L U →
                Locally (λ k → Σ[ x ∈ _ ⇒ F.Carrier ] IsCutValue ((k ⁂ id) ^* L) ((k ⁂ id) ^* U) x)

    --------------------------------------------------------------------
    -- Rational approximation: every element is a limit of rationals.

    record IsRationallyApproximable : Set (o ⊔ ℓ ⊔ e) where
      field
        approximate : ∀ {Γ} (x : Γ ⇒ F.Carrier) →
                      Locally (λ k → Σ[ q ∈ _ ×ᶜ N ⇒ Qᶜ ]
                        (IsRegular F (arr embed ∘ q) × IsLimit F (arr embed ∘ q) (x ∘ k)))

    --------------------------------------------------------------------
    -- Rational Cauchy completeness: regular sequences of rationals have
    -- limits. Weaker than IsCauchyComplete, and all that initiality of
    -- the Cauchy reals needs of the target field.

    record IsRationallyCauchyComplete : Set (o ⊔ ℓ ⊔ e) where
      field
        limitℚ : ∀ {Γ} (q : Γ ×ᶜ N ⇒ Qᶜ) → IsRegular F (arr embed ∘ q) →
                 Locally (λ k → Σ[ l ∈ _ ⇒ F.Carrier ] IsLimit F ((arr embed ∘ q) ∘ (k ⁂ id)) l)

    cauchy⇒rationally : IsCauchyComplete F → IsRationallyCauchyComplete
    cauchy⇒rationally cc = record { limitℚ = λ q → IsCauchyComplete.limit cc (arr embed ∘ q) }

  ----------------------------------------------------------------------
  -- The bundles

  record DedekindReals : Set (o ⊔ ℓ ⊔ e) where
    field
      orderedField       : OrderedField
      isArchimedean      : IsArchimedean orderedField
      isDedekindComplete : IsDedekindComplete orderedField

    open OrderedField orderedField public

  record CauchyReals : Set (o ⊔ ℓ ⊔ e) where
    field
      orderedField             : OrderedField
      isCauchyComplete         : IsCauchyComplete orderedField
      isRationallyApproximable : IsRationallyApproximable orderedField

    open OrderedField orderedField public
