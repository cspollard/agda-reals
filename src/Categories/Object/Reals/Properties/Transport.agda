{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Transport along an isomorphism of ordered fields.
--
-- For F ≅ᴼ G (from : F ⇒ G, to : G ⇒ F, inverse arrows), `from`
-- preserves and reflects <, hence preserves ≤, Within and limits, and
-- commutes with the embedding of ℚ. So rational approximability and
-- Dedekind completeness carry over from F to G.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Properties.Transport
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (cancelˡ)

open import Categories.Internal.Logic regular extensive
open import Categories.Object.OrderedField regular extensive
open import Categories.Object.NaturalNumbers.Recursion cartesian pnno using (N; s)
open import Categories.Object.NumberObjects cartesian pnno
  using (IsRationals; PositivesInvertible-⇒; fromℕᴿ; arr-+; arr-neg)
open import Categories.Object.Reals.Specification regular extensive pnno
open import Categories.Object.Reals.Properties.Cauchy regular extensive pnno
  using (limit-resp; regular-transfer)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno using (within-resp)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian) using () renaming (_×_ to _×ᶜ_)
open Equivalence using (to; from)
open CommutativeRing⇒ using (arr)

module _ {F G : OrderedField} (iso : F ≅ᴼ G) where
  private
    module F = OrderedField F
    module G = OrderedField G
    module GH (Δ : Obj) = CommutativeRingᴬ (G.homRing Δ)
    f = _≅ᴼ_.from iso
    g = _≅ᴼ_.to iso
    module f = OrderedField⇒ f
    module g = OrderedField⇒ g

    -- g (f a) = a and f (g b) = b
    gf : ∀ {Γ} (a : Γ ⇒ F.Carrier) → g.arr ∘ f.arr ∘ a ≈ a
    gf a = cancelˡ (_≅ᴼ_.isoˡ iso)

    fg : ∀ {Γ} (b : Γ ⇒ G.Carrier) → f.arr ∘ g.arr ∘ b ≈ b
    fg b = cancelˡ (_≅ᴼ_.isoʳ iso)

  reflects-< : ∀ {Γ} {a b : Γ ⇒ F.Carrier} → f.arr ∘ a G.< f.arr ∘ b → a F.< b
  reflects-< p = F.<-resp-≈ (gf _) (gf _) (g.preserves-< p)

  preserves-≤ : ∀ {Γ} {a b : Γ ⇒ F.Carrier} → a F.≤ b → f.arr ∘ a G.≤ f.arr ∘ b
  preserves-≤ (F.mk≤ r) = G.mk≤ λ h p → r h (reflects-< (G.<-resp-≈ assoc assoc p))

  -- Ring maps preserve 1/(n+1) (no inverse needed).
  preserves-1/ : ∀ {Γ} (n : Γ ⇒ N) → f.arr ∘ 1/[1+_] F n ≈ 1/[1+_] G n
  preserves-1/ {Γ} n = sym-assoc ○ G.inverse-unique (M r′ inv′) (M _ (proj₂ (positivesInvertible G)))
    where
    r′ = proj₁ (PositivesInvertible-⇒ f.ring⇒ (positivesInvertible F))
    inv′ = proj₂ (PositivesInvertible-⇒ f.ring⇒ (positivesInvertible F))
    ι = fromℕᴿ G.commutativeRing
    M : ∀ (r : N ⇒ G.Carrier) → (ι ∘ s) G.· r ≈ G.1# → (ι ∘ s ∘ n) G.· (r ∘ n) ≈ G.1#
    M r p = GH.*-congʳ Γ sym-assoc ○ ⟺ (G.∘-· (ι ∘ s) r n) ○ (p ⟩∘⟨refl) ○ G.∘-1 n

  private
    arr-sub : ∀ {Γ} (a b : Γ ⇒ F.Carrier) → f.arr ∘ (a F.- b) ≈ f.arr ∘ a G.- f.arr ∘ b
    arr-sub {Γ} a b = arr-+ f.ring⇒ a (F.- b) ○ GH.+-congˡ Γ (arr-neg f.ring⇒ b)

  preserves-within : ∀ {Γ} {ε a b : Γ ⇒ F.Carrier} → Within F ε a b →
                     Within G (f.arr ∘ ε) (f.arr ∘ a) (f.arr ∘ b)
  preserves-within w = mkWithin
    (≤-resp-≈ G (arr-sub _ _) refl (preserves-≤ (Within.upper w)))
    (≤-resp-≈ G (arr-sub _ _) refl (preserves-≤ (Within.lower w)))

  preserves-limit : ∀ {Γ} {x : Γ ×ᶜ N ⇒ F.Carrier} {l : Γ ⇒ F.Carrier} →
                    IsLimit F x l → IsLimit G (f.arr ∘ x) (f.arr ∘ l)
  preserves-limit lim = record { converges = λ h n →
    within-resp G (preserves-1/ n) sym-assoc sym-assoc (preserves-within (IsLimit.converges lim h n)) }

  module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where
    private
      ⌜_⌝F = ⌜_⌝ isRationals F
      ⌜_⌝G = ⌜_⌝ isRationals G

    preserves-⌜⌝ : ∀ {Γ} (q : Γ ⇒ CommutativeRing.Carrier ℚ) → f.arr ∘ ⌜ q ⌝F ≈ ⌜ q ⌝G
    preserves-⌜⌝ q = sym-assoc
      ○ (IsRationals.unique isRationals (f.ring⇒ ∘⇒ embed isRationals F) (embed isRationals G) ⟩∘⟨refl)

    approximable-transport : IsRationallyApproximable isRationals F → IsRationallyApproximable isRationals G
    approximable-transport ap = record { approximate = λ x →
      mapᴸ (λ k (q , reg , lim) →
              q , regular-transfer isRationals F G reg
                , limit-resp G (preserves-⌜⌝ q) ((refl⟩∘⟨ assoc) ○ fg _) (preserves-limit lim))
           (IsRationallyApproximable.approximate ap (g.arr ∘ x)) }

    dedekind-transport : IsDedekindComplete isRationals F → IsDedekindComplete isRationals G
    dedekind-transport dc = record { value = λ L U cut →
      mapᴸ (λ k (x , cv) → f.arr ∘ x , record
             { lower = λ h q → mk⇔
                 (λ p → G.<-resp-≈ (preserves-⌜⌝ q) sym-assoc (f.preserves-< (to (IsCutValue.lower cv h q) p)))
                 (λ p → from (IsCutValue.lower cv h q)
                          (reflects-< (G.<-resp-≈ (⟺ (preserves-⌜⌝ q)) assoc p)))
             ; upper = λ h q → mk⇔
                 (λ p → G.<-resp-≈ sym-assoc (preserves-⌜⌝ q) (f.preserves-< (to (IsCutValue.upper cv h q) p)))
                 (λ p → from (IsCutValue.upper cv h q)
                          (reflects-< (G.<-resp-≈ assoc (⟺ (preserves-⌜⌝ q)) p)))
             })
           (IsDedekindComplete.value dc L U cut) }
