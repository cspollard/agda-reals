{-# OPTIONS --without-K --safe #-}

-- Experiment: all of Properties/Density in the proof language.  The
-- arithmetic is in lemmas, each proved once for any environment; every
-- logical step is a Proof.  The headline results are stated with the
-- library's own Between and Dense, …, so they are the same theorems.

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module ProofDensity
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.List.Base using ([]; _∷_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Theory.Semantics.Core regular extensive using (⊨⇒entails)
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.OrderedField.Naturals regular extensive pnno using (near-ℕ)
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Internal.NaturalNumbers.Recursion cartesian pnno using (N; s)
open import Categories.Object.Reals.Specification regular extensive pnno
open import ProofLang regular extensive
import Categories.Object.Reals.Properties.Density regular extensive pnno as O
import DensityDo regular extensive pnno as D

open Category 𝒞
open HomReasoning
open Cover using (cover)

private
  lem : ∀ {Θ} (a c : Fm Θ) → (∀ {Δ} (ρ : Env Δ Θ) → ρ ⊨ a → ρ ⊨ c) → Lemma
  lem {Θ} a c h = lemma Θ a c (⊨⇒entails a c h)

  -- A proof from one hypothesis, used as a lemma in later proofs.
  thm : ∀ {Θ} (a c : Fm Θ) → Proof Θ (a ∷ []) c → Lemma
  thm a c p = lem a c (λ ρ h → soundness p ρ (h , tt))

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) (F : OrderedField)
         (arch : IsArchimedean F) where
  private
    module F = OrderedField F
    module H (Δ : Obj) = CommutativeRingᴬ (F.homRing Δ)
    module HP (Δ : Obj) = RingProperties (CommutativeRingᴬ.ring (F.homRing Δ))
    module Q = CommutativeRing ℚ
    module HQ (Δ : Obj) = CommutativeRingᴬ (Q.homRing Δ)
    C = F.Carrier
    Qᶜ = Q.Carrier
    rQ = proj₁ (IsRationals.invertible isRationals)

  ----------------------------------------------------------------------
  -- Terms and formulas

    infix 5.5 _<′_
    _<′_ : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    _<′_ = F._‵<_

    ‵ι = ‵⌜_⌝ℕ F
    q̂ = ‵⌜_⌝ isRationals F

    _‵×suc_ : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ N → Tmᶠ Ξ C
    x ‵×suc m = x F.‵· ‵ι (s ⊚ m)

    diff : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ C
    diff n₁ n₂ = ‵ι n₁ F.‵- ‵ι n₂

    ‵inv : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ Qᶜ
    ‵inv m = rQ ⊚ m

    ‵frac : ∀ {Ξ} → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ N → Tmᶠ Ξ Qᶜ
    ‵frac n₁ n₂ m = ((fromℕᴿ ℚ ⊚ n₁) Q.‵- (fromℕᴿ ℚ ⊚ n₂)) Q.‵· ‵inv m

    ‵4× : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C
    ‵4× t = t F.‵+ t F.‵+ t F.‵+ t

    room : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    room a b = (a F.‵+ F.‵1 F.‵+ F.‵1) <′ b

    room4 : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    room4 a b = (a F.‵+ F.‵1 F.‵+ F.‵1 F.‵+ F.‵1 F.‵+ F.‵1) <′ b

    -- ∃ n₁ n₂.  x < n₁ − n₂ < y
    betweenF : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    betweenF x y = ∃ᶠ N (∃ᶠ N
      (wkᵗ (wkᵗ x) <′ diff v₁ v₀ ∧ᶠ diff v₁ v₀ <′ wkᵗ (wkᵗ y)))

    splits : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Tmᶠ Ξ Qᶜ → Tmᶠ Ξ N → Fm Ξ
    splits x y q m = x <′ q̂ q ∧ᶠ q̂ (q Q.‵+ ‵inv m Q.‵+ ‵inv m) <′ y

    dense⁺⁺F dense⁺F dense⁻F denseF : ∀ {Ξ} → Tmᶠ Ξ C → Tmᶠ Ξ C → Fm Ξ
    dense⁺⁺F x y = ∃ᶠ Qᶜ (∃ᶠ N (splits (wkᵗ (wkᵗ x)) (wkᵗ (wkᵗ y)) v₁ v₀))
    dense⁺F x y = ∃ᶠ Qᶜ (∃ᶠ N
      (wkᵗ (wkᵗ x) <′ q̂ v₁ ∧ᶠ q̂ (v₁ Q.‵+ ‵inv v₀) <′ wkᵗ (wkᵗ y)))
    dense⁻F x y = ∃ᶠ Qᶜ (∃ᶠ N
      (wkᵗ (wkᵗ x) <′ q̂ (v₁ Q.‵- ‵inv v₀) ∧ᶠ q̂ v₁ <′ wkᵗ (wkᵗ y)))
    denseF x y = ∃ᶠ Qᶜ (wkᵗ x <′ q̂ v₀ ∧ᶠ q̂ v₀ <′ wkᵗ y)

  ----------------------------------------------------------------------
  -- Lemmas: the arithmetic, and what comes from the field and ℕ

  private
    -- ∃ n. t < n
    archL : Lemma
    archL = lem {∙ ▹ C} ⊤ᶠ (∃ᶠ N (v₁ <′ ‵ι v₀))
      λ { (_ , t) _ → mapᴸ (λ _ (n , p) → n , p) (IsArchimedean.archimedean arch t) }

    pos : Lemma
    pos = lem {∙ ▹ C ▹ N} ((F.‵- var 0) <′ ‵ι (var 1)) (F.‵0 <′ (var 0 F.‵+ ‵ι (var 1)))
      λ { {Δ} ((_ , X) , a) p →
          F.<-resp-≈ Equiv.refl (H.+-congˡ Δ (HP.-‿involutive Δ X) ○ H.+-comm Δ _ X)
            (OFP.<⇒0<- F p) }

    near : Lemma
    near = lem {∙ ▹ C ▹ N}
      (F.‵0 <′ var 0 ∧ᶠ (var 0 F.‵+ F.‵1) <′ ‵ι (var 1))
      (∃ᶠ N (‵ι v₀ <′ (v₂ F.‵+ F.‵1) ∧ᶠ v₂ <′ (‵ι v₀ F.‵+ F.‵1)))
      λ { ((_ , z) , b) (0<z , z<b) → let (c , k , p) = near-ℕ F 0<z z<b in c ▸ (k , p) }

    -- with z = X + a and k next to z:  X < (k+1) − a < Y
    step : Lemma
    step = lem {∙ ▹ C ▹ C ▹ N ▹ N}
      (   room (var 0) (var 1)
      ∧ᶠ (‵ι (var 3) <′ (var 0 F.‵+ ‵ι (var 2) F.‵+ F.‵1)
      ∧ᶠ  (var 0 F.‵+ ‵ι (var 2)) <′ (‵ι (var 3) F.‵+ F.‵1)))
      (  var 0 <′ diff (s ⊚ var 3) (var 2)
      ∧ᶠ diff (s ⊚ var 3) (var 2) <′ var 1)
      λ { ((((_ , X) , Y) , a) , k) (g , l , r) → D.step F X Y _ a k Equiv.refl g l r }

    shrink : Lemma
    shrink = lem {∙ ▹ C ▹ C} (room4 (var 0) (var 1)) (room (var 0) (var 1 F.‵- F.‵1 F.‵- F.‵1))
      λ { {Δ} ((_ , a) , b) h →
          F.<-resp-≈ (H.+-congʳ Δ (OFP.add-sub F _ _) ○ OFP.add-sub F _ _) Equiv.refl
            (F.+-mono-< (F.- F.1#) (F.+-mono-< (F.- F.1#) h)) }

    divide : Lemma
    divide = lem {∙ ▹ C ▹ C ▹ N ▹ N ▹ N}
      (  (var 0 ‵×suc var 2) <′ diff (var 3) (var 4)
      ∧ᶠ diff (var 3) (var 4) <′ ((var 1 ‵×suc var 2) F.‵- F.‵1 F.‵- F.‵1))
      (splits (var 0) (var 1) (‵frac (var 3) (var 4) (var 2)) (var 2))
      λ { {Δ} (((((_ , x) , y) , m) , n₁) , n₂) (l , r) →
          D.divide isRationals F n₁ n₂ m l
            (F.<-resp-≈ Equiv.refl (H.+-congʳ Δ (OFP.sub-add F _ _) ○ OFP.sub-add F _ _)
              (F.+-mono-< F.1# (F.+-mono-< F.1# r))) }

    -- ∃ t. (y − x) t = 1
    inverse : Lemma
    inverse = lem {∙ ▹ C ▹ C} (var 0 <′ var 1)
      (∃ᶠ C (((v₁ F.‵- v₂) F.‵· v₀) ≐ F.‵1))
      λ { ((_ , x) , y) p →
          let t , dt = F.inverse (F.#-inr (OFP.<⇒0<- F p))
          in ⊨-∃-intro {fr = coherent} {Γ = ∙ ▹ C ▹ C} (((v₁ F.‵- v₂) F.‵· v₀) ≐ F.‵1) t dt }

    gap : Lemma
    gap = lem {∙ ▹ C ▹ C ▹ C ▹ N}
      (   var 0 <′ var 1
      ∧ᶠ (((var 1 F.‵- var 0) F.‵· var 2) ≐ F.‵1
      ∧ᶠ  ‵4× (var 2) <′ ‵ι (var 3)))
      (room4 (var 0 ‵×suc var 3) (var 1 ‵×suc var 3))
      λ { ((((_ , x) , y) , t) , m) (p , dt , h) → D.gap F m p dt h }

    -- q + 1/(m+1) < y  ⇒  q < y
    drop : Lemma
    drop = lem {∙ ▹ Qᶜ ▹ N ▹ C} (q̂ (var 0 Q.‵+ ‵inv (var 1)) <′ var 2) (q̂ (var 0) <′ var 2)
      λ { (((_ , q) , m) , y) h → F.<-trans (O.up isRationals F q m) h }

    below : Lemma
    below = lem {∙ ▹ C ▹ C} (F.‵0 <′ var 1) ((var 0 F.‵- var 1) <′ var 0)
      λ { {Δ} ((_ , x) , ε) h → F.<-resp-≈ (H.+-identityʳ Δ _) (OFP.sub-add F x ε)
                                  (OFP.+-monoˡ-< F (x F.- ε) h) }

    above : Lemma
    above = lem {∙ ▹ C ▹ C} (F.‵0 <′ var 1) (var 0 <′ (var 0 F.‵+ var 1))
      λ { {Δ} ((_ , x) , ε) h → F.<-resp-≈ (H.+-identityʳ Δ _) Equiv.refl (OFP.+-monoˡ-< F x h) }

  ----------------------------------------------------------------------
  -- The proofs

  private
    between-ℕᵖ : Proof (∙ ▹ C ▹ C) (room (var 0) (var 1) ∷ []) (betweenF (var 0) (var 1))
    between-ℕᵖ =
      let X = var 0 ; Y = var 1 in
      use archL (_ , (F.‵- X)) triv (
      obtain (hyp 1) let a = var 2 in
      use pos ((_ , X) , a) (hyp 2) (
      use archL (_ , (X F.‵+ ‵ι a F.‵+ F.‵1)) triv (
      obtain (hyp 4) let b = var 3 in
      use near ((_ , X F.‵+ ‵ι a) , b) (hyp 3 ,, hyp 5) (
      obtain (hyp 6) let k = var 4 in
      use step ((((_ , X) , Y) , a) , k) (hyp 0 ,, hyp 7) (
      done (give (s ⊚ k) (give a (hyp 8))))))))

    betweenT : Lemma
    betweenT = thm _ _ between-ℕᵖ

    scaledᵖ : Proof (∙ ▹ C ▹ C ▹ N) (room4 (var 0 ‵×suc var 2) (var 1 ‵×suc var 2) ∷ [])
                    (dense⁺⁺F (var 0) (var 1))
    scaledᵖ =
      let x = var 0 ; y = var 1 ; m = var 2
          a = x ‵×suc m
          b = y ‵×suc m
      in
      use shrink ((_ , a) , b) (hyp 0) (
      use betweenT ((_ , a) , b F.‵- F.‵1 F.‵- F.‵1) (hyp 1) (
      obtain (hyp 2) let n₁ = var 3 in
      obtain (hyp 3) let n₂ = var 4 in
      use divide (((((_ , x) , y) , m) , n₁) , n₂) (hyp 4) (
      done (give (‵frac n₁ n₂ m) (give m (hyp 5))))))

    scaledT : Lemma
    scaledT = thm _ _ scaledᵖ

    density⁺⁺ᵖ : Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (dense⁺⁺F (var 0) (var 1))
    density⁺⁺ᵖ =
      let x = var 0 ; y = var 1 in
      use inverse ((_ , x) , y) (hyp 0) (
      obtain (hyp 1) let t = var 2 in
      use archL (_ , ‵4× t) triv (
      obtain (hyp 3) let m = var 3 in
      use gap ((((_ , x) , y) , t) , m) (hyp 0 ,, (hyp 2 ,, hyp 4)) (
      use scaledT (((_ , x) , y) , m) (hyp 5) (
      done (hyp 6)))))

    ⁺⁺T : Lemma
    ⁺⁺T = thm _ _ density⁺⁺ᵖ

    density⁺ᵖ : Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (dense⁺F (var 0) (var 1))
    density⁺ᵖ =
      let x = var 0 ; y = var 1 in
      use ⁺⁺T ((_ , x) , y) (hyp 0) (
      obtain (hyp 1) let q = var 2 in
      obtain (hyp 2) let m = var 3 in
      use drop (((_ , q Q.‵+ ‵inv m) , m) , y) (sndᵖ (hyp 3)) (
      done (give q (give m (fstᵖ (hyp 3) ,, hyp 4)))))

    ⁺T : Lemma
    ⁺T = thm _ _ density⁺ᵖ

    densityᵖ : Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (denseF (var 0) (var 1))
    densityᵖ =
      let x = var 0 ; y = var 1 in
      use ⁺T ((_ , x) , y) (hyp 0) (
      obtain (hyp 1) let q = var 2 in
      obtain (hyp 2) let m = var 3 in
      use drop (((_ , q) , m) , y) (sndᵖ (hyp 3)) (
      done (give q (fstᵖ (hyp 3) ,, hyp 4))))

    denseT : Lemma
    denseT = thm _ _ densityᵖ

    -- (q + 1/(m+1)) − 1/(m+1) = q
    back : ∀ {Ξ} (q : Tmᶠ Ξ Qᶜ) (m : Tmᶠ Ξ N) → ∀ {Δ} (ρ : Env Δ Ξ) →
           q̂ ((q Q.‵+ ‵inv m) Q.‵- ‵inv m) ⟨ ρ ⟩ᵗ ≈ q̂ q ⟨ ρ ⟩ᵗ
    back q m {Δ} ρ = refl⟩∘⟨
      (HQ.+-assoc Δ _ _ _ ○ HQ.+-congˡ Δ (HQ.-‿inverseʳ Δ _) ○ HQ.+-identityʳ Δ _)

    density⁻ᵖ : Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (dense⁻F (var 0) (var 1))
    density⁻ᵖ =
      let x = var 0 ; y = var 1 in
      use ⁺T ((_ , x) , y) (hyp 0) (
      obtain (hyp 1) let q = var 2 in
      obtain (hyp 2) let m = var 3 in
      done (give (q Q.‵+ ‵inv m) (give m
        (conv (pairᵖ reflᵖ (law (back q m))) (fstᵖ (hyp 3)) ,, sndᵖ (hyp 3)))))

    approx⁻ᵖ : Proof (∙ ▹ C ▹ C) (F.‵0 <′ var 1 ∷ []) (denseF (var 0 F.‵- var 1) (var 0))
    approx⁻ᵖ =
      let x = var 0 ; ε = var 1 in
      use below ((_ , x) , ε) (hyp 0) (
      use denseT ((_ , x F.‵- ε) , x) (hyp 1) (
      done (hyp 2)))

    approx⁺ᵖ : Proof (∙ ▹ C ▹ C) (F.‵0 <′ var 1 ∷ []) (denseF (var 0) (var 0 F.‵+ var 1))
    approx⁺ᵖ =
      let x = var 0 ; ε = var 1 in
      use above ((_ , x) , ε) (hyp 0) (
      use denseT ((_ , x) , x F.‵+ ε) (hyp 1) (
      done (hyp 2)))

  private
    -- One restriction after another is one, on either side of <.
    assocˡ : ∀ {Γ A B} {x : Γ ⇒ C} {c : A ⇒ Γ} {d : B ⇒ A} {t : B ⇒ C} →
             (x ∘ c) ∘ d F.< t → x ∘ (c ∘ d) F.< t
    assocˡ = F.<-resp-≈ assoc Equiv.refl

    assocʳ : ∀ {Γ A B} {y : Γ ⇒ C} {c : A ⇒ Γ} {d : B ⇒ A} {t : B ⇒ C} →
             t F.< (y ∘ c) ∘ d → t F.< y ∘ (c ∘ d)
    assocʳ = F.<-resp-≈ Equiv.refl assoc

  ----------------------------------------------------------------------
  -- The library's statements.  A nested ∃ reads as two Locally; the
  -- library puts both witnesses on one cover, so they are flattened.

  private
    q̂ᵐ = ⌜_⌝ isRationals F

    -- the reading of dense⁺⁺F at elements, two covers deep
    Nested : ∀ {Γ} (x y : Γ ⇒ C) → Set _
    Nested x y = Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] Locally (λ j → Σ[ m ∈ _ ⇒ N ]
      ((x ∘ k) ∘ j F.< q̂ᵐ (q ∘ j) ×
       q̂ᵐ ((q ∘ j) Q.+ (rQ ∘ m) Q.+ (rQ ∘ m)) F.< (y ∘ k) ∘ j)))

    flat : ∀ {Γ} {x y : Γ ⇒ C} → Nested x y → O.Dense⁺⁺ isRationals F x y
    flat {x = x} {y} (c ▸ (q , (d ▸ (m , l , r)))) =
      c ⊙ d ▸ (q ∘ cover d , m , assocˡ {x = x} l , assocʳ {y = y} r)

    Nested⁺ Nested⁻ : ∀ {Γ} (x y : Γ ⇒ C) → Set _
    Nested⁺ x y = Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] Locally (λ j → Σ[ m ∈ _ ⇒ N ]
      ((x ∘ k) ∘ j F.< q̂ᵐ (q ∘ j) × q̂ᵐ ((q ∘ j) Q.+ (rQ ∘ m)) F.< (y ∘ k) ∘ j)))
    Nested⁻ x y = Locally (λ k → Σ[ q ∈ _ ⇒ Qᶜ ] Locally (λ j → Σ[ m ∈ _ ⇒ N ]
      ((x ∘ k) ∘ j F.< q̂ᵐ ((q ∘ j) Q.- (rQ ∘ m)) × q̂ᵐ (q ∘ j) F.< (y ∘ k) ∘ j)))

    flat⁺ : ∀ {Γ} {x y : Γ ⇒ C} → Nested⁺ x y → O.Dense⁺ isRationals F x y
    flat⁺ {x = x} {y} (c ▸ (q , (d ▸ (m , l , r)))) =
      c ⊙ d ▸ (q ∘ cover d , m , assocˡ {x = x} l , assocʳ {y = y} r)

    flat⁻ : ∀ {Γ} {x y : Γ ⇒ C} → Nested⁻ x y → O.Dense⁻ isRationals F x y
    flat⁻ {x = x} {y} (c ▸ (q , (d ▸ (m , l , r)))) =
      c ⊙ d ▸ (q ∘ cover d , m , assocˡ {x = x} l , assocʳ {y = y} r)

    Nestedⁿ : ∀ {Γ} (X Y : Γ ⇒ C) → Set _
    Nestedⁿ X Y = Locally (λ k → Σ[ n₁ ∈ _ ⇒ N ] Locally (λ j → Σ[ n₂ ∈ _ ⇒ N ]
      ((X ∘ k) ∘ j F.< fromℕᴿ F.commutativeRing ∘ (n₁ ∘ j) F.- fromℕᴿ F.commutativeRing ∘ n₂ ×
       fromℕᴿ F.commutativeRing ∘ (n₁ ∘ j) F.- fromℕᴿ F.commutativeRing ∘ n₂ F.< (Y ∘ k) ∘ j)))

    flatⁿ : ∀ {Γ} {X Y : Γ ⇒ C} → Nestedⁿ X Y → O.Between F X Y
    flatⁿ {X = X} {Y} (c ▸ (n₁ , (d ▸ (n₂ , l , r)))) =
      c ⊙ d , n₁ ∘ cover d , n₂ , assocˡ {x = X} l , assocʳ {y = Y} r

  between-ℕ : ∀ {Δ} (X Y : Δ ⇒ C) → X F.+ F.1# F.+ F.1# F.< Y → O.Between F X Y
  between-ℕ X Y g = flatⁿ (soundness between-ℕᵖ ((_ , X) , Y) (g , tt))

  density⁺⁺ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁺⁺ isRationals F x y
  density⁺⁺ {x = x} {y} p = flat (soundness density⁺⁺ᵖ ((_ , x) , y) (p , tt))

  density⁺ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁺ isRationals F x y
  density⁺ {x = x} {y} p = flat⁺ (soundness density⁺ᵖ ((_ , x) , y) (p , tt))

  density⁻ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁻ isRationals F x y
  density⁻ {x = x} {y} p = flat⁻ (soundness density⁻ᵖ ((_ , x) , y) (p , tt))

  density : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense isRationals F x y
  density {x = x} {y} p = soundness densityᵖ ((_ , x) , y) (p , tt)

  approx⁻ : ∀ {Γ} {x ε : Γ ⇒ C} → F.0# F.< ε → O.Dense isRationals F (x F.- ε) x
  approx⁻ {x = x} {ε} 0<ε =
    mapᴸ (λ k (q , l , r) → q , F.<-resp-≈ (⟺ (F.∘-− x ε k)) Equiv.refl l , r)
         (soundness approx⁻ᵖ ((_ , x) , ε) (0<ε , tt))

  approx⁺ : ∀ {Γ} {x ε : Γ ⇒ C} → F.0# F.< ε → O.Dense isRationals F x (x F.+ ε)
  approx⁺ {x = x} {ε} 0<ε =
    mapᴸ (λ k (q , l , r) → q , l , F.<-resp-≈ Equiv.refl (⟺ (F.∘-+ x ε k)) r)
         (soundness approx⁺ᵖ ((_ , x) , ε) (0<ε , tt))
