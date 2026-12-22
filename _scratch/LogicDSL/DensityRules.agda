{-# OPTIONS --without-K --safe #-}

-- Experiment: all of Properties/Density with Rules.agda.  Each fact of
-- arithmetic is stated once with named variables and proved at elements;
-- the logic is do-blocks in which lemmas are used as functions.  The
-- headline results are stated with the library's own Between and Dense, …

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module DensityRules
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
open import Rules regular extensive
import Categories.Object.Reals.Properties.Density regular extensive pnno as O
import DensityDo regular extensive pnno as D

open Category 𝒞
open HomReasoning
open Cover using (cover)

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
  -- Facts: the arithmetic, and what comes from the field and ℕ

  private
    archL : Lemma
    archL = fact (∙ ▹ C) (λ t → ⊤ᶠ ⟹ ∃ᶠ[ n ∶ N ] wkᵗ t <′ ‵ι n)
      λ t _ → mapᴸ (λ _ (n , p) → n , p) (IsArchimedean.archimedean arch t)

    pos : Lemma
    pos = fact (∙ ▹ C ▹ N) (λ X a → (F.‵- X) <′ ‵ι a ⟹ F.‵0 <′ (X F.‵+ ‵ι a))
      λ {Δ} X a p → F.<-resp-≈ Equiv.refl (H.+-congˡ Δ (HP.-‿involutive Δ X) ○ H.+-comm Δ _ X)
                      (OFP.<⇒0<- F p)

    near : Lemma
    near = fact (∙ ▹ C ▹ N)
      (λ z b → F.‵0 <′ z ∧ᶠ (z F.‵+ F.‵1) <′ ‵ι b
             ⟹ ∃ᶠ[ k ∶ N ] (‵ι k <′ (wkᵗ z F.‵+ F.‵1) ∧ᶠ wkᵗ z <′ (‵ι k F.‵+ F.‵1)))
      λ z b (0<z , z<b) → let (c , k , p) = near-ℕ F 0<z z<b in c ▸ (k , p)

    -- with z = X + a and k next to z:  X < (k+1) − a < Y
    stepL : Lemma
    stepL = fact (∙ ▹ C ▹ C ▹ N ▹ N)
      (λ X Y a k → room X Y ∧ᶠ (‵ι k <′ (X F.‵+ ‵ι a F.‵+ F.‵1) ∧ᶠ (X F.‵+ ‵ι a) <′ (‵ι k F.‵+ F.‵1))
                 ⟹ X <′ diff (s ⊚ k) a ∧ᶠ diff (s ⊚ k) a <′ Y)
      λ X Y a k (g , l , r) → D.step F X Y _ a k Equiv.refl g l r

    shrink : Lemma
    shrink = fact (∙ ▹ C ▹ C) (λ a b → room4 a b ⟹ room a (b F.‵- F.‵1 F.‵- F.‵1))
      λ {Δ} a b h → F.<-resp-≈ (H.+-congʳ Δ (OFP.add-sub F _ _) ○ OFP.add-sub F _ _) Equiv.refl
                      (F.+-mono-< (F.- F.1#) (F.+-mono-< (F.- F.1#) h))

    divide : Lemma
    divide = fact (∙ ▹ C ▹ C ▹ N ▹ N ▹ N)
      (λ x y m n₁ n₂ → (x ‵×suc m) <′ diff n₁ n₂ ∧ᶠ diff n₁ n₂ <′ ((y ‵×suc m) F.‵- F.‵1 F.‵- F.‵1)
                     ⟹ splits x y (‵frac n₁ n₂ m) m)
      λ {Δ} x y m n₁ n₂ (l , r) → D.divide isRationals F n₁ n₂ m l
        (F.<-resp-≈ Equiv.refl (H.+-congʳ Δ (OFP.sub-add F _ _) ○ OFP.sub-add F _ _)
          (F.+-mono-< F.1# (F.+-mono-< F.1# r)))

    inverse : Lemma
    inverse = fact (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ ∃ᶠ[ t ∶ C ] ((wkᵗ y F.‵- wkᵗ x) F.‵· t) ≐ F.‵1)
      λ x y p → let t , dt = F.inverse (F.#-inr (OFP.<⇒0<- F p))
                in ⊨-∃-intro {fr = coherent} {Γ = ∙ ▹ C ▹ C} (((v₁ F.‵- v₂) F.‵· v₀) ≐ F.‵1) t dt

    gap : Lemma
    gap = fact (∙ ▹ C ▹ C ▹ C ▹ N)
      (λ x y t m → x <′ y ∧ᶠ (((y F.‵- x) F.‵· t) ≐ F.‵1 ∧ᶠ ‵4× t <′ ‵ι m)
                 ⟹ room4 (x ‵×suc m) (y ‵×suc m))
      λ x y t m (p , dt , h) → D.gap F m p dt h

    drop : Lemma
    drop = fact (∙ ▹ Qᶜ ▹ N ▹ C) (λ q m y → q̂ (q Q.‵+ ‵inv m) <′ y ⟹ q̂ q <′ y)
      λ q m y h → F.<-trans (O.up isRationals F q m) h

    below : Lemma
    below = fact (∙ ▹ C ▹ C) (λ x ε → F.‵0 <′ ε ⟹ (x F.‵- ε) <′ x)
      λ {Δ} x ε h → F.<-resp-≈ (H.+-identityʳ Δ _) (OFP.sub-add F x ε) (OFP.+-monoˡ-< F (x F.- ε) h)

    above : Lemma
    above = fact (∙ ▹ C ▹ C) (λ x ε → F.‵0 <′ ε ⟹ x <′ (x F.‵+ ε))
      λ {Δ} x ε h → F.<-resp-≈ (H.+-identityʳ Δ _) Equiv.refl (OFP.+-monoˡ-< F x h)

  ----------------------------------------------------------------------
  -- The proofs

  private
    between-ℕᵖ : Theorem (∙ ▹ C ▹ C) (λ X Y → room X Y ⟹ betweenF X Y)
    between-ℕᵖ = suppose λ X+2<Y → do
      let X = var 0 ; Y = var 1
      -X<a ← find (get archL (F.‵- X) triv)
      let a = var 2
      0<z  ← get pos X a -X<a
      z<b  ← find (get archL (X F.‵+ ‵ι a F.‵+ F.‵1) triv)
      let b = var 3
      z≈k  ← find (get near (X F.‵+ ‵ι a) b (0<z ,, z<b))
      let k = var 4
      fits ← get stepL X Y a k (X+2<Y ,, z≈k)
      done (give (s ⊚ k) (give a fits))

    betweenT = theorem between-ℕᵖ

    scaledᵖ : Theorem (∙ ▹ C ▹ C ▹ N) (λ x y m → room4 (x ‵×suc m) (y ‵×suc m) ⟹ dense⁺⁺F x y)
    scaledᵖ = suppose λ wide → do
      let x = var 0 ; y = var 1 ; m = var 2
      roomy ← get shrink (x ‵×suc m) (y ‵×suc m) wide
      fits  ← find₂ (get betweenT (x ‵×suc m) ((y ‵×suc m) F.‵- F.‵1 F.‵- F.‵1) roomy)
      let n₁ = var 3 ; n₂ = var 4
      split ← get divide x y m n₁ n₂ fits
      done (give (‵frac n₁ n₂ m) (give m split))

    scaledT = theorem scaledᵖ

    density⁺⁺ᵖ : Theorem (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ dense⁺⁺F x y)
    density⁺⁺ᵖ = suppose λ x<y → do
      let x = var 0 ; y = var 1
      dt    ← find (get inverse x y x<y)
      let t = var 2
      4t<m  ← find (get archL (‵4× t) triv)
      let m = var 3
      wide  ← get gap x y t m (x<y ,, (dt ,, 4t<m))
      dense ← get scaledT x y m wide
      done dense

    ⁺⁺T = theorem density⁺⁺ᵖ

    density⁺ᵖ : Theorem (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ dense⁺F x y)
    density⁺ᵖ = suppose λ x<y → do
      let x = var 0 ; y = var 1
      x<q<y ← find₂ (get ⁺⁺T x y x<y)
      let q = var 2 ; m = var 3
      q⁺<y  ← get drop (q Q.‵+ ‵inv m) m y (sndᵖ x<q<y)
      done (give q (give m (fstᵖ x<q<y ,, q⁺<y)))

    ⁺T = theorem density⁺ᵖ

    densityᵖ : Theorem (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ denseF x y)
    densityᵖ = suppose λ x<y → do
      let x = var 0 ; y = var 1
      x<q<y ← find₂ (get ⁺T x y x<y)
      let q = var 2 ; m = var 3
      q<y   ← get drop q m y (sndᵖ x<q<y)
      done (give q (fstᵖ x<q<y ,, q<y))

    denseT = theorem densityᵖ

    -- (q + 1/(m+1)) − 1/(m+1) = q
    back : ∀ {Ξ} (q : Tmᶠ Ξ Qᶜ) (m : Tmᶠ Ξ N) → ∀ {Δ} (ρ : Env Δ Ξ) →
           q̂ ((q Q.‵+ ‵inv m) Q.‵- ‵inv m) ⟨ ρ ⟩ᵗ ≈ q̂ q ⟨ ρ ⟩ᵗ
    back q m {Δ} ρ = refl⟩∘⟨
      (HQ.+-assoc Δ _ _ _ ○ HQ.+-congˡ Δ (HQ.-‿inverseʳ Δ _) ○ HQ.+-identityʳ Δ _)

    density⁻ᵖ : Theorem (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ dense⁻F x y)
    density⁻ᵖ = suppose λ x<y → do
      let x = var 0 ; y = var 1
      x<q<y ← find₂ (get ⁺T x y x<y)
      let q = var 2 ; m = var 3
      done (give (q Q.‵+ ‵inv m) (give m
        (conv (pairᵖ reflᵖ (law (back q m))) (fstᵖ x<q<y) ,, sndᵖ x<q<y)))

    approx⁻ᵖ : Theorem (∙ ▹ C ▹ C) (λ x ε → F.‵0 <′ ε ⟹ denseF (x F.‵- ε) x)
    approx⁻ᵖ = suppose λ 0<ε → do
      let x = var 0 ; ε = var 1
      x-ε<x ← get below x ε 0<ε
      dense ← find (get denseT (x F.‵- ε) x x-ε<x)
      let q = var 2
      done (give q dense)

    approx⁺ᵖ : Theorem (∙ ▹ C ▹ C) (λ x ε → F.‵0 <′ ε ⟹ denseF x (x F.‵+ ε))
    approx⁺ᵖ = suppose λ 0<ε → do
      let x = var 0 ; ε = var 1
      x<x+ε ← get above x ε 0<ε
      dense ← find (get denseT x (x F.‵+ ε) x<x+ε)
      let q = var 2
      done (give q dense)

  ----------------------------------------------------------------------
  -- The library's statements

  between-ℕ : ∀ {Δ} (X Y : Δ ⇒ C) → X F.+ F.1# F.+ F.1# F.< Y → O.Between F X Y
  between-ℕ X Y g = let (c ▸ p) = sound∃₂ (derivation between-ℕᵖ) ((_ , X) , Y) (g , tt) in c , p

  density⁺⁺ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁺⁺ isRationals F x y
  density⁺⁺ {x = x} {y} p = sound∃₂ (derivation density⁺⁺ᵖ) ((_ , x) , y) (p , tt)

  density⁺ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁺ isRationals F x y
  density⁺ {x = x} {y} p = sound∃₂ (derivation density⁺ᵖ) ((_ , x) , y) (p , tt)

  density⁻ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁻ isRationals F x y
  density⁻ {x = x} {y} p = sound∃₂ (derivation density⁻ᵖ) ((_ , x) , y) (p , tt)

  density : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense isRationals F x y
  density {x = x} {y} p = soundness (derivation densityᵖ) ((_ , x) , y) (p , tt)

  approx⁻ : ∀ {Γ} {x ε : Γ ⇒ C} → F.0# F.< ε → O.Dense isRationals F (x F.- ε) x
  approx⁻ {x = x} {ε} 0<ε =
    mapᴸ (λ k (q , l , r) → q , F.<-resp-≈ (⟺ (F.∘-− x ε k)) Equiv.refl l , r)
         (soundness (derivation approx⁻ᵖ) ((_ , x) , ε) (0<ε , tt))

  approx⁺ : ∀ {Γ} {x ε : Γ ⇒ C} → F.0# F.< ε → O.Dense isRationals F x (x F.+ ε)
  approx⁺ {x = x} {ε} 0<ε =
    mapᴸ (λ k (q , l , r) → q , l , F.<-resp-≈ Equiv.refl (⟺ (F.∘-+ x ε k)) r)
         (soundness (derivation approx⁺ᵖ) ((_ , x) , ε) (0<ε , tt))
