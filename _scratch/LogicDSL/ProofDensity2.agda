{-# OPTIONS --without-K --safe #-}

-- ProofDensity.agda again, with named binders, two-witness adapters
-- from one lemma, and lemma statements generated from the element-level
-- lemmas.  Experiment: all of Properties/Density in the proof language.  The
-- arithmetic is in lemmas, each proved once for any environment; every
-- logical step is a Proof.  The headline results are stated with the
-- library's own Between and Dense, …, so they are the same theorems.

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module ProofDensity2
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Bool.Base using (if_then_else_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Theory.Semantics.Core regular extensive using (⊨⇒entails)
open import Categories.Object.OrderedField regular extensive
import Categories.Object.OrderedField.Properties regular extensive as OFP
open import Categories.Object.OrderedField.Naturals regular extensive pnno using (near-ℕ)
open import Categories.Object.NumberObjects cartesian pnno
open import Categories.Internal.NaturalNumbers.Recursion cartesian pnno using (N; s) renaming (zero to zeroᴺ)
open import Categories.Object.Reals.Specification regular extensive pnno
open import ProofNamed regular extensive
open import Generate
import Categories.Object.Reals.Properties.Density regular extensive pnno as O
import DensityDo regular extensive pnno as D

open Category 𝒞
open HomReasoning
open Cover using (cover)

private
  lem : ∀ {Θ} (a c : Fm Θ) → (∀ {Δ} (ρ : Env Δ Θ) → ρ ⊨ a → ρ ⊨ c) → Lemma
  lem {Θ} a c h = lemma Θ a c (⊨⇒entails a c h)

  -- A proof from one hypothesis, used as a lemma in later proofs.
  thm : ∀ {Θ} (a c : Fm Θ) → (Hyp 0 → Proof Θ (a ∷ []) c) → Lemma
  thm a c p = lem a c (λ ρ h → soundness (p (hyp 0)) ρ (h , tt))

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
  -- Reading the generated syntax

  private
    ⟦_⟧ˢ : Sort → Obj
    ⟦ cˢ ⟧ˢ = C
    ⟦ nˢ ⟧ˢ = N
    ⟦ qˢ ⟧ˢ = Qᶜ

    ctxOf : List Sort → Ctx
    ctxOf []       = ∙
    ctxOf (s ∷ ss) = ctxOf ss ▹ ⟦ s ⟧ˢ

    -- Ill-sorted input reads as a constant; the proof then fails to check.
    dflt : ∀ {Ξ} s → Tmᶠ Ξ ⟦ s ⟧ˢ
    dflt cˢ = F.‵0
    dflt nˢ = ‵! zeroᴺ
    dflt qˢ = Q.‵0

    cast : ∀ {Ξ} s s′ → Tmᶠ Ξ ⟦ s ⟧ˢ → Tmᶠ Ξ ⟦ s′ ⟧ˢ
    cast cˢ cˢ t = t
    cast nˢ nˢ t = t
    cast qˢ qˢ t = t
    cast _  s′ _ = dflt s′

    ref : ∀ ss → ℕ → ∀ s → Tmᶠ (ctxOf ss) ⟦ s ⟧ˢ
    ref []        l s = dflt s
    ref (s′ ∷ ss) l s = if l ≡ᵇ length ss then cast s′ s v₀ else wkᵗ (ref ss l s)

    at : List Sort → ℕ → Sort
    at []       l = cˢ
    at (s ∷ ss) l = if l ≡ᵇ length ss then s else at ss l

    sortᵉ : List Sort → Ex → Sort
    sortᵉ ss (varᵉ l)    = at ss l
    sortᵉ ss (qaddᵉ _ _) = qˢ
    sortᵉ ss (qsubᵉ _ _) = qˢ
    sortᵉ ss (invᵉ _)    = qˢ
    sortᵉ ss (fracᵉ _ _ _) = qˢ
    sortᵉ ss (sucᵉ _)    = nˢ
    sortᵉ ss _           = cˢ

    ex : ∀ ss → Ex → ∀ s → Tmᶠ (ctxOf ss) ⟦ s ⟧ˢ
    ex ss (varᵉ l)    s  = ref ss l s
    ex ss (addᵉ a b)  cˢ = ex ss a cˢ F.‵+ ex ss b cˢ
    ex ss (subᵉ a b)  cˢ = ex ss a cˢ F.‵- ex ss b cˢ
    ex ss (mulᵉ a b)  cˢ = ex ss a cˢ F.‵· ex ss b cˢ
    ex ss (negᵉ a)    cˢ = F.‵- ex ss a cˢ
    ex ss zeroᵉ       cˢ = F.‵0
    ex ss oneᵉ        cˢ = F.‵1
    ex ss (ιᵉ n)      cˢ = ‵ι (ex ss n nˢ)
    ex ss (hatᵉ q)    cˢ = q̂ (ex ss q qˢ)
    ex ss (sucᵉ n)    nˢ = s ⊚ ex ss n nˢ
    ex ss (qaddᵉ a b) qˢ = ex ss a qˢ Q.‵+ ex ss b qˢ
    ex ss (qsubᵉ a b) qˢ = ex ss a qˢ Q.‵- ex ss b qˢ
    ex ss (invᵉ m)    qˢ = ‵inv (ex ss m nˢ)
    ex ss (fracᵉ a b m) qˢ = ‵frac (ex ss a nˢ) (ex ss b nˢ) (ex ss m nˢ)
    ex ss _           s  = dflt s

    pr : ∀ ss → Pr → Fm (ctxOf ss)
    pr ss topᵉ       = ⊤ᶠ
    pr ss (ltᵉ a b)  = ex ss a cˢ <′ ex ss b cˢ
    pr ss (eqᵉ a b)  = ex ss a (sortᵉ ss a) ≐ ex ss b (sortᵉ ss a)
    pr ss (andᵉ p q) = pr ss p ∧ᶠ pr ss q

    gen : ∀ ss a c → (∀ {Δ} (ρ : Env Δ (ctxOf ss)) → ρ ⊨ pr ss a → ρ ⊨ pr ss c) → Lemma
    gen ss a c h = lem (pr ss a) (pr ss c) h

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

    stepG : Lemma
    stepG = generate gen (D.step F)

    shrink : Lemma
    shrink = lem {∙ ▹ C ▹ C} (room4 (var 0) (var 1)) (room (var 0) (var 1 F.‵- F.‵1 F.‵- F.‵1))
      λ { {Δ} ((_ , a) , b) h →
          F.<-resp-≈ (H.+-congʳ Δ (OFP.add-sub F _ _) ○ OFP.add-sub F _ _) Equiv.refl
            (F.+-mono-< (F.- F.1#) (F.+-mono-< (F.- F.1#) h)) }

    -- x < y − 1 − 1  ⇒  x + 1 + 1 < y: divideG states it the second way
    raise : Lemma
    raise = lem {∙ ▹ C ▹ C} (var 0 <′ (var 1 F.‵- F.‵1 F.‵- F.‵1)) ((var 0 F.‵+ F.‵1 F.‵+ F.‵1) <′ var 1)
      λ { {Δ} ((_ , a) , b) r →
          F.<-resp-≈ Equiv.refl (H.+-congʳ Δ (OFP.sub-add F _ _) ○ OFP.sub-add F _ _)
            (F.+-mono-< F.1# (F.+-mono-< F.1# r)) }

    divideG : Lemma
    divideG = generate gen (D.divide isRationals F)

    -- ∃ t. (y − x) t = 1
    inverse : Lemma
    inverse = lem {∙ ▹ C ▹ C} (var 0 <′ var 1)
      (∃ᶠ C (((v₁ F.‵- v₂) F.‵· v₀) ≐ F.‵1))
      λ { ((_ , x) , y) p →
          let t , dt = F.inverse (F.#-inr (OFP.<⇒0<- F p))
          in ⊨-∃-intro {fr = coherent} {Γ = ∙ ▹ C ▹ C} (((v₁ F.‵- v₂) F.‵· v₀) ≐ F.‵1) t dt }

    gapG : Lemma
    gapG = generate gen (D.gap F)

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
    between-ℕᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (room (var 0) (var 1) ∷ []) (betweenF (var 0) (var 1))
    between-ℕᵖ gap2 =
      let X = var 0 ; Y = var 1 in
      useⁿ archL (_ , (F.‵- X)) triv λ ∃a →
      obtainⁿ ∃a λ -X<a → let a = var 2 in
      useⁿ pos ((_ , X) , a) -X<a λ 0<z →
      useⁿ archL (_ , (X F.‵+ ‵ι a F.‵+ F.‵1)) triv λ ∃b →
      obtainⁿ ∃b λ z<b → let b = var 3 in
      useⁿ near ((_ , X F.‵+ ‵ι a) , b) (0<z ,, z<b) λ ∃k →
      obtainⁿ ∃k λ z≈k → let k = var 4 in
      useⁿ stepG (((((_ , X) , Y) , X F.‵+ ‵ι a) , a) , k) (reflᵖ ,, (gap2 ,, z≈k)) λ X<k-a<Y →
      done (give (s ⊚ k) (give a X<k-a<Y))

    betweenT : Lemma
    betweenT = thm _ _ between-ℕᵖ

    scaledᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C ▹ N) (room4 (var 0 ‵×suc var 2) (var 1 ‵×suc var 2) ∷ [])
                            (dense⁺⁺F (var 0) (var 1))
    scaledᵖ gap4 =
      let x = var 0 ; y = var 1 ; m = var 2
          a = x ‵×suc m
          b = y ‵×suc m
      in
      useⁿ shrink ((_ , a) , b) gap4 λ gap2 →
      useⁿ betweenT ((_ , a) , b F.‵- F.‵1 F.‵- F.‵1) gap2 λ ∃n₁ →
      obtainⁿ ∃n₁ λ ∃n₂ → let n₁ = var 3 in
      obtainⁿ ∃n₂ λ a<n<b → let n₂ = var 4 in
      useⁿ raise ((_ , diff n₁ n₂) , y ‵×suc m) (sndᵖ a<n<b) λ n+2<b →
      useⁿ divideG (((((_ , x) , y) , n₁) , n₂) , m) (fstᵖ a<n<b ,, n+2<b) λ x<q<y →
      done (give (‵frac n₁ n₂ m) (give m x<q<y))

    scaledT : Lemma
    scaledT = thm _ _ scaledᵖ

    density⁺⁺ᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (dense⁺⁺F (var 0) (var 1))
    density⁺⁺ᵖ x<y =
      let x = var 0 ; y = var 1 in
      useⁿ inverse ((_ , x) , y) x<y λ ∃t →
      obtainⁿ ∃t λ dt → let t = var 2 in
      useⁿ archL (_ , ‵4× t) triv λ ∃m →
      obtainⁿ ∃m λ 4t<m → let m = var 3 in
      useⁿ gapG ((((_ , x) , y) , t) , m) (x<y ,, (dt ,, 4t<m)) λ wide →
      useⁿ scaledT (((_ , x) , y) , m) wide λ dense →
      done dense

    ⁺⁺T : Lemma
    ⁺⁺T = thm _ _ density⁺⁺ᵖ

    density⁺ᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (dense⁺F (var 0) (var 1))
    density⁺ᵖ x<y =
      let x = var 0 ; y = var 1 in
      useⁿ ⁺⁺T ((_ , x) , y) x<y λ ∃q →
      obtainⁿ ∃q λ ∃m → let q = var 2 in
      obtainⁿ ∃m λ x<q<y → let m = var 3 in
      useⁿ drop (((_ , q Q.‵+ ‵inv m) , m) , y) (sndᵖ x<q<y) λ q+<y →
      done (give q (give m (fstᵖ x<q<y ,, q+<y)))

    ⁺T : Lemma
    ⁺T = thm _ _ density⁺ᵖ

    densityᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (denseF (var 0) (var 1))
    densityᵖ x<y =
      let x = var 0 ; y = var 1 in
      useⁿ ⁺T ((_ , x) , y) x<y λ ∃q →
      obtainⁿ ∃q λ ∃m → let q = var 2 in
      obtainⁿ ∃m λ x<q<y → let m = var 3 in
      useⁿ drop (((_ , q) , m) , y) (sndᵖ x<q<y) λ q<y →
      done (give q (fstᵖ x<q<y ,, q<y))

    denseT : Lemma
    denseT = thm _ _ densityᵖ

    -- (q + 1/(m+1)) − 1/(m+1) = q
    back : ∀ {Ξ} (q : Tmᶠ Ξ Qᶜ) (m : Tmᶠ Ξ N) → ∀ {Δ} (ρ : Env Δ Ξ) →
           q̂ ((q Q.‵+ ‵inv m) Q.‵- ‵inv m) ⟨ ρ ⟩ᵗ ≈ q̂ q ⟨ ρ ⟩ᵗ
    back q m {Δ} ρ = refl⟩∘⟨
      (HQ.+-assoc Δ _ _ _ ○ HQ.+-congˡ Δ (HQ.-‿inverseʳ Δ _) ○ HQ.+-identityʳ Δ _)

    density⁻ᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (var 0 <′ var 1 ∷ []) (dense⁻F (var 0) (var 1))
    density⁻ᵖ x<y =
      let x = var 0 ; y = var 1 in
      useⁿ ⁺T ((_ , x) , y) x<y λ ∃q →
      obtainⁿ ∃q λ ∃m → let q = var 2 in
      obtainⁿ ∃m λ x<q<y → let m = var 3 in
      done (give (q Q.‵+ ‵inv m) (give m
        (conv (pairᵖ reflᵖ (law (back q m))) (fstᵖ x<q<y) ,, sndᵖ x<q<y)))

    approx⁻ᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (F.‵0 <′ var 1 ∷ []) (denseF (var 0 F.‵- var 1) (var 0))
    approx⁻ᵖ 0<ε =
      let x = var 0 ; ε = var 1 in
      useⁿ below ((_ , x) , ε) 0<ε λ x-ε<x →
      useⁿ denseT ((_ , x F.‵- ε) , x) x-ε<x λ dense →
      done dense

    approx⁺ᵖ : Hyp 0 → Proof (∙ ▹ C ▹ C) (F.‵0 <′ var 1 ∷ []) (denseF (var 0) (var 0 F.‵+ var 1))
    approx⁺ᵖ 0<ε =
      let x = var 0 ; ε = var 1 in
      useⁿ above ((_ , x) , ε) 0<ε λ x<x+ε →
      useⁿ denseT ((_ , x) , x F.‵+ ε) x<x+ε λ dense →
      done dense

  ----------------------------------------------------------------------
  -- The library's statements.  sound∃₂ reads the two witnesses with one
  -- cover, as the library states them.

  between-ℕ : ∀ {Δ} (X Y : Δ ⇒ C) → X F.+ F.1# F.+ F.1# F.< Y → O.Between F X Y
  between-ℕ X Y g =
    let (c ▸ p) = sound∃₂ (between-ℕᵖ (hyp 0)) ((_ , X) , Y) (g , tt)
    in c , p

  density⁺⁺ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁺⁺ isRationals F x y
  density⁺⁺ {x = x} {y} p = sound∃₂ (density⁺⁺ᵖ (hyp 0)) ((_ , x) , y) (p , tt)

  density⁺ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁺ isRationals F x y
  density⁺ {x = x} {y} p = sound∃₂ (density⁺ᵖ (hyp 0)) ((_ , x) , y) (p , tt)

  density⁻ : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense⁻ isRationals F x y
  density⁻ {x = x} {y} p = sound∃₂ (density⁻ᵖ (hyp 0)) ((_ , x) , y) (p , tt)

  density : ∀ {Γ} {x y : Γ ⇒ C} → x F.< y → O.Dense isRationals F x y
  density {x = x} {y} p = soundness (densityᵖ (hyp 0)) ((_ , x) , y) (p , tt)

  approx⁻ : ∀ {Γ} {x ε : Γ ⇒ C} → F.0# F.< ε → O.Dense isRationals F (x F.- ε) x
  approx⁻ {x = x} {ε} 0<ε =
    mapᴸ (λ k (q , l , r) → q , F.<-resp-≈ (⟺ (F.∘-− x ε k)) Equiv.refl l , r)
         (soundness (approx⁻ᵖ (hyp 0)) ((_ , x) , ε) (0<ε , tt))

  approx⁺ : ∀ {Γ} {x ε : Γ ⇒ C} → F.0# F.< ε → O.Dense isRationals F x (x F.+ ε)
  approx⁺ {x = x} {ε} 0<ε =
    mapᴸ (λ k (q , l , r) → q , l , F.<-resp-≈ Equiv.refl (⟺ (F.∘-+ x ε k)) r)
         (soundness (approx⁺ᵖ (hyp 0)) ((_ , x) , ε) (0<ε , tt))
