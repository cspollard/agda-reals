{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The object of booleans 𝟚 = ⊤ + ⊤ in a regular extensive category, and
-- definition by cases.
--
-- Extensive and cartesian implies distributive (agda-categories'
-- Extensive×Cartesian⇒Distributive), so Γ × 𝟚 ≅ Γ + Γ and an element
-- b : Γ ⇒ 𝟚 selects between two elements Γ ⇒ X. Decidable predicates
-- (equality and order on N, Z, Q) are maps into 𝟚; the predicate itself
-- is the subobject b ^* trueₛ. Every b splits Γ into the parts where it
-- is true and false (split), and those parts are disjoint (true≢false);
-- equations glue over such covers (glue-≈).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Object.Boolean
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Category.Distributive 𝒞 using (Distributive)
open import Categories.Category.Extensive.Properties.Distributive 𝒞
  using (Extensive×Cartesian⇒Distributive)
open import Categories.Diagram.Pullback 𝒞 using (Pullback; IsPullback)
open import Categories.Morphism 𝒞 using (IsIso)
open import Categories.Morphism.Regular 𝒞 using (RegularEpi⇒Epi)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ; cancelˡ; introʳ; center; id-comm; id-comm-sym)
open import Categories.Object.Coproduct 𝒞 using (IsCoproduct)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Image regular using (IsIso⇒RegularEpi)
open import Categories.Internal.Logic regular extensive

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

  distributive : Distributive
  distributive = Extensive×Cartesian⇒Distributive extensive cartesian

open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; _⁂_; project₁; ⟨⟩∘; ⟨⟩-cong₂; ⁂∘⟨⟩; ⁂∘⁂; ⁂-cong₂; π₁∘⁂)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open Cocartesian (Extensive.cocartesian extensive)
  using (_+_; i₁; i₂; [_,_]; _+₁_; inject₁; inject₂; ∘[]; []∘+₁; []-cong₂; +-η)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ X : Obj

------------------------------------------------------------------------
-- Booleans

𝟚 : Obj
𝟚 = ⊤ + ⊤

true false : Γ ⇒ 𝟚
true  = i₁ ∘ !
false = i₂ ∘ !

∘-true : ∀ (g : Δ ⇒ Γ) → true ∘ g ≈ true
∘-true g = pullʳ (⟺ (!-unique (! ∘ g)))

∘-false : ∀ (g : Δ ⇒ Γ) → false ∘ g ≈ false
∘-false g = pullʳ (⟺ (!-unique (! ∘ g)))

------------------------------------------------------------------------
-- Definition by cases

-- Γ × 𝟚 ⇒ Γ × ⊤ + Γ × ⊤, the inverse of the distributivity map.
undistribute : Γ ×ᶜ 𝟚 ⇒ Γ ×ᶜ ⊤ + Γ ×ᶜ ⊤
undistribute = IsIso.inv (Distributive.isIsoˡ distributive)

if_then_else_ : (b : Γ ⇒ 𝟚) (x y : Γ ⇒ X) → Γ ⇒ X
if b then x else y = [ x ∘ π₁ , y ∘ π₁ ] ∘ undistribute ∘ ⟨ id , b ⟩

private
  module D = Distributive distributive
  module U {A B C : Obj} = IsIso (D.isIsoˡ {A} {B} {C})

  undist-i₁ : ∀ (h : Γ ⇒ ⊤) → undistribute ∘ ⟨ id , i₁ ∘ h ⟩ ≈ i₁ ∘ ⟨ id , h ⟩
  undist-i₁ h = (refl⟩∘⟨ (⟺ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ refl) ○ (⟺ inject₁ ⟩∘⟨refl) ○ assoc))
              ○ cancelˡ U.isoˡ

  undist-i₂ : ∀ (h : Γ ⇒ ⊤) → undistribute ∘ ⟨ id , i₂ ∘ h ⟩ ≈ i₂ ∘ ⟨ id , h ⟩
  undist-i₂ h = (refl⟩∘⟨ (⟺ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ refl) ○ (⟺ inject₂ ⟩∘⟨refl) ○ assoc))
              ○ cancelˡ U.isoˡ

  dist-nat : ∀ (g : Δ ⇒ Γ) →
             (g ⁂ id {𝟚}) ∘ D.distributeˡ ≈ D.distributeˡ ∘ ((g ⁂ id) +₁ (g ⁂ id))
  dist-nat g = ∘[] ○ []-cong₂ (sq i₁) (sq i₂) ○ ⟺ []∘+₁
    where
    sq : ∀ (j : ⊤ ⇒ 𝟚) → (g ⁂ id) ∘ (id ⁂ j) ≈ (id ⁂ j) ∘ (g ⁂ id)
    sq j = ⁂∘⁂ ○ ⁂-cong₂ (identityʳ ○ ⟺ identityˡ) (identityˡ ○ ⟺ identityʳ) ○ ⟺ ⁂∘⁂

  undist-nat : ∀ (g : Δ ⇒ Γ) →
               undistribute ∘ (g ⁂ id) ≈ ((g ⁂ id) +₁ (g ⁂ id)) ∘ undistribute
  undist-nat g = introʳ U.isoʳ ○ center (dist-nat g) ○ (refl⟩∘⟨ assoc) ○ cancelˡ U.isoˡ

not : Γ ⇒ 𝟚 → Γ ⇒ 𝟚
not b = if b then false else true

if-true : ∀ (x y : Γ ⇒ X) → if true then x else y ≈ x
if-true x y = (refl⟩∘⟨ undist-i₁ !) ○ pullˡ inject₁ ○ pullʳ project₁ ○ identityʳ

if-false : ∀ (x y : Γ ⇒ X) → if false then x else y ≈ y
if-false x y = (refl⟩∘⟨ undist-i₂ !) ○ pullˡ inject₂ ○ pullʳ project₁ ○ identityʳ

∘-if : ∀ (b : Γ ⇒ 𝟚) (x y : Γ ⇒ X) (g : Δ ⇒ Γ) →
       (if b then x else y) ∘ g ≈ if b ∘ g then x ∘ g else (y ∘ g)
∘-if b x y g = begin
  ([ x ∘ π₁ , y ∘ π₁ ] ∘ undistribute ∘ ⟨ id , b ⟩) ∘ g
    ≈⟨ assoc ○ (refl⟩∘⟨ assoc) ⟩
  [ x ∘ π₁ , y ∘ π₁ ] ∘ undistribute ∘ ⟨ id , b ⟩ ∘ g
    ≈⟨ refl⟩∘⟨ refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ id-comm-sym (⟺ identityˡ) ○ ⟺ ⁂∘⟨⟩) ⟩
  [ x ∘ π₁ , y ∘ π₁ ] ∘ undistribute ∘ (g ⁂ id) ∘ ⟨ id , b ∘ g ⟩
    ≈⟨ refl⟩∘⟨ (pullˡ (undist-nat g) ○ assoc) ⟩
  [ x ∘ π₁ , y ∘ π₁ ] ∘ ((g ⁂ id) +₁ (g ⁂ id)) ∘ undistribute ∘ ⟨ id , b ∘ g ⟩
    ≈⟨ pullˡ []∘+₁ ○ ([]-cong₂ (pullʳ π₁∘⁂ ○ sym-assoc) (pullʳ π₁∘⁂ ○ sym-assoc) ⟩∘⟨refl) ⟩
  [ (x ∘ g) ∘ π₁ , (y ∘ g) ∘ π₁ ] ∘ undistribute ∘ ⟨ id , b ∘ g ⟩
    ∎

if-cong : ∀ {b b′ : Γ ⇒ 𝟚} {x x′ y y′ : Γ ⇒ X} →
          b ≈ b′ → x ≈ x′ → y ≈ y′ → if b then x else y ≈ if b′ then x′ else y′
if-cong p q r = ∘-resp-≈ ([]-cong₂ (∘-resp-≈ˡ q) (∘-resp-≈ˡ r)) (∘-resp-≈ʳ (⟨⟩-cong₂ refl p))

-- Postcomposition commutes with cases.
if-∘ : ∀ {Y} (f : X ⇒ Y) (b : Γ ⇒ 𝟚) (x y : Γ ⇒ X) →
       f ∘ (if b then x else y) ≈ if b then f ∘ x else (f ∘ y)
if-∘ f b x y = pullˡ ∘[] ○ ([]-cong₂ sym-assoc sym-assoc ⟩∘⟨refl)

------------------------------------------------------------------------
-- Splitting a stage along a boolean

-- Every b is locally true or false (extensivity: pull 𝟚 = ⊤ + ⊤ back
-- along b).
split : ∀ (b : Γ ⇒ 𝟚) → Σ[ c ∈ BinaryCover Γ ] (b ∘ e₁ c ≈ true × b ∘ e₂ c ≈ false)
split {Γ} b = record { e₁ = L.p₁ ; e₂ = R.p₁ ; covers = IsIso⇒RegularEpi iso }
            , (L.commute ○ (refl⟩∘⟨ ⟺ (!-unique L.p₂)))
            , (R.commute ○ (refl⟩∘⟨ ⟺ (!-unique R.p₂)))
  where
  module L = Pullback (Extensive.pullback₁ extensive b)
  module R = Pullback (Extensive.pullback₂ extensive b)
  module cp = IsCoproduct (Extensive.pullback-of-cp-is-cp extensive b)
  iso : IsIso [ L.p₁ , R.p₁ ]
  iso = record
    { inv = cp.[ i₁ , i₂ ]
    ; iso = record
      { isoˡ = ∘[] ○ []-cong₂ cp.inject₁ cp.inject₂ ○ +-η
      ; isoʳ = ⟺ (cp.unique (pullʳ cp.inject₁ ○ inject₁) (pullʳ cp.inject₂ ○ inject₂))
             ○ cp.unique identityˡ identityˡ
      }
    }

-- Coproducts are disjoint.
true≢false : true {Γ} ≈ false → IsInitial Γ
true≢false eq = strict (IsPullback.universal (Extensive.disjoint extensive) eq)

-- An equation holds if it holds on both pieces of a cover.
glue-≈ : ∀ {f g : Γ ⇒ X} (c : BinaryCover Γ) →
         f ∘ e₁ c ≈ g ∘ e₁ c → f ∘ e₂ c ≈ g ∘ e₂ c → f ≈ g
glue-≈ {f = f} {g} c p q =
  RegularEpi⇒Epi (BinaryCover.covers c) f g (∘[] ○ []-cong₂ p q ○ ⟺ ∘[])

-- Any equation holds at an initial stage.
initial-≈ : ∀ {f g : Γ ⇒ X} → IsInitial Γ → f ≈ g
initial-≈ {f = f} {g} i = IsInitial.!-unique₂ i f g

------------------------------------------------------------------------
-- Negation

∘-not : ∀ (b : Γ ⇒ 𝟚) (g : Δ ⇒ Γ) → not b ∘ g ≈ not (b ∘ g)
∘-not b g = ∘-if b false true g ○ if-cong refl (∘-false g) (∘-true g)

not-cong : ∀ {b b′ : Γ ⇒ 𝟚} → b ≈ b′ → not b ≈ not b′
not-cong p = if-cong p refl refl

not-true : not (true {Γ}) ≈ false
not-true = if-true false true

not-false : not (false {Γ}) ≈ true
not-false = if-false false true

not-involutive : ∀ (b : Γ ⇒ 𝟚) → not (not b) ≈ b
not-involutive b =
  let (c , t , f) = split b in
  glue-≈ c (∘-not (not b) (e₁ c) ○ not-cong (∘-not b (e₁ c) ○ not-cong t ○ not-true)
            ○ not-false ○ ⟺ t)
           (∘-not (not b) (e₂ c) ○ not-cong (∘-not b (e₂ c) ○ not-cong f ○ not-false)
            ○ not-true ○ ⟺ f)

------------------------------------------------------------------------
-- The predicate of a boolean

trueₛ : Sub 𝟚
trueₛ = ⊤ , record { mor = i₁ ; mono = Extensive.pullback₁-is-mono extensive }

falseₛ : Sub 𝟚
falseₛ = ⊤ , record { mor = i₂ ; mono = Extensive.pullback₂-is-mono extensive }

⊩-true : ∀ {b : Γ ⇒ 𝟚} → b ⊩ trueₛ ⇔ b ≈ true
⊩-true = mk⇔ (λ (mk⊩ w fac) → ⟺ fac ○ (refl⟩∘⟨ ⟺ (!-unique w))) (λ eq → mk⊩ ! (⟺ eq))

⊩-false : ∀ {b : Γ ⇒ 𝟚} → b ⊩ falseₛ ⇔ b ≈ false
⊩-false = mk⇔ (λ (mk⊩ w fac) → ⟺ fac ○ (refl⟩∘⟨ ⟺ (!-unique w))) (λ eq → mk⊩ ! (⟺ eq))

-- not b holds exactly where b fails.
⊩-not : ∀ {b : Γ ⇒ 𝟚} → not b ⊩ trueₛ ⇔ b ⊩ falseₛ
⊩-not {b = b} = mk⇔
  (λ p → from ⊩-false (⟺ (not-involutive b) ○ not-cong (to ⊩-true p) ○ not-true))
  (λ p → from ⊩-true (not-cong (to ⊩-false p) ○ not-false))

-- A boolean predicate is complemented (Elephant A1.4; Carboni–Lack–Walters):
-- b is true or false, and not both.
-- (In the Heyting case, falseₛ pulled back is ¬ of trueₛ pulled back.)
complemented : ∀ (b : X ⇒ 𝟚) → ⊤ₛ ≤ₛ (b ^* trueₛ ∨ₛ b ^* falseₛ)
complemented {X} b =
  let (c , t , f) = split b in
  ⊩⇒≤ {φ = ⊤ₛ} {b ^* trueₛ ∨ₛ b ^* falseₛ}
    (from (⊩-∨ {a = id} {φ = b ^* trueₛ} {b ^* falseₛ})
      ( c
      , from (⊩-^* {a = id ∘ e₁ c} b {trueₛ}) (from ⊩-true ((refl⟩∘⟨ identityˡ) ○ t))
      , from (⊩-^* {a = id ∘ e₂ c} b {falseₛ}) (from ⊩-false ((refl⟩∘⟨ identityˡ) ○ f))))

disjoint : ∀ (b : X ⇒ 𝟚) → (b ^* trueₛ ∧ₛ b ^* falseₛ) ≤ₛ ⊥ₛ
disjoint b =
  let φ = b ^* trueₛ ∧ₛ b ^* falseₛ
      (p , q) = to (⊩-∧ {a = ιₛ φ} {φ = b ^* trueₛ} {b ^* falseₛ}) (⊩-ι φ)
  in ⊩⇒≤ {φ = φ} {⊥ₛ}
       (from (⊩-⊥ {a = ιₛ φ})
         (true≢false (⟺ (to ⊩-true (to (⊩-^* {a = ιₛ φ} b {trueₛ}) p))
                     ○ to ⊩-false (to (⊩-^* {a = ιₛ φ} b {falseₛ}) q))))
