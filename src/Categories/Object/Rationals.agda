{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The rationals object Q in a regular extensive category with a PNNO,
-- as reduced fractions; Q is a (discrete) ordered field object.
--
-- A fraction is p / (q + 1), an element of Frac = Z × N. reduce puts
-- a fraction over its least denominator (NaturalNumbers.Division.lden,
-- a bounded search; no gcd is needed). Q is the equaliser of reduce
-- and id: the reduced fractions. As reduce is idempotent it factors
-- through Q, giving norm : Frac ⇒ Q with norm ∘ ι = id. So Q is a
-- retract of Frac and no quotient is needed: norm f = norm g iff f and
-- g are equal as fractions (cross-multiplication, norm-≈), and the field
-- laws on Q follow from the ring laws on Z.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Rationals
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Level using (_⊔_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
import Algebra.Bundles as Alg
import Algebra.Properties.CommutativeSemigroup as CSProps
import Algebra.Properties.Ring as RingProperties
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Diagram.Equalizer 𝒞 using (Equalizer; IsEqualizer)
open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ; cancelˡ; elimʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Object.Terminal 𝒞 using (module Terminal)

open import Categories.Internal.Logic regular extensive
open import Categories.Internal.Formula regular extensive
  using (Fm; ∙; _▹_; v₀; v₁; _∈ᶠ_; _≐_; _∨ᶠ_; ⟦_⟧ᶠ; sound; ⊨-∨₁; ⊨-∨₂)
open import Categories.Object.OrderedField regular extensive

import Categories.Object.Integers
module ℤ = Categories.Object.Integers regular extensive pnno
module ℕ = ℤ.ℕ
open ℕ using (N; s; 𝟚; if_then_else_)
open ℤ using (Z; fromℕ; abs; sgn)
open import Categories.Object.NaturalNumbers.Division regular extensive pnno
  using (quot; ∘-quot; quot-cong; scale; suc-scale; rem-zero-exact; lden; lden-∘; lden-cong; lden-divides; lden-resp)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; _⁂_; ⁂∘⟨⟩; ⟨⟩∘; ⟨⟩-cong₂; project₁; project₂; g-η; swap; swap∘⟨⟩) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open BinaryCover using (e₁; e₂)
open Cocartesian (Extensive.cocartesian extensive) using ([_,_]; ∘[]; []-cong₂; inject₁)

private
  variable
    Γ Δ : Obj

------------------------------------------------------------------------
-- Fractions p / (q + 1)

Frac : Obj
Frac = Z ×ᶜ N

num den : Γ ⇒ Frac → Γ ⇒ Z
num f = π₁ ∘ f
den f = fromℕ ∘ s ∘ π₂ ∘ f

private
  -- Commutative-ring reasoning on Z at stage Γ.
  module ZR (Γ : Obj) = Alg.CommutativeRing (ℤ.homRing Γ)
  module ZS (Γ : Obj) = CSProps (ZR.*-commutativeSemigroup Γ)

  ∘-num : ∀ (f : Γ ⇒ Frac) (k : Δ ⇒ Γ) → num f ∘ k ≈ num (f ∘ k)
  ∘-num f k = assoc

  ∘-den : ∀ (f : Γ ⇒ Frac) (k : Δ ⇒ Γ) → den f ∘ k ≈ den (f ∘ k)
  ∘-den f k = assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ assoc)))

-- Equality of fractions.
infix 4 _~_

_~_ : (f g : Γ ⇒ Frac) → Set e
f ~ g = num f ℤ.· den g ≈ num g ℤ.· den f

~-refl : ∀ {f : Γ ⇒ Frac} → f ~ f
~-refl = refl

~-sym : ∀ {f g : Γ ⇒ Frac} → f ~ g → g ~ f
~-sym p = ⟺ p

≈⇒~ : ∀ {f g : Γ ⇒ Frac} → f ≈ g → f ~ g
≈⇒~ p = ZR.*-cong _ (refl⟩∘⟨ p) (refl⟩∘⟨ refl⟩∘⟨ refl⟩∘⟨ ⟺ p)

-- Cancels the positive denominator of g.
~-trans : ∀ {f g h : Γ ⇒ Frac} → f ~ g → g ~ h → f ~ h
~-trans {g = g} p q = ℤ.·-cancel-pos (ℤ.fromℕ-suc-pos (π₂ ∘ g))
  ( ZS.xy∙z≈xz∙y _ _ _ _ ○ ZR.*-cong _ p refl ○ ZS.xy∙z≈xz∙y _ _ _ _
  ○ ZR.*-cong _ q refl ○ ZS.xy∙z≈xz∙y _ _ _ _)

~-stable : ∀ {f g : Γ ⇒ Frac} (k : Δ ⇒ Γ) → f ~ g → f ∘ k ~ g ∘ k
~-stable {f = f} {g} k p =
    ZR.*-cong _ (⟺ (∘-num f k)) (⟺ (∘-den g k)) ○ ⟺ (ℤ.∘-· _ _ k)
  ○ (p ⟩∘⟨refl) ○ ℤ.∘-· _ _ k ○ ZR.*-cong _ (∘-num g k) (∘-den f k)

------------------------------------------------------------------------
-- The normal form: least denominator.
--
-- p/(q+1) = r/(M+1) for the least M with (q+1) ∣ |p| · (M+1); then
-- r = sgn p · |p|(M+1)/(q+1). M depends only on the fraction (lden-resp),
-- and r is then determined by cancellation, so equal fractions have the
-- same normal form. No gcd is needed.

rden : (p : Γ ⇒ Z) (q : Γ ⇒ N) → Γ ⇒ N
rden p q = lden (abs ∘ p) q

rnum : (p : Γ ⇒ Z) (q : Γ ⇒ N) → Γ ⇒ Z
rnum p q = (ℤ.sgn ∘ p) ℤ.· (fromℕ ∘ quot q (abs ∘ p ℕ.· ℕ.suc (rden p q)))

reduce : Frac ⇒ Frac
reduce = ⟨ rnum π₁ π₂ , rden π₁ π₂ ⟩

private
  rden-∘ : ∀ (p : Γ ⇒ Z) (q : Γ ⇒ N) (k : Δ ⇒ Γ) → rden p q ∘ k ≈ rden (p ∘ k) (q ∘ k)
  rden-∘ p q k = lden-∘ _ _ k ○ lden-cong assoc refl

  rnum-∘ : ∀ (p : Γ ⇒ Z) (q : Γ ⇒ N) (k : Δ ⇒ Γ) → rnum p q ∘ k ≈ rnum (p ∘ k) (q ∘ k)
  rnum-∘ p q k = ℤ.∘-· _ _ k ○ ZR.*-cong _ assoc
    (assoc ○ (refl⟩∘⟨ (∘-quot _ _ k ○ quot-cong refl
      (ℕ.∘-· _ _ k ○ ℕ.·-cong assoc (ℕ.∘-suc _ k ○ (refl⟩∘⟨ rden-∘ p q k))))))

  reduce-elt : ∀ (f : Γ ⇒ Frac) → reduce ∘ f ≈ ⟨ rnum (num f) (π₂ ∘ f) , rden (num f) (π₂ ∘ f) ⟩
  reduce-elt f = ⟨⟩∘ ○ ⟨⟩-cong₂ (rnum-∘ π₁ π₂ f) (rden-∘ π₁ π₂ f)

  num-reduce : ∀ (f : Γ ⇒ Frac) → num (reduce ∘ f) ≈ rnum (num f) (π₂ ∘ f)
  num-reduce f = (refl⟩∘⟨ reduce-elt f) ○ project₁

  den-reduce : ∀ (f : Γ ⇒ Frac) → den (reduce ∘ f) ≈ fromℕ ∘ ℕ.suc (rden (num f) (π₂ ∘ f))
  den-reduce f = refl⟩∘⟨ refl⟩∘⟨ ((refl⟩∘⟨ reduce-elt f) ○ project₂)

  -- r · (q + 1) = p · (M + 1).
  rnum-spec : ∀ (p : Γ ⇒ Z) (q : Γ ⇒ N) →
              rnum p q ℤ.· fromℕ ∘ ℕ.suc q ≈ p ℤ.· fromℕ ∘ ℕ.suc (rden p q)
  rnum-spec p q =
      ZR.*-assoc _ _ _ _
    ○ ZR.*-cong _ refl
        ( ⟺ (ℤ.fromℕ-· _ _)
        ○ (refl⟩∘⟨ rem-zero-exact (lden-divides (abs ∘ p) q))
        ○ ℤ.fromℕ-· _ _)
    ○ ⟺ (ZR.*-assoc _ _ _ _)
    ○ ZR.*-cong _ (ℤ.sgn-abs p) refl

  -- Equal fractions have the same least denominator.
  rden-resp : ∀ {f g : Γ ⇒ Frac} → f ~ g → rden (num f) (π₂ ∘ f) ≈ rden (num g) (π₂ ∘ g)
  rden-resp h = lden-resp (⟺ (ℤ.abs-·ℕ _ _) ○ (refl⟩∘⟨ h) ○ ℤ.abs-·ℕ _ _)

  reduce-resp : ∀ {f g : Γ ⇒ Frac} → f ~ g → reduce ∘ f ≈ reduce ∘ g
  reduce-resp {f = f} {g} h =
    reduce-elt f ○ ⟨⟩-cong₂ numeq (rden-resp h) ○ ⟺ (reduce-elt g)
    where
    mf≈mg : fromℕ ∘ ℕ.suc (rden (num f) (π₂ ∘ f)) ≈ fromℕ ∘ ℕ.suc (rden (num g) (π₂ ∘ g))
    mf≈mg = refl⟩∘⟨ refl⟩∘⟨ rden-resp h
    numeq : rnum (num f) (π₂ ∘ f) ≈ rnum (num g) (π₂ ∘ g)
    numeq = ℤ.·-cancel-pos (ℤ.·-pos (ℤ.fromℕ-suc-pos (π₂ ∘ f)) (ℤ.fromℕ-suc-pos (π₂ ∘ g)))
      ( ⟺ (ZR.*-assoc _ _ _ _)
      ○ ZR.*-cong _ (rnum-spec _ _) refl
      ○ ZS.xy∙z≈xz∙y _ _ _ _
      ○ ZR.*-cong _ h mf≈mg
      ○ ZS.xy∙z≈xz∙y _ _ _ _
      ○ ZR.*-cong _ (⟺ (rnum-spec _ _)) refl
      ○ ZS.xy∙z≈x∙zy _ _ _ _)

reduce-~ : ∀ (f : Γ ⇒ Frac) → reduce ∘ f ~ f
reduce-~ f = ZR.*-cong _ (num-reduce f) refl ○ rnum-spec _ _ ○ ZR.*-cong _ refl (⟺ (den-reduce f))

-- The normal form theorem: equal fractions reduce to the same one.
reduce-≈ : ∀ {f g : Γ ⇒ Frac} → reduce ∘ f ≈ reduce ∘ g ⇔ f ~ g
reduce-≈ {f = f} {g} = mk⇔
  (λ h → ~-trans (~-sym (reduce-~ f)) (~-trans (≈⇒~ h) (reduce-~ g)))
  reduce-resp

reduce-idem : reduce ∘ reduce ≈ id ∘ reduce
reduce-idem = (refl⟩∘⟨ ⟺ identityʳ) ○ reduce-resp (reduce-~ id) ○ identityʳ ○ ⟺ identityˡ

------------------------------------------------------------------------
-- The object

private
  module E = Equalizer (FinitelyComplete.equalizer (Regular.finitely-complete regular) reduce id)
  module IE = IsEqualizer E.isEqualizer

Q : Obj
Q = E.obj

-- The underlying reduced fraction.
ι : Q ⇒ Frac
ι = E.arr

norm : Frac ⇒ Q
norm = IE.equalize reduce-idem

ι∘norm : ι ∘ norm ≈ reduce
ι∘norm = ⟺ IE.universal

norm∘ι : norm ∘ ι ≈ id
norm∘ι = IE.unique-diagram (pullˡ ι∘norm ○ IE.equality ○ identityˡ ○ ⟺ identityʳ)

norm-≈ : ∀ {f g : Γ ⇒ Frac} → norm ∘ f ≈ norm ∘ g ⇔ f ~ g
norm-≈ {f = f} {g} = mk⇔
  (λ h → to reduce-≈ (⟺ (pullˡ ι∘norm) ○ (refl⟩∘⟨ h) ○ pullˡ ι∘norm))
  (λ h → IE.unique-diagram (pullˡ ι∘norm ○ from reduce-≈ h ○ ⟺ (pullˡ ι∘norm)))

------------------------------------------------------------------------
-- Arithmetic of fractions. The denominator of a sum or product is
-- scale q q′, with scale q q′ + 1 = (q + 1)(q′ + 1).

addF mulF : Frac ×ᶜ Frac ⇒ Frac
addF = ⟨ num π₁ ℤ.· den π₂ ℤ.+ num π₂ ℤ.· den π₁ , scale (π₂ ∘ π₁) (π₂ ∘ π₂) ⟩
mulF = ⟨ num π₁ ℤ.· num π₂ , scale (π₂ ∘ π₁) (π₂ ∘ π₂) ⟩

negF : Frac ⇒ Frac
negF = ⟨ ℤ.- π₁ , π₂ ⟩

-- (p / (q + 1))⁻¹ = sgn p · (q + 1) / |p|; junk (0) at p = 0.
invF : Frac ⇒ Frac
invF = ⟨ (sgn ∘ π₁) ℤ.· (fromℕ ∘ s ∘ π₂) , ℕ.pred ∘ abs ∘ π₁ ⟩

-- At generalised elements.
infixl 6 _⊞_
infixl 7 _⊠_

_⊞_ _⊠_ : (f g : Γ ⇒ Frac) → Γ ⇒ Frac
f ⊞ g = addF ∘ ⟨ f , g ⟩
f ⊠ g = mulF ∘ ⟨ f , g ⟩

⊟_ : Γ ⇒ Frac → Γ ⇒ Frac
⊟ f = negF ∘ f

0F 1F : Γ ⇒ Frac
0F = ⟨ ℤ.0# , ℕ.zero ⟩
1F = ⟨ ℤ.1# , ℕ.zero ⟩

private
  module ZN (Γ : Obj) = Solver (ZR.commutativeSemiring Γ)
  module ZP (Γ : Obj) = RingProperties (ZR.ring Γ)

  num-cong : ∀ {f g : Γ ⇒ Frac} → f ≈ g → num f ≈ num g
  num-cong p = refl⟩∘⟨ p

  den-cong : ∀ {f g : Γ ⇒ Frac} → f ≈ g → den f ≈ den g
  den-cong p = refl⟩∘⟨ refl⟩∘⟨ refl⟩∘⟨ p

  scale-∘ : ∀ (d c : Γ ⇒ N) (k : Δ ⇒ Γ) → scale d c ∘ k ≈ scale (d ∘ k) (c ∘ k)
  scale-∘ d c k = ℕ.∘-+ _ _ k ○ ℕ.+-cong (ℕ.∘-· _ _ k ○ ℕ.·-cong refl (ℕ.∘-suc _ k)) refl

  den-scale : ∀ {f g : Γ ⇒ Frac} (F : Frac ×ᶜ Frac ⇒ Frac) →
              π₂ ∘ F ≈ scale (π₂ ∘ π₁) (π₂ ∘ π₂) → den (F ∘ ⟨ f , g ⟩) ≈ den f ℤ.· den g
  den-scale F p =
      (refl⟩∘⟨ refl⟩∘⟨ (sym-assoc ○ (p ⟩∘⟨refl) ○ scale-∘ _ _ _
        ○ ℕ.+-cong (ℕ.·-cong (pullʳ project₁) (refl⟩∘⟨ pullʳ project₂)) (pullʳ project₂)))
    ○ (refl⟩∘⟨ suc-scale _ _) ○ ℤ.fromℕ-· _ _

  numˡ : ∀ {f g : Γ ⇒ Frac} → num π₁ ∘ ⟨ f , g ⟩ ≈ num f
  numˡ = pullʳ project₁

  numʳ : ∀ {f g : Γ ⇒ Frac} → num π₂ ∘ ⟨ f , g ⟩ ≈ num g
  numʳ = pullʳ project₂

  denˡ : ∀ {f g : Γ ⇒ Frac} → den π₁ ∘ ⟨ f , g ⟩ ≈ den f
  denˡ = ∘-den π₁ _ ○ den-cong project₁

  denʳ : ∀ {f g : Γ ⇒ Frac} → den π₂ ∘ ⟨ f , g ⟩ ≈ den g
  denʳ = ∘-den π₂ _ ○ den-cong project₂

num-⊞ : ∀ (f g : Γ ⇒ Frac) → num (f ⊞ g) ≈ num f ℤ.· den g ℤ.+ num g ℤ.· den f
num-⊞ f g = sym-assoc ○ (project₁ ⟩∘⟨refl) ○ ℤ.∘-+ _ _ _
  ○ ZR.+-cong _ (ℤ.∘-· _ _ _ ○ ZR.*-cong _ numˡ denʳ) (ℤ.∘-· _ _ _ ○ ZR.*-cong _ numʳ denˡ)

den-⊞ : ∀ (f g : Γ ⇒ Frac) → den (f ⊞ g) ≈ den f ℤ.· den g
den-⊞ f g = den-scale addF project₂

num-⊠ : ∀ (f g : Γ ⇒ Frac) → num (f ⊠ g) ≈ num f ℤ.· num g
num-⊠ f g = sym-assoc ○ (project₁ ⟩∘⟨refl) ○ ℤ.∘-· _ _ _ ○ ZR.*-cong _ numˡ numʳ

den-⊠ : ∀ (f g : Γ ⇒ Frac) → den (f ⊠ g) ≈ den f ℤ.· den g
den-⊠ f g = den-scale mulF project₂

num-⊟ : ∀ (f : Γ ⇒ Frac) → num (⊟ f) ≈ ℤ.- num f
num-⊟ f = sym-assoc ○ (project₁ ⟩∘⟨refl) ○ ℤ.∘-- _ _

den-⊟ : ∀ (f : Γ ⇒ Frac) → den (⊟ f) ≈ den f
den-⊟ f = refl⟩∘⟨ refl⟩∘⟨ (sym-assoc ○ (project₂ ⟩∘⟨refl))

private
  num-0F : num (0F {Γ}) ≈ ℤ.0#
  num-0F = project₁

  num-1F : num (1F {Γ}) ≈ ℤ.1#
  num-1F = project₁

  den-0F : den (0F {Γ}) ≈ ℤ.1#
  den-0F = (refl⟩∘⟨ refl⟩∘⟨ project₂) ○ ℤ.fromℕ-1

  den-1F : den (1F {Γ}) ≈ ℤ.1#
  den-1F = (refl⟩∘⟨ refl⟩∘⟨ project₂) ○ ℤ.fromℕ-1

  -- Proving f ~ g after computing numerators and denominators.
  ~-nd : ∀ {f g : Γ ⇒ Frac} {n d n′ d′ : Γ ⇒ Z} →
         num f ≈ n → den f ≈ d → num g ≈ n′ → den g ≈ d′ → n ℤ.· d′ ≈ n′ ℤ.· d → f ~ g
  ~-nd p q p′ q′ eqn = ZR.*-cong _ p q′ ○ eqn ○ ZR.*-cong _ (⟺ p′) (⟺ q)

  nd⇒~ : ∀ {f g : Γ ⇒ Frac} → num f ≈ num g → den f ≈ den g → f ~ g
  nd⇒~ p q = ZR.*-cong _ p (⟺ q)

  lemA : ∀ {Γ} (a b c d u v : Γ ⇒ Z) →
         (a ℤ.· b ℤ.+ c ℤ.· d) ℤ.· (u ℤ.· v) ≈ (a ℤ.· u) ℤ.· (b ℤ.· v) ℤ.+ (c ℤ.· v) ℤ.· (d ℤ.· u)
  lemA {Γ} = solve 6 (λ a b c d u v →
    (a :* b :+ c :* d) :* (u :* v) := (a :* u) :* (b :* v) :+ (c :* v) :* (d :* u)) refl
    where open ZN Γ

  lemB : ∀ {Γ} (a b c d u v : Γ ⇒ Z) →
         (a ℤ.· b) ℤ.· (c ℤ.· d) ℤ.+ (u ℤ.· c) ℤ.· (b ℤ.· v) ≈ (a ℤ.· d ℤ.+ u ℤ.· v) ℤ.· (b ℤ.· c)
  lemB {Γ} = solve 6 (λ a b c d u v →
    (a :* b) :* (c :* d) :+ (u :* c) :* (b :* v) := (a :* d :+ u :* v) :* (b :* c)) refl
    where open ZN Γ

  lemC : ∀ {Γ} (a b c d u v : Γ ⇒ Z) →
         (a ℤ.· d ℤ.+ c ℤ.· b) ℤ.· v ℤ.+ u ℤ.· (b ℤ.· d) ≈ a ℤ.· (d ℤ.· v) ℤ.+ (c ℤ.· v ℤ.+ u ℤ.· d) ℤ.· b
  lemC {Γ} = solve 6 (λ a b c d u v →
    (a :* d :+ c :* b) :* v :+ u :* (b :* d) := a :* (d :* v) :+ (c :* v :+ u :* d) :* b) refl
    where open ZN Γ

  lemD : ∀ {Γ} (a b c d u v : Γ ⇒ Z) →
         (a ℤ.· (c ℤ.· v ℤ.+ u ℤ.· d)) ℤ.· ((b ℤ.· d) ℤ.· (b ℤ.· v))
         ≈ ((a ℤ.· c) ℤ.· (b ℤ.· v) ℤ.+ (a ℤ.· u) ℤ.· (b ℤ.· d)) ℤ.· (b ℤ.· (d ℤ.· v))
  lemD {Γ} = solve 6 (λ a b c d u v →
    (a :* (c :* v :+ u :* d)) :* ((b :* d) :* (b :* v))
    := ((a :* c) :* (b :* v) :+ (a :* u) :* (b :* d)) :* (b :* (d :* v))) refl
    where open ZN Γ

-- The operations respect equality of fractions.
⊞-cong : ∀ {f f′ g g′ : Γ ⇒ Frac} → f ~ f′ → g ~ g′ → f ⊞ g ~ f′ ⊞ g′
⊞-cong {f = f} {f′} {g} {g′} p q =
  ~-nd (num-⊞ f g) (den-⊞ f g) (num-⊞ f′ g′) (den-⊞ f′ g′)
    (lemA _ _ _ _ _ _ ○ ZR.+-cong _ (ZR.*-cong _ p refl) (ZR.*-cong _ q refl) ○ lemB _ _ _ _ _ _)

⊠-cong : ∀ {f f′ g g′ : Γ ⇒ Frac} → f ~ f′ → g ~ g′ → f ⊠ g ~ f′ ⊠ g′
⊠-cong {f = f} {f′} {g} {g′} p q =
  ~-nd (num-⊠ f g) (den-⊠ f g) (num-⊠ f′ g′) (den-⊠ f′ g′)
    (ZS.interchange _ _ _ _ _ ○ ZR.*-cong _ p q ○ ZS.interchange _ _ _ _ _)

⊟-cong : ∀ {f f′ : Γ ⇒ Frac} → f ~ f′ → ⊟ f ~ ⊟ f′
⊟-cong {f = f} {f′} p =
  ~-nd (num-⊟ f) (den-⊟ f) (num-⊟ f′) (den-⊟ f′)
    (⟺ (ZP.-‿distribˡ-* _ _ _) ○ ZR.-‿cong _ p ○ ZP.-‿distribˡ-* _ _ _)

-- The ring laws, up to equality of fractions.
private
  ⊞-assoc : ∀ (f g h : Γ ⇒ Frac) → (f ⊞ g) ⊞ h ~ f ⊞ (g ⊞ h)
  ⊞-assoc f g h = nd⇒~
    ( num-⊞ _ _ ○ ZR.+-cong _ (ZR.*-cong _ (num-⊞ f g) refl) (ZR.*-cong _ refl (den-⊞ f g))
    ○ lemC _ _ _ _ _ _
    ○ ⟺ (num-⊞ _ _ ○ ZR.+-cong _ (ZR.*-cong _ refl (den-⊞ g h)) (ZR.*-cong _ (num-⊞ g h) refl)))
    ( den-⊞ _ _ ○ ZR.*-cong _ (den-⊞ f g) refl ○ ZR.*-assoc _ _ _ _
    ○ ⟺ (den-⊞ _ _ ○ ZR.*-cong _ refl (den-⊞ g h)))

  ⊞-comm : ∀ (f g : Γ ⇒ Frac) → f ⊞ g ~ g ⊞ f
  ⊞-comm f g = nd⇒~ (num-⊞ f g ○ ZR.+-comm _ _ _ ○ ⟺ (num-⊞ g f))
                    (den-⊞ f g ○ ZR.*-comm _ _ _ ○ ⟺ (den-⊞ g f))

  ⊞-identityˡ : ∀ (f : Γ ⇒ Frac) → 0F ⊞ f ~ f
  ⊞-identityˡ f = nd⇒~
    ( num-⊞ _ _
    ○ ZR.+-cong _ (ZR.*-cong _ num-0F refl ○ ZR.zeroˡ _ _)
                  (ZR.*-cong _ refl den-0F ○ ZR.*-identityʳ _ _)
    ○ ZR.+-identityˡ _ _)
    (den-⊞ _ _ ○ ZR.*-cong _ den-0F refl ○ ZR.*-identityˡ _ _)

  ⊞-inverseˡ : ∀ (f : Γ ⇒ Frac) → ⊟ f ⊞ f ~ 0F
  ⊞-inverseˡ f = ~-nd (num-⊞ _ _) (den-⊞ _ _) num-0F den-0F
    ( ZR.*-identityʳ _ _
    ○ ZR.+-cong _ (ZR.*-cong _ (num-⊟ f) refl ○ ⟺ (ZP.-‿distribˡ-* _ _ _))
                  (ZR.*-cong _ refl (den-⊟ f))
    ○ ZR.-‿inverseˡ _ _ ○ ⟺ (ZR.zeroˡ _ _))

  ⊠-assoc : ∀ (f g h : Γ ⇒ Frac) → (f ⊠ g) ⊠ h ~ f ⊠ (g ⊠ h)
  ⊠-assoc f g h = nd⇒~
    ( num-⊠ _ _ ○ ZR.*-cong _ (num-⊠ f g) refl ○ ZR.*-assoc _ _ _ _
    ○ ⟺ (num-⊠ _ _ ○ ZR.*-cong _ refl (num-⊠ g h)))
    ( den-⊠ _ _ ○ ZR.*-cong _ (den-⊠ f g) refl ○ ZR.*-assoc _ _ _ _
    ○ ⟺ (den-⊠ _ _ ○ ZR.*-cong _ refl (den-⊠ g h)))

  ⊠-comm : ∀ (f g : Γ ⇒ Frac) → f ⊠ g ~ g ⊠ f
  ⊠-comm f g = nd⇒~ (num-⊠ f g ○ ZR.*-comm _ _ _ ○ ⟺ (num-⊠ g f))
                    (den-⊠ f g ○ ZR.*-comm _ _ _ ○ ⟺ (den-⊠ g f))

  ⊠-identityˡ : ∀ (f : Γ ⇒ Frac) → 1F ⊠ f ~ f
  ⊠-identityˡ f = nd⇒~ (num-⊠ _ _ ○ ZR.*-cong _ num-1F refl ○ ZR.*-identityˡ _ _)
                       (den-⊠ _ _ ○ ZR.*-cong _ den-1F refl ○ ZR.*-identityˡ _ _)

  ⊠-distribˡ : ∀ (f g h : Γ ⇒ Frac) → f ⊠ (g ⊞ h) ~ f ⊠ g ⊞ f ⊠ h
  ⊠-distribˡ f g h =
    ~-nd (num-⊠ _ _ ○ ZR.*-cong _ refl (num-⊞ g h))
         (den-⊠ _ _ ○ ZR.*-cong _ refl (den-⊞ g h))
         (num-⊞ _ _ ○ ZR.+-cong _ (ZR.*-cong _ (num-⊠ f g) (den-⊠ f h))
                                  (ZR.*-cong _ (num-⊠ f h) (den-⊠ f g)))
         (den-⊞ _ _ ○ ZR.*-cong _ (den-⊠ f g) (den-⊠ f h))
         (lemD _ _ _ _ _ _)

------------------------------------------------------------------------
-- The ring

addQ mulQ : Q ×ᶜ Q ⇒ Q
addQ = norm ∘ addF ∘ (ι ⁂ ι)
mulQ = norm ∘ mulF ∘ (ι ⁂ ι)

negQ invQ : Q ⇒ Q
negQ = norm ∘ negF ∘ ι
invQ = norm ∘ invF ∘ ι

zeroQ oneQ : ⊤ ⇒ Q
zeroQ = norm ∘ ⟨ ℤ.0# , ℕ.zero ⟩
oneQ  = norm ∘ ⟨ ℤ.1# , ℕ.zero ⟩

private
  infixr 3 _~∙_
  _~∙_ : ∀ {f g h : Γ ⇒ Frac} → f ~ g → g ~ h → f ~ h
  _~∙_ = ~-trans

  ι-norm : ∀ (F : Γ ⇒ Frac) → ι ∘ norm ∘ F ~ F
  ι-norm F = ≈⇒~ (pullˡ ι∘norm) ~∙ reduce-~ F

  -- Elements of Q are equal when their fractions are.
  Q-ext : ∀ {x y : Γ ⇒ Q} → ι ∘ x ~ ι ∘ y → x ≈ y
  Q-ext p = ⟺ (cancelˡ norm∘ι) ○ from norm-≈ p ○ cancelˡ norm∘ι

  ι-+ : ∀ (x y : Γ ⇒ Q) → ι ∘ addQ ∘ ⟨ x , y ⟩ ~ ι ∘ x ⊞ ι ∘ y
  ι-+ x y = ≈⇒~ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ ⁂∘⟨⟩))))) ~∙ ι-norm _

  ι-· : ∀ (x y : Γ ⇒ Q) → ι ∘ mulQ ∘ ⟨ x , y ⟩ ~ ι ∘ x ⊠ ι ∘ y
  ι-· x y = ≈⇒~ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ ⁂∘⟨⟩))))) ~∙ ι-norm _

  ι-- : ∀ (x : Γ ⇒ Q) → ι ∘ negQ ∘ x ~ ⊟ (ι ∘ x)
  ι-- x = ≈⇒~ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ assoc))) ~∙ ι-norm _

  ι-0 : ι ∘ zeroQ ∘ ! {Γ} ~ 0F
  ι-0 = ≈⇒~ (refl⟩∘⟨ assoc) ~∙ ι-norm _ ~∙ ≈⇒~ (⟨⟩∘ ○ ⟨⟩-cong₂ (ℤ.∘-0 _) (ℕ.∘-zero _))

  ι-1 : ι ∘ oneQ ∘ ! {Γ} ~ 1F
  ι-1 = ≈⇒~ (refl⟩∘⟨ assoc) ~∙ ι-norm _ ~∙ ≈⇒~ (⟨⟩∘ ○ ⟨⟩-cong₂ (ℤ.∘-1 _) (ℕ.∘-zero _))

  +-comm′ : ∀ (x y : Γ ⇒ Q) → addQ ∘ ⟨ x , y ⟩ ≈ addQ ∘ ⟨ y , x ⟩
  +-comm′ x y = Q-ext (ι-+ x y ~∙ ⊞-comm _ _ ~∙ ~-sym (ι-+ y x))

  ·-comm′ : ∀ (x y : Γ ⇒ Q) → mulQ ∘ ⟨ x , y ⟩ ≈ mulQ ∘ ⟨ y , x ⟩
  ·-comm′ x y = Q-ext (ι-· x y ~∙ ⊠-comm _ _ ~∙ ~-sym (ι-· y x))

  +-identityˡ′ : ∀ (x : Γ ⇒ Q) → addQ ∘ ⟨ zeroQ ∘ ! , x ⟩ ≈ x
  +-identityˡ′ x = Q-ext (ι-+ _ _ ~∙ ⊞-cong ι-0 ~-refl ~∙ ⊞-identityˡ _)

  ·-identityˡ′ : ∀ (x : Γ ⇒ Q) → mulQ ∘ ⟨ oneQ ∘ ! , x ⟩ ≈ x
  ·-identityˡ′ x = Q-ext (ι-· _ _ ~∙ ⊠-cong ι-1 ~-refl ~∙ ⊠-identityˡ _)

  -‿inverseˡ′ : ∀ (x : Γ ⇒ Q) → addQ ∘ ⟨ negQ ∘ x , x ⟩ ≈ zeroQ ∘ !
  -‿inverseˡ′ x = Q-ext (ι-+ _ _ ~∙ ⊞-cong (ι-- x) ~-refl ~∙ ⊞-inverseˡ _ ~∙ ~-sym ι-0)

  laws : ElementLaws addQ mulQ zeroQ oneQ negQ
  laws = record
    { +-assoc     = λ x y z → Q-ext
        ( ι-+ _ _ ~∙ ⊞-cong (ι-+ x y) ~-refl ~∙ ⊞-assoc _ _ _
        ~∙ ~-sym (ι-+ _ _ ~∙ ⊞-cong ~-refl (ι-+ y z)))
    ; +-identityˡ = +-identityˡ′
    ; +-identityʳ = λ x → +-comm′ x _ ○ +-identityˡ′ x
    ; -‿inverseˡ  = -‿inverseˡ′
    ; -‿inverseʳ  = λ x → +-comm′ x _ ○ -‿inverseˡ′ x
    ; ·-assoc     = λ x y z → Q-ext
        ( ι-· _ _ ~∙ ⊠-cong (ι-· x y) ~-refl ~∙ ⊠-assoc _ _ _
        ~∙ ~-sym (ι-· _ _ ~∙ ⊠-cong ~-refl (ι-· y z)))
    ; ·-identityˡ = ·-identityˡ′
    ; ·-identityʳ = λ x → ·-comm′ x _ ○ ·-identityˡ′ x
    ; +-comm      = +-comm′
    ; ·-comm      = ·-comm′
    ; distribˡ    = λ x y z → Q-ext
        ( ι-· _ _ ~∙ ⊠-cong ~-refl (ι-+ y z) ~∙ ⊠-distribˡ _ _ _
        ~∙ ~-sym (ι-+ _ _ ~∙ ⊞-cong (ι-· x y) (ι-· x z)))
    }

isCommutativeRing : IsCommutativeRing Q
isCommutativeRing = fromElementLaws addQ mulQ zeroQ oneQ negQ laws

ℚ-ring : CommutativeRing
ℚ-ring = record { Carrier = Q ; isCommutativeRing = isCommutativeRing }

open CommutativeRing ℚ-ring public
  using (_+_; _·_; -_; _-_; 0#; 1#; homRing; ∘-+; ∘-·; ∘--; ∘-0; ∘-1)

------------------------------------------------------------------------
-- The order: p/a < r/b iff p · b < r · a in Z (denominators positive).

infix 4 _<F_ _≤F_

_<F_ _≤F_ : (f g : Γ ⇒ Frac) → Set _
f <F g = num f ℤ.· den g ℤ.< num g ℤ.· den f
f ≤F g = num f ℤ.· den g ℤ.≤ num g ℤ.· den f

private
  cross : Q ×ᶜ Q ⇒ Z ×ᶜ Z
  cross = ⟨ num (ι ∘ π₁) ℤ.· den (ι ∘ π₂) , num (ι ∘ π₂) ℤ.· den (ι ∘ π₁) ⟩

<ᶠ : Fm (∙ ▹ Q ▹ Q)
<ᶠ = (cross ⊚ ‵⟨ v₁ , v₀ ⟩) ∈ᶠ ℤ.<ₛ

<ₛ : Sub (Q ×ᶜ Q)
<ₛ = ⟦ <ᶠ ⟧ᶠ

private
  module QR = Relations ℚ-ring <ₛ

  den-pos : ∀ (f : Γ ⇒ Frac) → ℤ.0# ℤ.< den f
  den-pos f = ℤ.fromℕ-suc-pos (π₂ ∘ f)

  cross-∘ : ∀ (f g : Γ ⇒ Frac) (k : Δ ⇒ Γ) →
            (num f ℤ.· den g) ∘ k ≈ num (f ∘ k) ℤ.· den (g ∘ k)
  cross-∘ f g k = ℤ.∘-· _ _ k ○ ZR.*-cong _ (∘-num f k) (∘-den g k)

  cross-elt : ∀ (x y : Γ ⇒ Q) →
              cross ∘ ⟨ x , y ⟩ ≈ ⟨ num (ι ∘ x) ℤ.· den (ι ∘ y) , num (ι ∘ y) ℤ.· den (ι ∘ x) ⟩
  cross-elt x y = ⟨⟩∘ ○ ⟨⟩-cong₂
    (cross-∘ _ _ _ ○ ZR.*-cong _ (num-cong (pullʳ project₁)) (den-cong (pullʳ project₂)))
    (cross-∘ _ _ _ ○ ZR.*-cong _ (num-cong (pullʳ project₂)) (den-cong (pullʳ project₁)))

  <-cross : ∀ {x y : Γ ⇒ Q} → x QR.< y ⇔ ι ∘ x <F ι ∘ y
  <-cross {x = x} {y} = mk⇔
    (λ p → ⊩-resp-≈ (cross-elt x y) (to (sound <ᶠ ((tt , x) , y)) p))
    (λ q → from (sound <ᶠ ((tt , x) , y)) (⊩-resp-≈ (⟺ (cross-elt x y)) q))

  -- From fractions at a later stage.
  <-at : ∀ {x y : Γ ⇒ Q} (k : Δ ⇒ Γ) → (ι ∘ x) ∘ k <F (ι ∘ y) ∘ k → x ∘ k QR.< y ∘ k
  <-at k h = from <-cross
    (ℤ.<-resp-≈ (ZR.*-cong _ (num-cong assoc) (den-cong assoc))
                (ZR.*-cong _ (num-cong assoc) (den-cong assoc)) h)

  <F-stable : ∀ {f g : Γ ⇒ Frac} (k : Δ ⇒ Γ) →
              (num f ℤ.· den g) ∘ k ℤ.< (num g ℤ.· den f) ∘ k → f ∘ k <F g ∘ k
  <F-stable k = ℤ.<-resp-≈ (cross-∘ _ _ k) (cross-∘ _ _ k)

  ≤F-stable : ∀ {f g : Γ ⇒ Frac} (k : Δ ⇒ Γ) →
              (num f ℤ.· den g) ∘ k ℤ.≤ (num g ℤ.· den f) ∘ k → f ∘ k ≤F g ∘ k
  ≤F-stable k = ℤ.≤-resp-≈ (cross-∘ _ _ k) (cross-∘ _ _ k)

  R1 : ∀ {Γ} (a b c d : Γ ⇒ Z) → (a ℤ.· b) ℤ.· (c ℤ.· d) ≈ (a ℤ.· d) ℤ.· (b ℤ.· c)
  R1 {Γ} = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* d) :* (b :* c)) refl
    where open ZN Γ

  R2 : ∀ {Γ} (a b c d : Γ ⇒ Z) → (a ℤ.· b) ℤ.· (c ℤ.· d) ≈ (a ℤ.· d) ℤ.· (c ℤ.· b)
  R2 {Γ} = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* d) :* (c :* b)) refl
    where open ZN Γ

  lemE : ∀ {Γ} (a b c d u : Γ ⇒ Z) →
         (a ℤ.· b ℤ.+ c ℤ.· d) ℤ.· (u ℤ.· b) ≈ (a ℤ.· u) ℤ.· (b ℤ.· b) ℤ.+ (c ℤ.· b) ℤ.· (d ℤ.· u)
  lemE {Γ} = solve 5 (λ a b c d u →
    (a :* b :+ c :* d) :* (u :* b) := (a :* u) :* (b :* b) :+ (c :* b) :* (d :* u)) refl
    where open ZN Γ

  -- The order on fractions respects their equality.
  <F-resp-~ : ∀ {f f′ g g′ : Γ ⇒ Frac} → f ~ f′ → g ~ g′ → f <F g → f′ <F g′
  <F-resp-~ {f = f} {f′} {g} {g′} pf pg h =
    ℤ.·-cancel-< (ℤ.·-pos (den-pos f) (den-pos g))
      (ℤ.<-resp-≈ (ZS.interchange _ _ _ _ _ ○ ZR.*-cong _ pf refl ○ R1 _ _ _ _)
                  (R1 _ _ _ _ ○ ZR.*-cong _ pg refl ○ R2 _ _ _ _)
        (ℤ.·-mono-< (ℤ.·-pos (den-pos f′) (den-pos g′)) h))

  ≤F-<F-trans : ∀ {f g h : Γ ⇒ Frac} → f ≤F g → g <F h → f <F h
  ≤F-<F-trans {f = f} {g} {h} p q =
    ℤ.·-cancel-< (den-pos g)
      (ℤ.≤-<-trans (ℤ.≤-resp-≈ (ZS.xy∙z≈xz∙y _ _ _ _) (ZS.xy∙z≈xz∙y _ _ _ _) (ℤ.·-mono-≤ (den-pos h) p))
                   (ℤ.<-resp-≈ refl (ZS.xy∙z≈xz∙y _ _ _ _) (ℤ.·-mono-< (den-pos f) q)))

  0<F⇔ : ∀ {f : Γ ⇒ Frac} → 0F <F f ⇔ ℤ.0# ℤ.< num f
  0<F⇔ = mk⇔ (ℤ.<-resp-≈ l r) (ℤ.<-resp-≈ (⟺ l) (⟺ r))
    where
    l = ZR.*-cong _ num-0F refl ○ ZR.zeroˡ _ _
    r = ZR.*-cong _ refl den-0F ○ ZR.*-identityʳ _ _

  ⊞-mono-< : ∀ {f g h : Γ ⇒ Frac} → f <F g → f ⊞ h <F g ⊞ h
  ⊞-mono-< {f = f} {g} {h} p = ℤ.<-resp-≈
    (⟺ (ZR.*-cong _ (num-⊞ f h) (den-⊞ g h) ○ lemE _ _ _ _ _))
    (⟺ (ZR.*-cong _ (num-⊞ g h) (den-⊞ f h) ○ lemE _ _ _ _ _
       ○ ZR.+-cong _ refl (ZR.*-cong _ refl (ZR.*-comm _ _ _))))
    (ℤ.+-mono-< _ (ℤ.·-mono-< (ℤ.·-pos (den-pos h) (den-pos h)) p))

  <-asym′ : ∀ {x y : Γ ⇒ Q} → x QR.< y → y QR.< x → IsInitial Γ
  <-asym′ p q = ℤ.<-asym (to <-cross p) (to <-cross q)

  <-cotrans′ : ∀ {x y : Γ ⇒ Q} → x QR.< y → ∀ z →
               Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c QR.< z ∘ e₁ c × z ∘ e₂ c QR.< y ∘ e₂ c)
  <-cotrans′ {x = x} {y} p z = go (ℤ.compare (num (ι ∘ x) ℤ.· den (ι ∘ z)) (num (ι ∘ z) ℤ.· den (ι ∘ x)))
    where
    go : Σ[ c ∈ BinaryCover _ ]
           ((num (ι ∘ x) ℤ.· den (ι ∘ z)) ∘ e₁ c ℤ.< (num (ι ∘ z) ℤ.· den (ι ∘ x)) ∘ e₁ c
           × (num (ι ∘ z) ℤ.· den (ι ∘ x)) ∘ e₂ c ℤ.≤ (num (ι ∘ x) ℤ.· den (ι ∘ z)) ∘ e₂ c) →
         Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c QR.< z ∘ e₁ c × z ∘ e₂ c QR.< y ∘ e₂ c)
    go (c , l , r) = c , <-at (e₁ c) (<F-stable (e₁ c) l)
      , <-at (e₂ c) (≤F-<F-trans (≤F-stable (e₂ c) r) (<F-stable (e₂ c) (ℤ.<-stable (e₂ c) (to <-cross p))))

  ≤-antisym′ : ∀ {x y : Γ ⇒ Q} → x QR.≤ y → y QR.≤ x → x ≈ y
  ≤-antisym′ {x = x} {y} p q = Q-ext (ℤ.≤-antisym (half p) (half q))
    where
    half : ∀ {a b : Γ ⇒ Q} → a QR.≤ b → num (ι ∘ a) ℤ.· den (ι ∘ b) ℤ.≤ num (ι ∘ b) ℤ.· den (ι ∘ a)
    half h = ℤ.¬<⇒≤ λ g r → QR._≤_.refute h g (<-at g (<F-stable g r))

  0<1′ : 0# {⊤} QR.< 1#
  0<1′ = from <-cross (<F-resp-~ (~-sym ι-0) (~-sym ι-1)
    (ℤ.<-resp-≈ (⟺ (ZR.*-cong _ num-0F den-1F ○ ZR.*-identityʳ _ _))
                (⟺ (ZR.*-cong _ num-1F den-0F ○ ZR.*-identityʳ _ _)) ℤ.0<1))

  +-mono-<′ : ∀ {x y : Γ ⇒ Q} (z : Γ ⇒ Q) → x QR.< y → x + z QR.< y + z
  +-mono-<′ {x = x} {y} z p =
    from <-cross (<F-resp-~ (~-sym (ι-+ x z)) (~-sym (ι-+ y z)) (⊞-mono-< (to <-cross p)))

  ·-pos′ : ∀ {x y : Γ ⇒ Q} → 0# QR.< x → 0# QR.< y → 0# QR.< x · y
  ·-pos′ {x = x} {y} p q = from <-cross (<F-resp-~ (~-sym ι-0) (~-sym (ι-· x y))
    (from 0<F⇔ (ℤ.<-resp-≈ refl (⟺ (num-⊠ _ _)) (ℤ.·-pos (pos p) (pos q)))))
    where
    pos : ∀ {w : Γ ⇒ Q} → 0# QR.< w → ℤ.0# ℤ.< num (ι ∘ w)
    pos h = to 0<F⇔ (<F-resp-~ ι-0 ~-refl (to <-cross h))

  -- The inverse.
  num-invF : ∀ (f : Γ ⇒ Frac) → num (invF ∘ f) ≈ (sgn ∘ num f) ℤ.· den f
  num-invF f = sym-assoc ○ (project₁ ⟩∘⟨refl) ○ ℤ.∘-· _ _ _
             ○ ZR.*-cong _ assoc (assoc ○ (refl⟩∘⟨ assoc))

  den-invF : ∀ (f : Γ ⇒ Frac) → den (invF ∘ f) ≈ fromℕ ∘ s ∘ ℕ.pred ∘ abs ∘ num f
  den-invF f = refl⟩∘⟨ refl⟩∘⟨ (sym-assoc ○ (project₂ ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ assoc))

  -- When |p| = k + 1, p/d · d sgn p/|p| = 1.
  ⊠-invF : ∀ (f : Γ ⇒ Frac) → Σ[ k ∈ Γ ⇒ N ] (abs ∘ num f ≈ ℕ.suc k) → f ⊠ (invF ∘ f) ~ 1F
  ⊠-invF f (k , h) =
    ZR.*-cong _ refl den-1F ○ ZR.*-identityʳ _ _
    ○ num-⊠ f _ ○ ZR.*-cong _ refl (num-invF f) ○ ⟺ (ZR.*-assoc _ _ _ _)
    ○ ZR.*-cong _ (ZR.*-comm _ _ _ ○ ℤ.sgn-· (num f)) refl ○ ZR.*-comm _ _ _
    ○ ZR.*-cong _ refl (⟺ (den-invF f ○ (refl⟩∘⟨ sp))) ○ ⟺ (den-⊠ f _)
    ○ ⟺ (ZR.*-identityˡ _ _) ○ ZR.*-cong _ (⟺ num-1F) refl
    where
    sp : s ∘ ℕ.pred ∘ abs ∘ num f ≈ abs ∘ num f
    sp = (refl⟩∘⟨ refl⟩∘⟨ h) ○ (refl⟩∘⟨ ℕ.pred-suc k) ○ ⟺ h

  ι-inv : ∀ (x : Γ ⇒ Q) → ι ∘ invQ ∘ x ~ invF ∘ (ι ∘ x)
  ι-inv x = ≈⇒~ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ assoc))) ~∙ ι-norm _

  inv-at : ∀ (x : Γ ⇒ Q) → Σ[ k ∈ Γ ⇒ N ] (abs ∘ num (ι ∘ x) ≈ ℕ.suc k) → x · (invQ ∘ x) ≈ 1#
  inv-at x h = Q-ext (ι-· x (invQ ∘ x) ~∙ ⊠-cong ~-refl (ι-inv x) ~∙ ⊠-invF (ι ∘ x) h ~∙ ~-sym ι-1)

  <0F⇔ : ∀ {f : Γ ⇒ Frac} → f <F 0F ⇔ num f ℤ.< ℤ.0#
  <0F⇔ = mk⇔ (ℤ.<-resp-≈ l r) (ℤ.<-resp-≈ (⟺ l) (⟺ r))
    where
    l = ZR.*-cong _ refl den-0F ○ ZR.*-identityʳ _ _
    r = ZR.*-cong _ num-0F refl ○ ZR.zeroˡ _ _

  neg-num : ∀ {x : Γ ⇒ Q} → x QR.< 0# → num (ι ∘ x) ℤ.< ℤ.0#
  neg-num h = to <0F⇔ (<F-resp-~ ~-refl ι-0 (to <-cross h))

  pos-num : ∀ {x : Γ ⇒ Q} → 0# QR.< x → ℤ.0# ℤ.< num (ι ∘ x)
  pos-num h = to 0<F⇔ (<F-resp-~ ι-0 ~-refl (to <-cross h))

  num-neg : ∀ {x : Γ ⇒ Q} → num (ι ∘ x) ℤ.< ℤ.0# → x QR.< 0#
  num-neg h = from <-cross (<F-resp-~ ~-refl (~-sym ι-0) (from <0F⇔ h))

  num-pos : ∀ {x : Γ ⇒ Q} → ℤ.0# ℤ.< num (ι ∘ x) → 0# QR.< x
  num-pos h = from <-cross (<F-resp-~ (~-sym ι-0) ~-refl (from 0<F⇔ h))

  nι-∘ : ∀ (x : Γ ⇒ Q) (g : Δ ⇒ Γ) → num (ι ∘ x) ∘ g ≈ num (ι ∘ x ∘ g)
  nι-∘ x g = ∘-num _ g ○ (refl⟩∘⟨ assoc)

  #-split : ∀ {x : Γ ⇒ Q} → x QR.# 0# →
            Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c QR.< 0# × 0# QR.< x ∘ e₂ c)
  #-split p =
    let (c , l , r) = to QR.#⇔ p
    in c , ⊩-resp-≈ (⟨⟩-cong₂ refl (∘-0 _)) l
         , ⊩-resp-≈ (⟨⟩-cong₂ (∘-0 _) refl) r

  inv-correct′ : ∀ {x : Γ ⇒ Q} → x QR.# 0# → x · (invQ ∘ x) ≈ 1#
  inv-correct′ {x = x} p = go (#-split p)
    where
    piece : ∀ {Δ} (g : Δ ⇒ _) → x ∘ g · invQ ∘ x ∘ g ≈ 1# → (x · (invQ ∘ x)) ∘ g ≈ 1# ∘ g
    piece g h = ∘-· _ _ g ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl assoc) ○ h ○ ⟺ (∘-1 g)
    go : Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c QR.< 0# × 0# QR.< x ∘ e₂ c) → x · (invQ ∘ x) ≈ 1#
    go (c , l , r) = ℕ.glue-≈ c
      (piece (e₁ c) (inv-at _ (_ , ℤ.neg⇒abs (neg-num l))))
      (piece (e₂ c) (inv-at _ (_ , ℤ.pos⇒abs (pos-num r))))

  #⇒invertible′ : ∀ {x : Γ ⇒ Q} → x QR.# 0# →
                  Locally (λ k → Σ[ y ∈ _ ⇒ Q ] ((x ∘ k) · y ≈ 1#))
  #⇒invertible′ {x = x} p = go (#-split p)
    where
    go : Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c QR.< 0# × 0# QR.< x ∘ e₂ c) →
         Locally (λ k → Σ[ y ∈ _ ⇒ Q ] ((x ∘ k) · y ≈ 1#))
    go (c , _ , _) = record { cover = [ e₁ c , e₂ c ] ; covers = BinaryCover.covers c }
      ▸ ( invQ ∘ x ∘ [ e₁ c , e₂ c ]
        , inv-correct′ (⊩-resp-≈ (⟨⟩-cong₂ refl (∘-0 _)) (QR.#-stable [ e₁ c , e₂ c ] p)))

  -- If x · y = 1 then the numerator of x is apart from 0: split on its sign;
  -- where it is 0, so is x · y, which is positive.
  glue# : ∀ {w : Γ ⇒ Q} (c : BinaryCover Γ) → w ∘ e₁ c QR.# 0# → w ∘ e₂ c QR.# 0# → w QR.# 0#
  glue# {w = w} c p q = ⊩-local′ {φ = QR.#ₛ} (BinaryCover.covers c)
    (⊩-[] {φ = QR.#ₛ} (⊩-resp-≈ split p) (⊩-resp-≈ split q))
    where
    split : ∀ {Δ} {g : Δ ⇒ _} → ⟨ w ∘ g , 0# ⟩ ≈ ⟨ w , 0# ⟩ ∘ g
    split = ⟨⟩-cong₂ refl (⟺ (∘-0 _)) ○ ⟺ ⟨⟩∘

  invertible⇒#′ : ∀ {x y : Γ ⇒ Q} → x · y ≈ 1# → x QR.# 0#
  invertible⇒#′ {Γ = Γ} {x = x} {y} h = go₁ (ℤ.compare nx ℤ.0#)
    where
    nx ny : Γ ⇒ Z
    nx = num (ι ∘ x)
    ny = num (ι ∘ y)
    xy~1 : ι ∘ x ⊠ ι ∘ y ~ 1F
    xy~1 = ~-sym (ι-· x y) ~∙ ≈⇒~ (refl⟩∘⟨ h) ~∙ ι-1
    prod : ℤ.0# ℤ.< nx ℤ.· ny
    prod = ℤ.<-resp-≈ refl
      (⟺ (den-⊠ _ _) ○ ⟺ (ZR.*-identityˡ _ _) ○ ZR.*-cong _ (⟺ num-1F) refl ○ ⟺ xy~1
       ○ ZR.*-cong _ (num-⊠ _ _) den-1F ○ ZR.*-identityʳ _ _)
      (ℤ.·-pos (den-pos (ι ∘ x)) (den-pos (ι ∘ y)))
    go₂ : ∀ {Δ} (g : Δ ⇒ Γ) → ℤ.0# ∘ g ℤ.≤ nx ∘ g →
          Σ[ c ∈ BinaryCover Δ ] (ℤ.0# ∘ e₁ c ℤ.< (nx ∘ g) ∘ e₁ c × (nx ∘ g) ∘ e₂ c ℤ.≤ ℤ.0# ∘ e₂ c) →
          x ∘ g QR.# 0#
    go₂ g r (c , l , r′) = glue# c
      (QR.#-inr (num-pos (ℤ.<-resp-≈ (ℤ.∘-0 _) ((nι-∘ x g ⟩∘⟨refl) ○ nι-∘ (x ∘ g) (e₁ c)) l)))
      (⊩-initial {φ = QR.#ₛ} (ℤ.<-irrefl (ℤ.<-resp-≈ (ℤ.∘-0 _) zero-prod (ℤ.<-stable (g ∘ e₂ c) prod))))
      where
      z : nx ∘ g ∘ e₂ c ≈ ℤ.0#
      z = ℤ.≤-antisym (ℤ.≤-resp-≈ assoc (ℤ.∘-0 _) r′)
                      (ℤ.≤-resp-≈ ((ℤ.∘-0 _ ⟩∘⟨refl) ○ ℤ.∘-0 _) assoc (ℤ.≤-stable (e₂ c) r))
      zero-prod : (nx ℤ.· ny) ∘ g ∘ e₂ c ≈ ℤ.0#
      zero-prod = ℤ.∘-· _ _ _ ○ ZR.*-cong _ z refl ○ ZR.zeroˡ _ _
    go₁ : Σ[ c ∈ BinaryCover Γ ] (nx ∘ e₁ c ℤ.< ℤ.0# ∘ e₁ c × ℤ.0# ∘ e₂ c ℤ.≤ nx ∘ e₂ c) →
          x QR.# 0#
    go₁ (c , l , r) = glue# c
      (QR.#-inl (num-neg (ℤ.<-resp-≈ (nι-∘ x (e₁ c)) (ℤ.∘-0 _) l)))
      (go₂ (e₂ c) r (ℤ.compare ℤ.0# (nx ∘ e₂ c)))

isOrderedField : IsOrderedField ℚ-ring
isOrderedField = record
  { isPseudoOrder = record
    { <ₛ           = <ₛ
    ; <-asym       = <-asym′
    ; <-cotrans    = <-cotrans′
    ; ≤-antisym    = ≤-antisym′
    }
  ; 0<1          = 0<1′
  ; +-mono-<     = +-mono-<′
  ; ·-pos        = ·-pos′
  ; #⇒invertible = #⇒invertible′
  ; invertible⇒# = invertible⇒#′
  }

ℚ : OrderedField
ℚ = record { commutativeRing = ℚ-ring ; isOrderedField = isOrderedField }

open OrderedField ℚ public using (_<_; _≤_; _#_)

------------------------------------------------------------------------
-- Q is discrete, and inverses are global

private
  <-at⁻ : ∀ {x y : Γ ⇒ Q} (k : Δ ⇒ Γ) → x ∘ k QR.< y ∘ k → (ι ∘ x) ∘ k <F (ι ∘ y) ∘ k
  <-at⁻ k h = ℤ.<-resp-≈ (ZR.*-cong _ (num-cong sym-assoc) (den-cong sym-assoc))
                         (ZR.*-cong _ (num-cong sym-assoc) (den-cong sym-assoc)) (to <-cross h)

  ≤-stableQ : ∀ {x y : Γ ⇒ Q} (g : Δ ⇒ Γ) → x QR.≤ y → x ∘ g QR.≤ y ∘ g
  ≤-stableQ g p = QR.mk≤ λ {_} h q →
    QR._≤_.refute p (g ∘ h) (⊩-resp-≈ (⟨⟩-cong₂ assoc assoc) q)


  compare′ : ∀ (x y : Γ ⇒ Q) →
             Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c QR.< y ∘ e₁ c × y ∘ e₂ c QR.≤ x ∘ e₂ c)
  compare′ x y = go (ℤ.compare (num (ι ∘ x) ℤ.· den (ι ∘ y)) (num (ι ∘ y) ℤ.· den (ι ∘ x)))
    where
    go : Σ[ c ∈ BinaryCover _ ]
           ((num (ι ∘ x) ℤ.· den (ι ∘ y)) ∘ e₁ c ℤ.< (num (ι ∘ y) ℤ.· den (ι ∘ x)) ∘ e₁ c
           × (num (ι ∘ y) ℤ.· den (ι ∘ x)) ∘ e₂ c ℤ.≤ (num (ι ∘ x) ℤ.· den (ι ∘ y)) ∘ e₂ c) →
         Σ[ c ∈ BinaryCover _ ] (x ∘ e₁ c QR.< y ∘ e₁ c × y ∘ e₂ c QR.≤ x ∘ e₂ c)
    go (c , l , r) = c , <-at (e₁ c) (<F-stable (e₁ c) l) , QR.mk≤ λ {_} g h →
      ℤ.<-irrefl (≤F-<F-trans (≤F-stable (e₂ c ∘ g) (ℤ.≤-resp-≈ assoc assoc (ℤ.≤-stable g r)))
                              (<-at⁻ (e₂ c ∘ g) (⊩-resp-≈ (⟨⟩-cong₂ assoc assoc) h)))

  ≟-split′ : ∀ (x y : Γ ⇒ Q) →
             Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c ≈ y ∘ e₁ c × x ∘ e₂ c QR.# y ∘ e₂ c)
  ≟-split′ {Γ = Γ} x y = to (sound Dᶠ ((tt , x) , y)) (go₁ (compare′ x y))
    where
    eqᶠ apᶠ Dᶠ : Fm (∙ ▹ Q ▹ Q)
    eqᶠ = v₁ ≐ v₀
    apᶠ = ‵⟨ v₁ , v₀ ⟩ ∈ᶠ QR.#ₛ
    Dᶠ  = eqᶠ ∨ᶠ apᶠ
    go₂ : ∀ {Δ} (g : Δ ⇒ Γ) → y ∘ g QR.≤ x ∘ g →
          Σ[ c ∈ BinaryCover Δ ] ((y ∘ g) ∘ e₁ c QR.< (x ∘ g) ∘ e₁ c × (x ∘ g) ∘ e₂ c QR.≤ (y ∘ g) ∘ e₂ c) →
          ⟨ x ∘ g , y ∘ g ⟩ ⊩ ⟦ Dᶠ ⟧ᶠ
    go₂ g r (c , l , r′) = ⊩-glue {φ = ⟦ Dᶠ ⟧ᶠ} c
      (⊩-resp-≈ (⟺ ⟨⟩∘) (from (sound Dᶠ _) (⊨-∨₂ eqᶠ apᶠ (QR.#-inr l))))
      (⊩-resp-≈ (⟺ ⟨⟩∘) (from (sound Dᶠ _) (⊨-∨₁ eqᶠ apᶠ (≤-antisym′ r′ (≤-stableQ (e₂ c) r)))))
    go₁ : Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c QR.< y ∘ e₁ c × y ∘ e₂ c QR.≤ x ∘ e₂ c) →
          ⟨ x , y ⟩ ⊩ ⟦ Dᶠ ⟧ᶠ
    go₁ (c , l , r) = ⊩-glue {φ = ⟦ Dᶠ ⟧ᶠ} c
      (⊩-resp-≈ (⟺ ⟨⟩∘) (from (sound Dᶠ _) (⊨-∨₂ eqᶠ apᶠ (QR.#-inl l))))
      (⊩-resp-≈ (⟺ ⟨⟩∘) (go₂ (e₂ c) r (compare′ (y ∘ e₂ c) (x ∘ e₂ c))))

-- Equality is decidable: the stage splits into x = y and x # y.
≟-split : ∀ (x y : Γ ⇒ Q) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c ≈ y ∘ e₁ c × x ∘ e₂ c # y ∘ e₂ c)
≟-split = ≟-split′

-- The order is decidable.
compare : ∀ (x y : Γ ⇒ Q) →
          Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < y ∘ e₁ c × y ∘ e₂ c ≤ x ∘ e₂ c)
compare = compare′

-- The order as a boolean test, for definitions by cases.
lt? : Q ×ᶜ Q ⇒ 𝟚
lt? = (ℤ.pos? ∘ ℤ.addᶻ ∘ ⟨ π₂ , ℤ.negᶻ ∘ π₁ ⟩) ∘ cross

<?-correct : ∀ {x y : Γ ⇒ Q} → x < y ⇔ lt? ∘ ⟨ x , y ⟩ ≈ ℕ.true
<?-correct {x = x} {y} = mk⇔
  (λ p → ⟺ eq ○ to ℕ.⊩-true (to (sound ℤ.<ᶠ ((tt , π₁ ∘ cross ∘ ⟨ x , y ⟩) , π₂ ∘ cross ∘ ⟨ x , y ⟩))
                  (⊩-resp-≈ (⟺ g-η) (to (sound <ᶠ ((tt , x) , y)) p))))
  (λ t → from (sound <ᶠ ((tt , x) , y))
           (⊩-resp-≈ g-η (from (sound ℤ.<ᶠ ((tt , π₁ ∘ cross ∘ ⟨ x , y ⟩) , π₂ ∘ cross ∘ ⟨ x , y ⟩))
             (from ℕ.⊩-true (eq ○ t)))))
  where
  eq : (ℤ.pos? ∘ ℤ.addᶻ) ∘ ⟨ π₂ ∘ cross ∘ ⟨ x , y ⟩ , ℤ.negᶻ ∘ π₁ ∘ cross ∘ ⟨ x , y ⟩ ⟩
     ≈ lt? ∘ ⟨ x , y ⟩
  eq = begin
    (ℤ.pos? ∘ ℤ.addᶻ) ∘ ⟨ π₂ ∘ cross ∘ ⟨ x , y ⟩ , ℤ.negᶻ ∘ π₁ ∘ cross ∘ ⟨ x , y ⟩ ⟩
      ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ refl sym-assoc ⟩
    (ℤ.pos? ∘ ℤ.addᶻ) ∘ ⟨ π₂ ∘ cross ∘ ⟨ x , y ⟩ , (ℤ.negᶻ ∘ π₁) ∘ (cross ∘ ⟨ x , y ⟩) ⟩
      ≈⟨ refl⟩∘⟨ ⟨⟩∘ ⟨
    (ℤ.pos? ∘ ℤ.addᶻ) ∘ (⟨ π₂ , ℤ.negᶻ ∘ π₁ ⟩ ∘ (cross ∘ ⟨ x , y ⟩))
      ≈⟨ sym-assoc ⟩
    ((ℤ.pos? ∘ ℤ.addᶻ) ∘ ⟨ π₂ , ℤ.negᶻ ∘ π₁ ⟩) ∘ (cross ∘ ⟨ x , y ⟩)
      ≈⟨ sym-assoc ⟩
    (((ℤ.pos? ∘ ℤ.addᶻ) ∘ ⟨ π₂ , ℤ.negᶻ ∘ π₁ ⟩) ∘ cross) ∘ ⟨ x , y ⟩
      ≈⟨ (assoc ⟩∘⟨refl) ⟩∘⟨refl ⟩
    lt? ∘ ⟨ x , y ⟩
      ∎

inv-correct : ∀ {x : Γ ⇒ Q} → x # 0# → x · (invQ ∘ x) ≈ 1#
inv-correct = inv-correct′

------------------------------------------------------------------------
-- Z inside Q

fromℤ : Z ⇒ Q
fromℤ = norm ∘ ⟨ id , ℕ.zero ⟩

private
  module QA (Γ : Obj) = Alg.CommutativeRing (homRing Γ)

  -- m / 1
  int : Γ ⇒ Z → Γ ⇒ Frac
  int m = ⟨ m , ℕ.zero ⟩

  num-int : ∀ (m : Γ ⇒ Z) → num (int m) ≈ m
  num-int m = project₁

  den-int : ∀ (m : Γ ⇒ Z) → den (int m) ≈ ℤ.1#
  den-int m = (refl⟩∘⟨ refl⟩∘⟨ project₂) ○ ℤ.fromℕ-1

  nd-int : ∀ (a b : Γ ⇒ Z) → num (int a) ℤ.· den (int b) ≈ a
  nd-int a b = ZR.*-cong _ (num-int a) (den-int b) ○ ZR.*-identityʳ _ a

  ι-fromℤ : ∀ (m : Γ ⇒ Z) → ι ∘ fromℤ ∘ m ~ int m
  ι-fromℤ m = ≈⇒~ (refl⟩∘⟨ assoc) ~∙ ι-norm _ ~∙ ≈⇒~ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (ℕ.∘-zero _))

  int-+ : ∀ (m n : Γ ⇒ Z) → int m ⊞ int n ~ int (m ℤ.+ n)
  int-+ m n = ~-nd (num-⊞ _ _ ○ ZR.+-cong _ (nd-int m n) (nd-int n m))
                   (den-⊞ _ _ ○ ZR.*-cong _ (den-int m) (den-int n) ○ ZR.*-identityʳ _ _)
                   (num-int _) (den-int _) refl

  int-· : ∀ (m n : Γ ⇒ Z) → int m ⊠ int n ~ int (m ℤ.· n)
  int-· m n = ~-nd (num-⊠ _ _ ○ ZR.*-cong _ (num-int m) (num-int n))
                   (den-⊠ _ _ ○ ZR.*-cong _ (den-int m) (den-int n) ○ ZR.*-identityʳ _ _)
                   (num-int _) (den-int _) refl

fromℤ⇒ : CommutativeRing⇒ ℤ.ℤ ℚ-ring
fromℤ⇒ = elementHom fromℤ
  (λ x y → Q-ext (ι-fromℤ _ ~∙ ~-sym (int-+ x y) ~∙ ~-sym (⊞-cong (ι-fromℤ x) (ι-fromℤ y))
                  ~∙ ~-sym (ι-+ _ _)))
  (λ x y → Q-ext (ι-fromℤ _ ~∙ ~-sym (int-· x y) ~∙ ~-sym (⊠-cong (ι-fromℤ x) (ι-fromℤ y))
                  ~∙ ~-sym (ι-· _ _)))
  (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (identityˡ ○ ⟺ (elimʳ (!-unique id))) (ℕ.∘-zero _))))
  (assoc ○ (refl⟩∘⟨ (⟨⟩∘ ○ ⟨⟩-cong₂ (identityˡ ○ ⟺ (elimʳ (!-unique id))) (ℕ.∘-zero _))))

fromℤ-<⇔ : ∀ {m n : Γ ⇒ Z} → fromℤ ∘ m < fromℤ ∘ n ⇔ m ℤ.< n
fromℤ-<⇔ {m = m} {n} = mk⇔
  (λ p → ℤ.<-resp-≈ {x = num (int m) ℤ.· den (int n)} {m} {num (int n) ℤ.· den (int m)} {n}
           (nd-int m n) (nd-int n m)
           (<F-resp-~ {f = ι ∘ fromℤ ∘ m} {int m} {ι ∘ fromℤ ∘ n} {int n} (ι-fromℤ m) (ι-fromℤ n)
              (to (<-cross {x = fromℤ ∘ m} {fromℤ ∘ n}) p)))
  (λ q → from (<-cross {x = fromℤ ∘ m} {fromℤ ∘ n})
           (<F-resp-~ {f = int m} {ι ∘ fromℤ ∘ m} {int n} {ι ∘ fromℤ ∘ n}
              (~-sym (ι-fromℤ m)) (~-sym (ι-fromℤ n))
              (ℤ.<-resp-≈ {x = m} {num (int m) ℤ.· den (int n)} {n} {num (int n) ℤ.· den (int m)}
                 (⟺ (nd-int m n)) (⟺ (nd-int n m)) q)))

fromℤ-injective : ∀ {m n : Γ ⇒ Z} → fromℤ ∘ m ≈ fromℤ ∘ n → m ≈ n
fromℤ-injective {m = m} {n} h =
  ⟺ (nd-int m n) ○ (~-sym (ι-fromℤ m) ~∙ ≈⇒~ (refl⟩∘⟨ h) ~∙ ι-fromℤ n) ○ nd-int n m

-- x times its denominator is its numerator.
x-den : ∀ (x : Γ ⇒ Q) → x · (fromℤ ∘ den (ι ∘ x)) ≈ fromℤ ∘ num (ι ∘ x)
x-den x = Q-ext (ι-· x _ ~∙ ⊠-cong ~-refl (ι-fromℤ _)
              ~∙ ~-nd (num-⊠ _ _ ○ ZR.*-cong _ refl (num-int _))
                      (den-⊠ _ _ ○ ZR.*-cong _ refl (den-int _) ○ ZR.*-identityʳ _ _)
                      (num-int _) (den-int _) (ZR.*-identityʳ _ _)
              ~∙ ~-sym (ι-fromℤ _))

-- Every fraction is a quotient of integers.
fraction : ∀ (x : Γ ⇒ Q) →
           x ≈ fromℤ ∘ num (ι ∘ x) · invQ ∘ fromℤ ∘ den (ι ∘ x)
fraction x =
  ⟺ (QA.*-identityʳ _ x) ○ QA.*-cong _ refl (⟺ (inv-correct b#)) ○ ⟺ (QA.*-assoc _ _ _ _)
  ○ QA.*-cong _ (x-den x) refl
  where
  b# : fromℤ ∘ den (ι ∘ x) # 0#
  b# = QR.#-inr (from <-cross (<F-resp-~ (~-sym ι-0) (~-sym (ι-fromℤ _))
         (from 0<F⇔ (ℤ.<-resp-≈ refl (⟺ (num-int _)) (den-pos (ι ∘ x))))))

-- Archimedean: every rational is below some natural number.
archimedean : ∀ (x : Γ ⇒ Q) → Σ[ n ∈ Γ ⇒ N ] x < fromℤ ∘ fromℕ ∘ n
archimedean x = ℕ.suc (ℤ.dpos (num (ι ∘ x)))
  , from <-cross (<F-resp-~ ~-refl (~-sym (ι-fromℤ _))
      (ℤ.<-resp-≈ (⟺ (ZR.*-cong _ refl (den-int _) ○ ZR.*-identityʳ _ _))
                  (⟺ (ZR.*-cong _ (num-int _) refl))
                  (ℤ.<-scaled (num (ι ∘ x)) (π₂ ∘ ι ∘ x))))

------------------------------------------------------------------------
-- Q is a rationals object: the initial ring object in which every
-- n + 1 is invertible. The map into R sends p/(q+1) ↦ p · (q+1)⁻¹.

open import Categories.Object.NumberObjects cartesian pnno
import Categories.Object.Integers.Universal
module ℤᵁ = Categories.Object.Integers.Universal regular extensive pnno

-- 1/(n+1)
recip : N ⇒ Q
recip = norm ∘ ⟨ ℤ.1# , id ⟩

positivesInvertible : PositivesInvertible ℚ-ring
positivesInvertible = recip
  , ((refl⟩∘⟨ ⟨⟩-cong₂ fromℕᴿ-Q refl)
  ○ Q-ext (ι-· _ _ ~∙ ⊠-cong (ι-fromℤ _) (ι-norm _)
           ~∙ ~-nd (num-⊠ _ _ ○ ZR.*-cong _ (num-int _) project₁ ○ ZR.*-identityʳ _ _)
                   (den-⊠ _ _ ○ ZR.*-cong _ (den-int _) (refl⟩∘⟨ ((refl⟩∘⟨ project₂) ○ identityʳ))
                    ○ ZR.*-identityˡ _ _)
                   num-1F den-1F (ZR.*-comm _ _ _)
           ~∙ ~-sym ι-1))
  where
  fromℕᴿ-Q : fromℕᴿ ℚ-ring ∘ s ≈ fromℤ ∘ fromℕ ∘ s
  fromℕᴿ-Q = (⟺ (fromℕᴿ-natural fromℤ⇒) ⟩∘⟨refl) ○ ((refl⟩∘⟨ ℤᵁ.fromℕᴿ-ℤ) ⟩∘⟨refl) ○ assoc

-- n · 1 in Q is the integer n.
fromℕᴿ-Q : ∀ (n : Γ ⇒ N) → fromℕᴿ ℚ-ring ∘ n ≈ fromℤ ∘ fromℕ ∘ n
fromℕᴿ-Q n = (⟺ (fromℕᴿ-natural fromℤ⇒) ⟩∘⟨refl) ○ ((refl⟩∘⟨ ℤᵁ.fromℕᴿ-ℤ) ⟩∘⟨refl) ○ assoc

-- Every rational is a difference of naturals over a positive natural,
-- x · (d+1) = a − b.  A record over any commutative ring, so that users
-- generic in the ring can name it without comparing its equation.
record Fraction (R : CommutativeRing) (x : Γ ⇒ CommutativeRing.Carrier R) : Set (ℓ ⊔ e) where
  constructor fractionᶠ
  field
    above below pred-denominator : Γ ⇒ N
    equation : CommutativeRing._·_ R x (fromℕᴿ R ∘ ℕ.suc pred-denominator)
               ≈ CommutativeRing._-_ R (fromℕᴿ R ∘ above) (fromℕᴿ R ∘ below)

diff-fraction : ∀ (x : Γ ⇒ Q) → Fraction ℚ-ring x
diff-fraction x = fractionᶠ (ℤ.dpos (num (ι ∘ x))) (ℤ.dneg (num (ι ∘ x))) (π₂ ∘ ι ∘ x)
  (QA.*-cong _ refl (fromℕᴿ-Q (ℕ.suc (π₂ ∘ ι ∘ x))) ○ x-den x
   ○ (ℤᵁ.toRing-unique ℚ-ring fromℤ⇒ ⟩∘⟨ ℤᵁ.split (num (ι ∘ x)))
   ○ ℤᵁ.toRing-⊖ ℚ-ring _ _)

-- A positive rational is a quotient of positive naturals: y · (b+1) = a+1.
pos-fraction : ∀ {y : Γ ⇒ Q} → 0# < y →
               Σ[ a ∈ Γ ⇒ N ] Σ[ b ∈ Γ ⇒ N ]
                 y · (fromℕᴿ ℚ-ring ∘ ℕ.suc b) ≈ fromℕᴿ ℚ-ring ∘ ℕ.suc a
pos-fraction {Γ = Γ} {y} 0<y = a , b , eq
  where
  module QO = OrderedField ℚ
  n′ = num (ι ∘ y)
  a b : Γ ⇒ N
  a = ℤ.dpos n′ ℕ.∸ ℕ.suc (ℤ.dneg n′)
  b = π₂ ∘ ι ∘ y

  0<D : 0# < fromℤ ∘ den (ι ∘ y)
  0<D = QO.<-resp-≈ (arr-0# fromℤ⇒) refl (from fromℤ-<⇔ (ℤ.fromℕ-suc-pos b))

  0<n : ℤ.0# ℤ.< n′
  0<n = to fromℤ-<⇔ (QO.<-resp-≈ (⟺ (arr-0# fromℤ⇒)) (x-den y) (QO.·-pos 0<y 0<D))

  eq : y · (fromℕᴿ ℚ-ring ∘ ℕ.suc b) ≈ fromℕᴿ ℚ-ring ∘ ℕ.suc a
  eq = QA.*-cong _ refl (fromℕᴿ-Q (ℕ.suc b)) ○ x-den y
     ○ (refl⟩∘⟨ ℤ.pos⇒suc 0<n) ○ ⟺ (fromℕᴿ-Q (ℕ.suc a))

module _ (R : CommutativeRing) ((r , r-inv) : PositivesInvertible R) where
  open CommutativeRing R using ()
    renaming (Carrier to Cᴿ; mul to mulᴿ; zero to zeroᴿ; one to oneᴿ; _+_ to _+ᴿ_; _·_ to _·ᴿ_;
              0# to 0ᴿ; 1# to 1ᴿ; homRing to homRingᴿ; ∘-· to ∘-·ᴿ; ∘-1 to ∘-1ᴿ)

  private
    module RA (Γ : Obj) = Alg.CommutativeRing (homRingᴿ Γ)
    module RS (Γ : Obj) = CSProps (RA.*-commutativeSemigroup Γ)

    T : Z ⇒ Cᴿ
    T = ℤᵁ.toRing R

    T⇒ : CommutativeRing⇒ ℤ.ℤ R
    T⇒ = ℤᵁ.toRing⇒ R

    F : N ⇒ Cᴿ
    F = fromℕᴿ R

    ·-cong′ : ∀ {Γ} {a a′ b b′ : Γ ⇒ Cᴿ} → a ≈ a′ → b ≈ b′ → a ·ᴿ b ≈ a′ ·ᴿ b′
    ·-cong′ p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

    +-cong′ : ∀ {Γ} {a a′ b b′ : Γ ⇒ Cᴿ} → a ≈ a′ → b ≈ b′ → a +ᴿ b ≈ a′ +ᴿ b′
    +-cong′ p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

    -- The value p · (q + 1)⁻¹ of a fraction p/(q+1), and the image of its denominator.
    val D : ∀ {Γ} → Γ ⇒ Frac → Γ ⇒ Cᴿ
    val f = (T ∘ num f) ·ᴿ (r ∘ π₂ ∘ f)
    D f = T ∘ den f

    D-inv : ∀ {Γ} (f : Γ ⇒ Frac) → D f ·ᴿ (r ∘ π₂ ∘ f) ≈ 1ᴿ
    D-inv f = ·-cong′ (pullˡ inject₁ ○ sym-assoc) refl
            ○ ⟺ (∘-·ᴿ (F ∘ s) r (π₂ ∘ f)) ○ (r-inv ⟩∘⟨refl) ○ ∘-1ᴿ _

    val-spec : ∀ {Γ} (f : Γ ⇒ Frac) → val f ·ᴿ D f ≈ T ∘ num f
    val-spec {Γ} f = RA.*-assoc Γ _ _ _ ○ ·-cong′ refl (RA.*-comm Γ _ _ ○ D-inv f)
                   ○ RA.*-identityʳ Γ _

    cancel : ∀ {Γ} (f : Γ ⇒ Frac) {u v : Γ ⇒ Cᴿ} → u ·ᴿ D f ≈ v ·ᴿ D f → u ≈ v
    cancel {Γ} f {u} {v} h = begin
      u                                  ≈⟨ lem u ⟨
      (u ·ᴿ D f) ·ᴿ (r ∘ π₂ ∘ f)         ≈⟨ ·-cong′ h refl ⟩
      (v ·ᴿ D f) ·ᴿ (r ∘ π₂ ∘ f)         ≈⟨ lem v ⟩
      v                                  ∎
      where
      lem : ∀ w → (w ·ᴿ D f) ·ᴿ (r ∘ π₂ ∘ f) ≈ w
      lem w = RA.*-assoc Γ _ _ _ ○ ·-cong′ refl (D-inv f) ○ RA.*-identityʳ Γ _

    -- val f is the unique u with u · (q + 1) = p.
    char : ∀ {Γ} (f : Γ ⇒ Frac) (u : Γ ⇒ Cᴿ) → u ·ᴿ D f ≈ T ∘ num f → u ≈ val f
    char f u h = cancel f (h ○ ⟺ (val-spec f))

    T-· : ∀ {Γ} (a b : Γ ⇒ Z) → T ∘ (a ℤ.· b) ≈ (T ∘ a) ·ᴿ (T ∘ b)
    T-· = arr-· T⇒

    T-+ : ∀ {Γ} (a b : Γ ⇒ Z) → T ∘ (a ℤ.+ b) ≈ (T ∘ a) +ᴿ (T ∘ b)
    T-+ = arr-+ T⇒

    D-· : ∀ {Γ} {f g h : Γ ⇒ Frac} → den h ≈ den f ℤ.· den g → D h ≈ D f ·ᴿ D g
    D-· {f = f} {g} e = (refl⟩∘⟨ e) ○ T-· (den f) (den g)

    val-~ : ∀ {Γ} {f g : Γ ⇒ Frac} → f ~ g → val f ≈ val g
    val-~ {Γ} {f} {g} e = char g (val f) (cancel f (begin
      (val f ·ᴿ D g) ·ᴿ D f                  ≈⟨ RS.xy∙z≈xz∙y Γ _ _ _ ⟩
      (val f ·ᴿ D f) ·ᴿ D g                  ≈⟨ ·-cong′ (val-spec f) refl ⟩
      (T ∘ num f) ·ᴿ D g                     ≈⟨ T-· (num f) (den g) ⟨
      T ∘ (num f ℤ.· den g)                  ≈⟨ refl⟩∘⟨ e ⟩
      T ∘ (num g ℤ.· den f)                  ≈⟨ T-· (num g) (den f) ⟩
      (T ∘ num g) ·ᴿ D f                     ∎))

    val-⊞ : ∀ {Γ} (f g : Γ ⇒ Frac) → val (f ⊞ g) ≈ val f +ᴿ val g
    val-⊞ {Γ} f g = ⟺ (char (f ⊞ g) _ (begin
      (val f +ᴿ val g) ·ᴿ D (f ⊞ g)                  ≈⟨ ·-cong′ refl (D-· {f = f} {g} (den-⊞ f g)) ⟩
      (val f +ᴿ val g) ·ᴿ (D f ·ᴿ D g)               ≈⟨ RA.distribʳ Γ _ _ _ ⟩
      val f ·ᴿ (D f ·ᴿ D g) +ᴿ val g ·ᴿ (D f ·ᴿ D g) ≈⟨ +-cong′ (⟺ (RA.*-assoc Γ (val f) (D f) (D g)))
                                                          (·-cong′ refl (RA.*-comm Γ (D f) (D g))
                                                           ○ ⟺ (RA.*-assoc Γ (val g) (D g) (D f))) ⟩
      (val f ·ᴿ D f) ·ᴿ D g +ᴿ (val g ·ᴿ D g) ·ᴿ D f ≈⟨ +-cong′ (·-cong′ (val-spec f) refl) (·-cong′ (val-spec g) refl) ⟩
      (T ∘ num f) ·ᴿ D g +ᴿ (T ∘ num g) ·ᴿ D f       ≈⟨ +-cong′ (T-· _ _) (T-· _ _) ⟨
      T ∘ (num f ℤ.· den g) +ᴿ T ∘ (num g ℤ.· den f) ≈⟨ T-+ _ _ ⟨
      T ∘ (num f ℤ.· den g ℤ.+ num g ℤ.· den f)      ≈⟨ refl⟩∘⟨ num-⊞ f g ⟨
      T ∘ num (f ⊞ g)                                ∎))

    val-⊠ : ∀ {Γ} (f g : Γ ⇒ Frac) → val (f ⊠ g) ≈ val f ·ᴿ val g
    val-⊠ {Γ} f g = ⟺ (char (f ⊠ g) _ (begin
      (val f ·ᴿ val g) ·ᴿ D (f ⊠ g)                  ≈⟨ ·-cong′ refl (D-· {f = f} {g} (den-⊠ f g)) ⟩
      (val f ·ᴿ val g) ·ᴿ (D f ·ᴿ D g)               ≈⟨ RS.interchange Γ _ _ _ _ ⟩
      (val f ·ᴿ D f) ·ᴿ (val g ·ᴿ D g)               ≈⟨ ·-cong′ (val-spec f) (val-spec g) ⟩
      (T ∘ num f) ·ᴿ (T ∘ num g)                     ≈⟨ T-· _ _ ⟨
      T ∘ (num f ℤ.· num g)                          ≈⟨ refl⟩∘⟨ num-⊠ f g ⟨
      T ∘ num (f ⊠ g)                                ∎))

  toRing : Q ⇒ Cᴿ
  toRing = mulᴿ ∘ ⟨ T ∘ π₁ ∘ ι , r ∘ π₂ ∘ ι ⟩

  private
    at-ι : ∀ {Γ} (x : Γ ⇒ Q) → toRing ∘ x ≈ val (ι ∘ x)
    at-ι x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ (assoc ○ (refl⟩∘⟨ assoc)) (assoc ○ (refl⟩∘⟨ assoc)))

    toRing-+ : ∀ {Γ} (x y : Γ ⇒ Q) → toRing ∘ (x + y) ≈ toRing ∘ x +ᴿ toRing ∘ y
    toRing-+ x y = at-ι _ ○ val-~ (ι-+ x y) ○ val-⊞ _ _ ○ ⟺ (+-cong′ (at-ι x) (at-ι y))

    toRing-· : ∀ {Γ} (x y : Γ ⇒ Q) → toRing ∘ (x · y) ≈ toRing ∘ x ·ᴿ toRing ∘ y
    toRing-· x y = at-ι _ ○ val-~ (ι-· x y) ○ val-⊠ _ _ ○ ⟺ (·-cong′ (at-ι x) (at-ι y))

    val-0F : val (0F {⊤}) ≈ 0ᴿ
    val-0F = ⟺ (char 0F 0ᴿ (RA.zeroˡ ⊤ _ ○ ⟺ (arr-0# T⇒) ○ (refl⟩∘⟨ ⟺ num-0F)))

    val-1F : val (1F {⊤}) ≈ 1ᴿ
    val-1F = ⟺ (char 1F 1ᴿ (RA.*-identityˡ ⊤ _ ○ (refl⟩∘⟨ den-1F) ○ (refl⟩∘⟨ ⟺ num-1F)))

  toRing⇒ : CommutativeRing⇒ ℚ-ring R
  toRing⇒ = elementHom toRing toRing-+ toRing-·
    ((refl⟩∘⟨ ⟺ (elimʳ (!-unique id))) ○ at-ι _ ○ val-~ ι-0 ○ val-0F ○ elimʳ (!-unique id))
    ((refl⟩∘⟨ ⟺ (elimʳ (!-unique id))) ○ at-ι _ ○ val-~ ι-1 ○ val-1F ○ elimʳ (!-unique id))

  -- Any ring map h out of Q agrees with toRing: h ∘ fromℤ is the ring map
  -- out of Z, so h x · (q + 1) = h (x · (q + 1)) = h p = T p, and char.
  toRing-unique′ : ∀ (h : CommutativeRing⇒ ℚ-ring R) → CommutativeRing⇒.arr h ≈ toRing
  toRing-unique′ h = ⟺ identityʳ ○ elem id ○ identityʳ
    where
    open CommutativeRing⇒ h using (arr)

    hZ : arr ∘ fromℤ ≈ T
    hZ = ℤᵁ.toRing-unique R (h ∘⇒ fromℤ⇒)

    elem : ∀ {Γ} (x : Γ ⇒ Q) → arr ∘ x ≈ toRing ∘ x
    elem x = char (ι ∘ x) (arr ∘ x) (begin
      (arr ∘ x) ·ᴿ (T ∘ den (ι ∘ x))                     ≈⟨ ·-cong′ refl (pullˡ hZ) ⟨
      (arr ∘ x) ·ᴿ (arr ∘ fromℤ ∘ den (ι ∘ x))           ≈⟨ arr-· h _ _ ⟨
      arr ∘ (x · (fromℤ ∘ den (ι ∘ x)))                  ≈⟨ refl⟩∘⟨ x-den x ⟩
      arr ∘ fromℤ ∘ num (ι ∘ x)                          ≈⟨ pullˡ hZ ⟩
      T ∘ num (ι ∘ x)                                    ∎) ○ ⟺ (at-ι x)

-- Ring maps out of Q are unique: R has the positives invertible, as the
-- image of Q's.
toRing-unique : ∀ {R} (f g : CommutativeRing⇒ ℚ-ring R) → CommutativeRing⇒.arr f ≈ CommutativeRing⇒.arr g
toRing-unique {R} f g = toRing-unique′ R pi f ○ ⟺ (toRing-unique′ R pi g)
  where
  pi : PositivesInvertible R
  pi = PositivesInvertible-⇒ f positivesInvertible

isRationals : IsRationals ℚ-ring
isRationals = record
  { invertible = positivesInvertible
  ; hom        = toRing⇒
  ; unique     = toRing-unique
  }
