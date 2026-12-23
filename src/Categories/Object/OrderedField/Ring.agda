{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Ring equations for the proof language with named binders
-- (Categories.Internal.Proof.Named), by the solver of
-- Data.Real.Abstract.Solver.Ring:
--
--   telescope : Lemma
--   telescope = ring 3 (λ r a s → (r :- a) :+ (s :- r) := s :- a) solved
--
-- states ⊤ⱽ ⟹ ((r ‵- a) ‵+ (s ‵- r)) ≐ⱽ (s ‵- a), once. Used as
-- eq telescope. A false equation is rejected at solved.
--
-- The solver is used at one stage only, ⟦ Vars n ⟧ᶜ, for the variables
-- as projections. The equation at every stage follows by substitution,
-- so one refl settles the normal forms.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module Categories.Object.OrderedField.Ring
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (R : OF.CommutativeRing regular extensive) where

open import Level using (_⊔_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; lookup; allFin; map)
open import Data.Vec.Properties using (lookup-map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂)

open import Categories.Internal.Formula regular extensive
  using (Ctx; ∙; _▹_; Tmᶠ; wkᵗ; v₀; ⟦_⟧ᵗ; ⟦⟧ᵗ-env; ⟦_⟧ᶜ; _≐_; ⊤ᶠ)
open import Categories.Internal.Theory.Semantics.Core regular extensive using (⊨⇒entails)
import Categories.Internal.Proof.Syntax regular extensive as S
import Categories.Internal.Proof.Rules regular extensive as Rules
import Data.Real.Abstract.Solver.Ring as Solver
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Categories.Internal.Proof.Named regular extensive
  using (Lemma; restate; Tmⱽ; Statement; Named; Sequentⱽ; _⟹_; ⊤ⱽ; _≐ⱽ_; TypedS; readS)

open Category 𝒞
open HomReasoning
open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open BinaryProducts (Cartesian.products (OF.cartesian regular extensive)) using (⟨_,_⟩; ⟨⟩-cong₂)
open OF regular extensive using (module CommutativeRing)

private module R = CommutativeRing R

-- Ring expressions in n variables, of no particular stage
infixl 6 _:+_ _:-_
infixl 7 _:*_
infix  8 :-_
data Poly (n : ℕ) : Set where
  var            : Fin n → Poly n
  con            : ℕ → Poly n
  _:+_ _:*_ _:-_ : Poly n → Poly n → Poly n
  :-_            : Poly n → Poly n

infix 4 _:=_
_:=_ : ∀ {n} → Poly n → Poly n → Poly n × Poly n
_:=_ = _,_

-- A → … → A → B, with n arguments
Curried : ℕ → Set → Set → Set
Curried zero    A B = B
Curried (suc n) A B = A → Curried n A B

apply : ∀ {n A B} → Curried n A B → Vec A n → B
apply b []       = b
apply f (x ∷ xs) = apply (f x) xs

Eqn : ℕ → Set
Eqn n = Curried n (Poly n) (Poly n × Poly n)

sides : ∀ n → Eqn n → Poly n × Poly n
sides n f = apply f (map var (allFin n))

-- 0, 1, 1 + 1, …, as the solver reads con (+ n)
numeral : ℕ → Tmⱽ R.Carrier
numeral zero          = R.‵0
numeral (suc zero)    = R.‵1
numeral (suc (suc n)) = numeral (suc n) R.‵+ R.‵1

term : ∀ {n} → Poly n → Vec (Tmⱽ R.Carrier) n → Tmⱽ R.Carrier
term (var i)  ts = lookup ts i
term (con k)  ts = numeral k
term (p :+ q) ts = term p ts R.‵+ term q ts
term (p :* q) ts = term p ts R.‵· term q ts
term (p :- q) ts = term p ts R.‵- term q ts
term (:- p)   ts = R.‵- term p ts

-- R.Carrier, n times
Vars : ℕ → Ctx
Vars zero    = ∙
Vars (suc n) = Vars n ▹ R.Carrier

-- a statement, from a function of all its terms, the first bound first
bind : ∀ n → (Vec (Tmⱽ R.Carrier) n → Sequentⱽ) → Statement (Vars n)
bind n f = go n f
  where
  go : ∀ n {A : Set (o ⊔ ℓ ⊔ e)} → (Vec (Tmⱽ R.Carrier) n → A) → Named (Vars n) A
  go zero    f = f []
  go (suc n) f = go n (λ ts t → f (ts ∷ʳ t))

equationⱽ : ∀ n → Eqn n → Statement (Vars n)
equationⱽ n f = let (l , r) = sides n f in bind n (λ ts → ⊤ⱽ ⟹ term l ts ≐ⱽ term r ts)

------------------------------------------------------------------------
-- The same expressions as core terms

private
  -- the variables of Vars n, the first bound first
  varsᶠ : ∀ n → Vec (Tmᶠ (Vars n) R.Carrier) n
  varsᶠ zero    = []
  varsᶠ (suc n) = map wkᵗ (varsᶠ n) ∷ʳ v₀

  numeralᶠ : ∀ {Γ} → ℕ → Tmᶠ Γ R.Carrier
  numeralᶠ zero          = R.‵0
  numeralᶠ (suc zero)    = R.‵1
  numeralᶠ (suc (suc n)) = numeralᶠ (suc n) R.‵+ R.‵1

  termᶠ : ∀ {n} → Poly n → Tmᶠ (Vars n) R.Carrier
  termᶠ     (var i)  = lookup (varsᶠ _) i
  termᶠ     (con k)  = numeralᶠ k
  termᶠ     (p :+ q) = termᶠ p R.‵+ termᶠ q
  termᶠ     (p :* q) = termᶠ p R.‵· termᶠ q
  termᶠ     (p :- q) = termᶠ p R.‵- termᶠ q
  termᶠ     (:- p)   = R.‵- termᶠ p

  eqᶠ : ∀ {n} → Poly n × Poly n → Rules.Sequent (Vars n)
  eqᶠ s = ⊤ᶠ Rules.⟹ (termᶠ (proj₁ s) ≐ termᶠ (proj₂ s))

------------------------------------------------------------------------
-- The solver, in any commutative ring. Proved for an abstract ring, so
-- that checking does not unfold a ring of generalised elements.

private
  module Sem {c ℓ′} (CR : CommutativeRingᴬ c ℓ′) where
    private module A = CommutativeRingᴬ CR
    open Solver CR
      using (Polynomial; var; con; normalise; Normal; prove; ⟦_⟧; ⟦_⟧N; _≟N_; _≈N_; ⟦_⟧N-cong)
      renaming (_:+_ to _+ᵖ_; _:*_ to _*ᵖ_; _:-_ to _-ᵖ_; :-_ to -ᵖ_)

    num : ℕ → A.Carrier
    num zero          = A.0#
    num (suc zero)    = A.1#
    num (suc (suc n)) = num (suc n) A.+ A.1#

    value : ∀ {n} → Poly n → Vec A.Carrier n → A.Carrier
    value (var i)  vs = lookup vs i
    value (con k)  vs = num k
    value (p :+ q) vs = value p vs A.+ value q vs
    value (p :* q) vs = value p vs A.* value q vs
    value (p :- q) vs = value p vs A.+ A.- value q vs
    value (:- p)   vs = A.- value p vs

    private
      poly : ∀ {n} → Poly n → Polynomial n
      poly (var i)  = var i
      poly (con k)  = con (+ k)
      poly (p :+ q) = poly p +ᵖ poly q
      poly (p :* q) = poly p *ᵖ poly q
      poly (p :- q) = poly p -ᵖ poly q
      poly (:- p)   = -ᵖ poly p

      num-poly : ∀ {n} k (vs : Vec A.Carrier n) → ⟦ con (+ k) ⟧ vs ≡ num k
      num-poly zero          vs = refl
      num-poly (suc zero)    vs = refl
      num-poly (suc (suc k)) vs = cong (A._+ A.1#) (num-poly (suc k) vs)

      value-poly : ∀ {n} (p : Poly n) vs → ⟦ poly p ⟧ vs ≡ value p vs
      value-poly (var i)  vs = refl
      value-poly (con k)  vs = num-poly k vs
      value-poly (p :+ q) vs = cong₂ A._+_ (value-poly p vs) (value-poly q vs)
      value-poly (p :* q) vs = cong₂ A._*_ (value-poly p vs) (value-poly q vs)
      value-poly (p :- q) vs = cong₂ (λ x y → x A.+ A.- y) (value-poly p vs) (value-poly q vs)
      value-poly (:- p)   vs = cong A.-_ (value-poly p vs)

    private
      found : ∀ {n} {a b : Normal n} → Maybe (a ≈N b) → Bool
      found (just _) = true
      found nothing  = false

      equivalent : ∀ {n} {a b : Normal n} (m : Maybe (a ≈N b)) → found m ≡ true → a ≈N b
      equivalent (just p) _ = p

      -- on any normal forms, so that using it unfolds nothing
      test : ∀ {n} → Normal n → Normal n → Bool
      test a b = found (a ≟N b)

      test-sound : ∀ {n} (a b : Normal n) → test a b ≡ true → a ≈N b
      test-sound a b = equivalent (a ≟N b)

    -- The two sides have the same normal form, by the solver's test: a
    -- Bool, so that a false equation is reported in a few lines. A data
    -- type, so that comparing two of these types unfolds nothing.
    data Same {n} (s : Poly n × Poly n) : Set where
      same : test (normalise (poly (proj₁ s))) (normalise (poly (proj₂ s))) ≡ true → Same s

    equal : ∀ {n} (s : Poly n × Poly n) → Same s →
            ∀ vs → value (proj₁ s) vs A.≈ value (proj₂ s) vs
    equal (l , r) (same eq) vs =
      A.trans (A.reflexive (sym (value-poly l vs)))
        (A.trans (prove vs (poly l) (poly r)
                   (⟦ test-sound (normalise (poly l)) (normalise (poly r)) eq ⟧N-cong vs))
          (A.reflexive (value-poly r vs)))

------------------------------------------------------------------------
-- At the generic stage

private
  module At (n : ℕ) where
    open Sem (R.homRing ⟦ Vars n ⟧ᶜ) public

    -- the values of the variables
    gens : Vec (⟦ Vars n ⟧ᶜ ⇒ R.Carrier) n
    gens = map ⟦_⟧ᵗ (varsᶠ n)

    numeral-sem : ∀ k → num k ≈ ⟦ numeralᶠ {Vars n} k ⟧ᵗ
    numeral-sem zero          = Equiv.refl
    numeral-sem (suc zero)    = Equiv.refl
    numeral-sem (suc (suc k)) = refl⟩∘⟨ ⟨⟩-cong₂ (numeral-sem (suc k)) Equiv.refl

    sem : ∀ p → value p gens ≈ ⟦ termᶠ p ⟧ᵗ
    sem (var i)  = Equiv.reflexive (lookup-map i ⟦_⟧ᵗ (varsᶠ n))
    sem (con k)  = numeral-sem k
    sem (p :+ q) = refl⟩∘⟨ ⟨⟩-cong₂ (sem p) (sem q)
    sem (p :* q) = refl⟩∘⟨ ⟨⟩-cong₂ (sem p) (sem q)
    sem (p :- q) = refl⟩∘⟨ ⟨⟩-cong₂ (sem p) (refl⟩∘⟨ sem q)
    sem (:- p)   = refl⟩∘⟨ sem p

  valid : ∀ {n} (s : Poly n × Poly n) → At.Same n s →
          S.Valid {Θ = Vars n} (Rules.ante (eqᶠ s)) (Rules.succ (eqᶠ s))
  valid {n} s nf = ⊨⇒entails (Rules.ante (eqᶠ s)) (Rules.succ (eqᶠ s)) λ ρ _ →
    ⟺ (⟦⟧ᵗ-env (termᶠ (proj₁ s)) ρ)
      ○ ((⟺ (At.sem n (proj₁ s)) ○ At.equal n s nf (At.gens n) ○ At.sem n (proj₂ s)) ⟩∘⟨refl)
      ○ ⟦⟧ᵗ-env (termᶠ (proj₂ s)) ρ

------------------------------------------------------------------------
-- The lemma

-- What has to compute: the statement is well typed, it reads as the
-- equation of the core terms, and the two sides have the same normal
-- form.
record Solved n (f : Eqn n) : Set (o ⊔ ℓ ⊔ e) where
  constructor checked
  field
    typed  : TypedS (Vars n) (equationⱽ n f)
    reads  : readS (Vars n) (equationⱽ n f) typed ≡ eqᶠ (sides n f)
    normal : At.Same n (sides n f)

pattern solved = checked refl refl (Sem.same refl)

private
  -- By matching: with the projection Solved.normal here, checking takes
  -- minutes.
  validity : ∀ n (f : Eqn n) → Solved n f →
             S.Valid {Θ = Vars n} (Rules.ante (eqᶠ (sides n f))) (Rules.succ (eqᶠ (sides n f)))
  validity n f (checked _ _ nf) = valid (sides n f) nf

ring : ∀ n (f : Eqn n) → Solved n f → Lemma
ring n f c = restate
  (S.lemma (Vars n) (Rules.ante (eqᶠ (sides n f))) (Rules.succ (eqᶠ (sides n f))) (validity n f c))
  (equationⱽ n f) (Solved.typed c) (Solved.reads c)
