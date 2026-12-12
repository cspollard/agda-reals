{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8, part 5: the order on the Cauchy reals.
--
-- x < y on ℝ is the image of Ltₛ along q ⁂ q: locally, x and y are
-- classes of regular sequences s and t with t − s eventually bounded
-- below by a positive ε (Pos). Through lifts (Rep), each axiom of an
-- ordered field is the corresponding fact about Pos (Positive): pos-asym,
-- pos-split (cotransitivity), notpos-null (antisymmetry of ≤), pos-· and
-- the inverse of an eventually positive sequence (inv-seq). The base
-- field F is Archimedean throughout.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Internal.Sequence as Seq
import Categories.Object.OrderedField as OF
import Categories.Object.Reals.Specification as Spec

module Categories.Object.Reals.Construction.Cauchy.Order
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  (F : OF.OrderedField regular extensive)
  (seqs : Seq.SequenceObject regular extensive pnno (OF.OrderedField.Carrier F))
  (quotients : Seq.EffectiveQuotients regular extensive pnno)
  (arch : Spec.IsArchimedean regular extensive pnno F)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open Cover using (cover)
open BinaryCover using (e₁; e₂)
open OF regular extensive
  using (cartesian; CommutativeRing; OrderedField; IsOrderedField; module Relations; module ElementLaws)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈; +-mono-<-≤; sub-add)
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F using (Converges; limit-resp; limit-+; limit-const)
open import Categories.Object.Reals.Construction.Cauchy.Sequences regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Positive regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Formulas regular extensive pnno heyting F seqs
open import Categories.Object.Reals.Construction.Cauchy.Quotient regular extensive pnno heyting F seqs quotients
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; π₂∘⁂; π₁∘⁂; g-η; η; swap; swap∘⟨⟩)
  renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open OF.OrderedField F
open Rep

private
  variable
    Γ Δ E : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

------------------------------------------------------------------------
-- Ring identities used below

private
  sub-0 : ∀ (a : Γ ⇒ Carrier) → a - 0# ≈ a
  sub-0 {Γ} a = H.+-congˡ Γ neg-0 ○ H.+-identityʳ Γ a

  0-sub : ∀ (a : Γ ⇒ Carrier) → 0# - a ≈ - a
  0-sub {Γ} a = H.+-identityˡ Γ (- a)

  neg-diff : ∀ (a b : Γ ⇒ Carrier) → b - a ≈ - (a - b)
  neg-diff {Γ} = solve 2 (λ a b → b :- a := :- (a :- b)) refl
    where open RS Γ

  split-diff : ∀ (s t u : Γ ⇒ Carrier) → t - s ≈ (u - s) + (t - u)
  split-diff {Γ} = solve 3 (λ s t u → t :- s := (u :- s) :+ (t :- u)) refl
    where open RS Γ

  shift-diff : ∀ (s t u : Γ ⇒ Carrier) → t - s ≈ (t + u) - (s + u)
  shift-diff {Γ} = solve 3 (λ s t u → t :- s := (t :+ u) :- (s :+ u)) refl
    where open RS Γ

  0<+ : ∀ {a b : Γ ⇒ Carrier} → 0# < a → 0# < b → 0# < a + b
  0<+ {Γ} p p′ = <-resp-≈ (H.+-identityʳ Γ 0#) refl (+-mono-<-≤ F p (<⇒≤ p′))

  idid : id ⁂ id ≈ id {Γ ×ᶜ N}
  idid = ⟨⟩-cong₂ identityˡ identityˡ ○ η

------------------------------------------------------------------------
-- Moving positivity between stages

posAt-unreindex : ∀ {z : Γ ×ᶜ N ⇒ Carrier} (h : Δ ⇒ Γ) {g : E ⇒ Δ} {ε M} →
                  PosAt (z ∘ (h ⁂ id)) g ε M → PosAt z (h ∘ g) ε M
posAt-unreindex {z = z} h p = mkPosAt (pos-ε p) λ k j →
  ≤-resp-≈ F refl (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ sym-assoc identityˡ)) (above p k j)

-- positivity is local
pos-join : ∀ {z : Γ ×ᶜ N ⇒ Carrier} → Locally (λ k → Pos (z ∘ (k ⁂ id))) → Pos z
pos-join l = joinᴸ (mapᴸ (λ k pz → mapᴸ (λ j (ε , M , p) → ε , M , posAt-unreindex k p) pz) l)

posOn⇒pos : ∀ {z : Γ ×ᶜ N ⇒ Carrier} {g : Δ ⇒ Γ} → PosOn z g → Pos (z ∘ (g ⁂ id))
posOn⇒pos {g = g} (ε , M , p) = pureᴸ (ε , M , posAt-reindex g (posAt-resp refl (⟺ identityʳ) refl refl p))

------------------------------------------------------------------------
-- Regular lifts

Reg⁺ : Γ ×ᶜ N ⇒ Carrier → Set (o ⊔ ℓ ⊔ e)
Reg⁺ s = Σ[ K ∈ _ ⇒ Carrier ] (0# < K × LinReg K s)

reg⁺-stable : ∀ {s : Γ ×ᶜ N ⇒ Carrier} → Reg⁺ s → (j : Δ ⇒ Γ) → Reg⁺ (s ∘ (j ⁂ id))
reg⁺-stable (K , p , r) j = K ∘ j , pos∘ j p , linreg-stable j r

Lift : (x : Γ ⇒ ℝ) (k : Δ ⇒ Γ) → Set (o ⊔ ℓ ⊔ e)
Lift x k = Σ[ s ∈ _ ] (Rep k x s × Reg⁺ s)

lift-stable : ∀ {x : Γ ⇒ ℝ} {k : Δ ⇒ Γ} → Lift x k → (j : E ⇒ Δ) → Lift x (k ∘ j)
lift-stable (s , rx , g) j = _ , Rep-stable rx j , reg⁺-stable g j

private
  lift-shift : ∀ {x : Γ ⇒ ℝ} {k : Δ ⇒ Γ} {j : E ⇒ Δ} → Lift (x ∘ k) j → Lift x (k ∘ j)
  lift-shift (s , mkRep a ea ra , g) = s , mkRep a (ea ○ assoc) ra , g

lift⁺ : (x : Γ ⇒ ℝ) → Locally (Lift x)
lift⁺ x = Rep-lift x >>=ᴸ λ k (s , rx) →
  mapᴸ (λ j (K , p , r) → rep (pt rx ∘ j) ,
          mkRep (pt rx ∘ j) (sym-assoc ○ (q-pt rx ⟩∘⟨refl) ○ assoc) refl ,
          1# + K · K , 0<1+sq K , linreg-pos r)
       (reg (pt rx))

lift⁺₂ : (x y : Γ ⇒ ℝ) → Locally (λ k → Lift x k × Lift y k)
lift⁺₂ x y = lift⁺ x >>=ᴸ λ k lx → mapᴸ (λ j ly → lift-stable lx j , lift-shift ly) (lift⁺ (y ∘ k))

lift⁺₃ : (x y z : Γ ⇒ ℝ) → Locally (λ k → Lift x k × Lift y k × Lift z k)
lift⁺₃ x y z = lift⁺₂ x y >>=ᴸ λ k (lx , ly) →
  mapᴸ (λ j lz → lift-stable lx j , lift-stable ly j , lift-shift lz) (lift⁺ (z ∘ k))

------------------------------------------------------------------------
-- The order

<ℝₛ : Sub (ℝ ×ᶜ ℝ)
<ℝₛ = ∃ₛ (q ⁂ q) Ltₛ

infix 4 _<ℝ_
_<ℝ_ : (x y : Γ ⇒ ℝ) → Set (ℓ ⊔ e)
x <ℝ y = ⟨ x , y ⟩ ⊩ <ℝₛ

<ℝ-stable : ∀ {x y : Γ ⇒ ℝ} → x <ℝ y → (g : Δ ⇒ Γ) → x ∘ g <ℝ y ∘ g
<ℝ-stable p g = ⊩-resp-≈ ⟨⟩∘ (⊩-stable {φ = <ℝₛ} g p)

<ℝ-local : ∀ {x y : Γ ⇒ ℝ} → Locally (λ k → x ∘ k <ℝ y ∘ k) → x <ℝ y
<ℝ-local (c ▸ p) = ⊩-local {φ = <ℝₛ} c (⊩-resp-≈ (⟺ ⟨⟩∘) p)

<ℝ-resp : ∀ {x x′ y y′ : Γ ⇒ ℝ} → x ≈ x′ → y ≈ y′ → x <ℝ y → x′ <ℝ y′
<ℝ-resp p p′ = ⊩-resp-≈ (⟨⟩-cong₂ p p′)

-- the sequence of a lift is determined up to Null
null-of : ∀ {k : Δ ⇒ Γ} {x : Γ ⇒ ℝ} {s} {w : Δ ⇒ R} → Rep k x s → q ∘ w ≈ x ∘ k → Null (rep w) s
null-of r e = null-resp refl (rep-pt r) (to q-≈ (e ○ ⟺ (q-pt r)))

Rep-null : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t → Null s t → x ∘ k ≈ y ∘ k
Rep-null rx ry n = ⟺ (q-pt rx) ○ from q-≈ (null-resp (⟺ (rep-pt rx)) (⟺ (rep-pt ry)) n) ○ q-pt ry

lt-intro : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t → Pos (t - s) → x ∘ k <ℝ y ∘ k
lt-intro rx ry p = ⊩-∃-introᴸ (q ⁂ q) {Ltₛ} (pureᴸ
  ( ⟨ pt rx , pt ry ⟩
  , (⁂∘⟨⟩ ○ ⟨⟩-cong₂ (q-pt rx) (q-pt ry) ○ ⟺ identityʳ)
  , from (lt-⇔ (pt rx) (pt ry))
      (pos-resp (⟺ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-pt ry) (refl⟩∘⟨ rep-pt rx))) p) ))

lt-elim : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t → x ∘ k <ℝ y ∘ k → Pos (t - s)
lt-elim {k = k} {x} {y} {s} {t} rx ry p = pos-join (mapᴸ step (⊩-∃-elim (q ⁂ q) {Ltₛ} p))
  where
  step : ∀ {E} (j : E ⇒ _) →
         Σ[ b ∈ E ⇒ R ×ᶜ R ] ((q ⁂ q) ∘ b ≈ ⟨ x ∘ k , y ∘ k ⟩ ∘ j × b ⊩ Ltₛ) →
         Pos ((t - s) ∘ (j ⁂ id))
  step j (b , eq , lt) =
    pos-resp (⟺ (∘-− t s _))
      (pos-resp-null (null-+ (null-of (Rep-stable ry j) qv) (null-neg (null-of (Rep-stable rx j) qu)))
        (to (lt-⇔ (π₁ ∘ b) (π₂ ∘ b)) (⊩-resp-≈ (⟺ g-η) lt)))
    where
    qu : q ∘ (π₁ ∘ b) ≈ x ∘ (k ∘ j)
    qu = sym-assoc ○ (⟺ π₁∘⁂ ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ eq) ○ sym-assoc ○ (project₁ ⟩∘⟨refl) ○ assoc
    qv : q ∘ (π₂ ∘ b) ≈ y ∘ (k ∘ j)
    qv = sym-assoc ○ (⟺ π₂∘⁂ ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ eq) ○ sym-assoc ○ (project₂ ⟩∘⟨refl) ○ assoc

------------------------------------------------------------------------
-- The axioms

ℝring : CommutativeRing
ℝring = record { Carrier = ℝ ; isCommutativeRing = ℝ-isCommutativeRing }

private
  module ℝR = Relations ℝring <ℝₛ

  0ℝ : Γ ⇒ ℝ
  0ℝ = zeroℝ ∘ !

  1ℝ : Γ ⇒ ℝ
  1ℝ = oneℝ ∘ !

<ℝ-asym : ∀ {x y : Γ ⇒ ℝ} → x <ℝ y → y <ℝ x → IsInitial Γ
<ℝ-asym {x = x} {y} p p′ = runᴸ initial-descends (mapᴸ (λ k (s , rx , t , ry) →
    pos-asym (lt-elim rx ry (<ℝ-stable p k)) (pos-resp (neg-diff t s) (lt-elim ry rx (<ℝ-stable p′ k))))
  (Rep-lift₂ x y))

<ℝ-cotrans : ∀ {x y : Γ ⇒ ℝ} → x <ℝ y → ∀ z →
             Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c <ℝ z ∘ e₁ c × z ∘ e₂ c <ℝ y ∘ e₂ c)
<ℝ-cotrans {Γ} {x} {y} p z =
  let (c , l , r) = to (⊩-∨ {a = a} {φ} {ψ}) (runᴸ (⊩-descends {a = a} {φ = φ ∨ₛ ψ}) local)
  in c , ⊩-resp-≈ (eqφ (e₁ c)) (to (⊩-^* {a = a ∘ e₁ c} _ {<ℝₛ}) l)
       , ⊩-resp-≈ (eqψ (e₂ c)) (to (⊩-^* {a = a ∘ e₂ c} _ {<ℝₛ}) r)
  where
  a : Γ ⇒ (ℝ ×ᶜ ℝ) ×ᶜ ℝ
  a = ⟨ ⟨ x , y ⟩ , z ⟩
  φ ψ : Sub ((ℝ ×ᶜ ℝ) ×ᶜ ℝ)
  φ = ⟨ π₁ ∘ π₁ , π₂ ⟩ ^* <ℝₛ
  ψ = ⟨ π₂ , π₂ ∘ π₁ ⟩ ^* <ℝₛ

  eqφ : ∀ {D} (h : D ⇒ Γ) → ⟨ π₁ ∘ π₁ , π₂ ⟩ ∘ (a ∘ h) ≈ ⟨ x ∘ h , z ∘ h ⟩
  eqφ h = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullʳ (pullˡ project₁) ○ pullˡ project₁) (pullˡ project₂)
  eqψ : ∀ {D} (h : D ⇒ Γ) → ⟨ π₂ , π₂ ∘ π₁ ⟩ ∘ (a ∘ h) ≈ ⟨ z ∘ h , y ∘ h ⟩
  eqψ h = ⟨⟩∘ ○ ⟨⟩-cong₂ (pullˡ project₂) (pullʳ (pullˡ project₁) ○ pullˡ project₂)

  re : ∀ {D D′ D″} (k : D ⇒ Γ) (j : D′ ⇒ D) (m : D″ ⇒ D′) → a ∘ (k ∘ (j ∘ m)) ≈ (a ∘ (k ∘ j)) ∘ m
  re k j m = (refl⟩∘⟨ sym-assoc) ○ sym-assoc

  local : Locally (λ k → a ∘ k ⊩ φ ∨ₛ ψ)
  local = lift⁺₃ x y z >>=ᴸ λ k ((s , rx , (Ks , 0<Ks , rs)) , (t , ry , (Kt , 0<Kt , rt)) ,
                                 (u , rz , (Ku , 0<Ku , ru))) →
    mapᴸ (λ j (b , pu , pv) →
      ⊩-glue {φ = φ ∨ₛ ψ} b
        (⊩-resp-≈ (re k j (e₁ b)) (⊩-∨₁ {φ = φ} {ψ} (from (⊩-^* _ {<ℝₛ}) (⊩-resp-≈ (⟺ (eqφ _))
           (lt-intro (Rep-stable rx (j ∘ e₁ b)) (Rep-stable rz (j ∘ e₁ b))
                     (pos-resp (∘-− u s _) (posOn⇒pos pu)))))))
        (⊩-resp-≈ (re k j (e₂ b)) (⊩-∨₂ {φ = φ} {ψ} (from (⊩-^* _ {<ℝₛ}) (⊩-resp-≈ (⟺ (eqψ _))
           (lt-intro (Rep-stable rz (j ∘ e₂ b)) (Rep-stable ry (j ∘ e₂ b))
                     (pos-resp (∘-− t u _) (posOn⇒pos pv))))))))
      (pos-split arch (0<+ 0<Ku 0<Ks) (0<+ 0<Kt 0<Ku)
         (linreg-+ ru (linreg-neg rs)) (linreg-+ rt (linreg-neg ru))
         (pos-resp (split-diff s t u) (lt-elim rx ry (<ℝ-stable p k))))

≤ℝ-antisym : ∀ {x y : Γ ⇒ ℝ} → x ℝR.≤ y → y ℝR.≤ x → x ≈ y
≤ℝ-antisym {x = x} {y} (ℝR.mk≤ r) (ℝR.mk≤ r′) = ≈-local (mapᴸ (λ k ((s , rx , (K , 0<K , rs)) , (t , ry , (L , 0<L , rt))) →
    Rep-null rx ry (notpos-null arch (0<+ 0<K 0<L) (linreg-+ rs (linreg-neg rt))
      (λ g po → r (k ∘ g) (lt-intro (Rep-stable ry g) (Rep-stable rx g) (pos-resp (∘-− s t _) (posOn⇒pos po))))
      (λ g po → r′ (k ∘ g) (lt-intro (Rep-stable rx g) (Rep-stable ry g)
                  (pos-resp (∘-- (s - t) _ ○ (refl⟩∘⟨ ∘-− s t _) ○ ⟺ (neg-diff _ _)) (posOn⇒pos po))))))
  (lift⁺₂ x y))

0<ℝ1 : 0ℝ {⊤} <ℝ 1ℝ
0<ℝ1 = <ℝ-resp identityʳ identityʳ (lt-intro (Rep-0 {k = id}) (Rep-1 {k = id})
  (pos-resp (∘-1 π₁ ○ ⟺ (sub-0 1#)) (pos-const (0<1′ F))))
  where open import Categories.Object.OrderedField.Properties regular extensive using (0<1′)

+-mono-<ℝ : ∀ {x y : Γ ⇒ ℝ} (z : Γ ⇒ ℝ) → x <ℝ y → addℝ ∘ ⟨ x , z ⟩ <ℝ addℝ ∘ ⟨ y , z ⟩
+-mono-<ℝ {x = x} {y} z p = <ℝ-local (mapᴸ (λ k (s , rx , t , ry , u , rz) →
    lt-intro (Rep-+ rx rz) (Rep-+ ry rz) (pos-resp (shift-diff s t u) (lt-elim rx ry (<ℝ-stable p k))))
  (Rep-lift₃ x y z))

·-posℝ : ∀ {x y : Γ ⇒ ℝ} → 0ℝ <ℝ x → 0ℝ <ℝ y → 0ℝ <ℝ mulℝ ∘ ⟨ x , y ⟩
·-posℝ {x = x} {y} p p′ = <ℝ-local (mapᴸ (λ k (s , rx , t , ry) →
    lt-intro Rep-0 (Rep-· rx ry) (pos-resp (⟺ (sub-0 _))
      (pos-· (pos-resp (sub-0 s) (lt-elim Rep-0 rx (<ℝ-resp (0-stable k) refl (<ℝ-stable p k))))
             (pos-resp (sub-0 t) (lt-elim Rep-0 ry (<ℝ-resp (0-stable k) refl (<ℝ-stable p′ k)))))))
  (Rep-lift₂ x y))
  where
  0-stable : ∀ {D} (k : D ⇒ _) → 0ℝ ∘ k ≈ 0ℝ ∘ k
  0-stable k = refl

------------------------------------------------------------------------
-- Inverses

-- a positive element is locally invertible
pos-inv : ∀ {w : Γ ⇒ ℝ} → 0ℝ <ℝ w → Locally (λ k → Σ[ y ∈ _ ⇒ ℝ ] mulℝ ∘ ⟨ w ∘ k , y ⟩ ≈ 1ℝ)
pos-inv {w = w} p = lift⁺ w >>=ᴸ λ k (s , rw , (K , 0<K , rs)) →
  mapᴸ (λ j (ε , M , pa) → inv k j rw 0<K rs pa)
       (pos-resp (sub-0 s) (lt-elim Rep-0 rw (<ℝ-stable p k)))
  where
  inv : ∀ {D E} (k : D ⇒ _) (j : E ⇒ D) {s K ε M} → Rep k w s → 0# < K → LinReg K s → PosAt s j ε M →
        Σ[ y ∈ E ⇒ ℝ ] mulℝ ∘ ⟨ w ∘ (k ∘ j) , y ⟩ ≈ 1ℝ
  inv k j {s} {K} rw 0<K rs pa = q ∘ b₀ , (begin
      mulℝ ∘ ⟨ w ∘ (k ∘ j) , q ∘ b₀ ⟩      ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (q-pt rw′)) refl ⟩
      mulℝ ∘ ⟨ q ∘ pt rw′ , q ∘ b₀ ⟩       ≈⟨ mulℝ-β (pt rw′) b₀ ⟩
      q ∘ mulR ∘ ⟨ pt rw′ , b₀ ⟩           ≈⟨ from q-≈ nl ⟩
      q ∘ (constR one ∘ !)                 ≈⟨ sym-assoc ⟩
      1ℝ                                   ∎)
    where
    0≤K = <⇒≤ 0<K
    rw′ = Rep-stable rw j
    s′ = s ∘ (j ⁂ id)
    0<K′ : 0# < K ∘ j
    0<K′ = pos∘ j 0<K
    rs′ : LinReg (K ∘ j) s′
    rs′ = linreg-stable j rs
    b₀ : _ ⇒ R
    b₀ = mkR (inv-seq 0≤K rs pa) (pureᴸ ((inv-K 0≤K rs pa) , (inv-K-nonneg 0≤K rs pa) , linreg-resp refl (⟺ (refl⟩∘⟨ idid ○ identityʳ)) (inv-linreg 0≤K rs pa)))
    rep-b₀ : rep b₀ ≈ (inv-seq 0≤K rs pa)
    rep-b₀ = rep-cong (⟺ identityʳ) ○ rep-mkR _ _ id ○ (refl⟩∘⟨ idid) ○ identityʳ
    nl : Null (rep (mulR ∘ ⟨ pt rw′ , b₀ ⟩)) (rep (constR one ∘ !))
    nl = null-resp (⟺ (rep-mul _ _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-pt rw′) rep-b₀)))
                   (inv-eq 0≤K rs pa ○ ⟺ (rep-const one ! ○ ∘-1 π₁))
           (null-· (<⇒≤ 0<K′) (inv-K-nonneg 0≤K rs pa) rs′ (inv-linreg 0≤K rs pa)
                   (null-reindex arch (_ ∘ π₁) 0<K′ rs′) (null-refl (inv-seq 0≤K rs pa)))

-- x # 0 gives 0 < x · x
private
  sq-neg : ∀ {x : Γ ⇒ ℝ} → x <ℝ 0ℝ → 0ℝ <ℝ mulℝ ∘ ⟨ x , x ⟩
  sq-neg {x = x} p = <ℝ-local (mapᴸ (λ k (s , rx) →
      lt-intro Rep-0 (Rep-· rx rx) (pos-resp (neg-neg s s ○ ⟺ (sub-0 _))
        (let pn = pos-resp (0-sub s) (lt-elim rx Rep-0 (<ℝ-stable p k)) in pos-· pn pn)))
    (Rep-lift x))

  sq-pos : ∀ {x : Γ ⇒ ℝ} → 0ℝ <ℝ x → 0ℝ <ℝ mulℝ ∘ ⟨ x , x ⟩
  sq-pos = λ p → ·-posℝ p p

  sq-∘ : ∀ (x : Γ ⇒ ℝ) (h : Δ ⇒ Γ) → (mulℝ ∘ ⟨ x , x ⟩) ∘ h ≈ mulℝ ∘ ⟨ x ∘ h , x ∘ h ⟩
  sq-∘ x h = pullʳ ⟨⟩∘

  0-∘ : ∀ (h : Δ ⇒ Γ) → 0ℝ ∘ h ≈ 0ℝ
  0-∘ h = pullʳ (⟺ (!-unique (! ∘ h)))

  #⇒sq : ∀ {x : Γ ⇒ ℝ} → x ℝR.# 0ℝ → 0ℝ <ℝ mulℝ ∘ ⟨ x , x ⟩
  #⇒sq {x = x} p =
    let (c , l , r) = to (⊩-∨ {a = ⟨ x , 0ℝ ⟩} {<ℝₛ} {swap ^* <ℝₛ}) p
        l′ : x ∘ e₁ c <ℝ 0ℝ
        l′ = <ℝ-resp refl (0-∘ (e₁ c)) (⊩-resp-≈ ⟨⟩∘ l)
        r′ : 0ℝ <ℝ x ∘ e₂ c
        r′ = <ℝ-resp (0-∘ (e₂ c)) refl (⊩-resp-≈ (sym-assoc ○ (swap∘⟨⟩ ⟩∘⟨refl) ○ ⟨⟩∘) (to (⊩-^* swap {<ℝₛ}) r))
    in glue⟨⟩ {φ = <ℝₛ} c (<ℝ-resp (⟺ (0-∘ _)) (⟺ (sq-∘ x _)) (sq-neg l′))
                         (<ℝ-resp (⟺ (0-∘ _)) (⟺ (sq-∘ x _)) (sq-pos r′))

  re₃ : ∀ {A B D D′ D″} (f : B ⇒ A) (k : D ⇒ B) (j : D′ ⇒ D) (m : D″ ⇒ D′) → f ∘ (k ∘ (j ∘ m)) ≈ (f ∘ (k ∘ j)) ∘ m
  re₃ f k j m = (refl⟩∘⟨ sym-assoc) ○ sym-assoc

  -- equal classes have Null representatives
  Rep-eq : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t → x ≈ y → Null s t
  Rep-eq rx ry e = null-resp (rep-pt rx) (rep-pt ry) (to q-≈ (q-pt rx ○ (e ⟩∘⟨refl) ○ ⟺ (q-pt ry)))

  null⇒conv : ∀ {a : Γ ×ᶜ N ⇒ Carrier} → Null a 1# → Converges a 1#
  null⇒conv {Γ} {a} n = limit-resp (H.+-congˡ _ (∘-1 π₁) ○ sub-add F a 1#) (H.+-identityˡ Γ 1#)
    (limit-+ n (limit-const 1#))

#⇒invertibleℝ : ∀ {x : Γ ⇒ ℝ} → x ℝR.# 0ℝ →
                Locally (λ k → Σ[ y ∈ _ ⇒ ℝ ] mulℝ ∘ ⟨ x ∘ k , y ⟩ ≈ 1ℝ)
#⇒invertibleℝ {x = x} p = mapᴸ (λ k (y , e) → mulℝ ∘ ⟨ x ∘ k , y ⟩ ,
    (⟺ (ElementLaws.·-assoc ℝ-laws (x ∘ k) (x ∘ k) y) ○ (refl⟩∘⟨ ⟨⟩-cong₂ (⟺ (sq-∘ x k)) refl) ○ e))
  (pos-inv (#⇒sq p))

invertible⇒#ℝ : ∀ {x y : Γ ⇒ ℝ} → mulℝ ∘ ⟨ x , y ⟩ ≈ 1ℝ → x ℝR.# 0ℝ
invertible⇒#ℝ {x = x} {y} e = runᴸ (⊩-descends {a = ⟨ x , 0ℝ ⟩} {φ = ℝR.#ₛ}) (lift⁺₂ x y >>=ᴸ
  λ k ((s , rx , (Ks , 0<Ks , rs)) , (t , ry , (Kt , 0<Kt , rt))) →
  mapᴸ (λ j (b , pu , pv) → ⊩-glue {φ = ℝR.#ₛ} b
      (⊩-resp-≈ (⟺ ⟨⟩∘ ○ re₃ ⟨ x , 0ℝ ⟩ k j (e₁ b)) (ℝR.#-inl
        (lt-intro (Rep-stable rx (j ∘ e₁ b)) Rep-0
                  (pos-resp (∘-- s _ ○ ⟺ (0-sub _)) (posOn⇒pos pu)))))
      (⊩-resp-≈ (⟺ ⟨⟩∘ ○ re₃ ⟨ x , 0ℝ ⟩ k j (e₂ b)) (ℝR.#-inr
        (lt-intro Rep-0 (Rep-stable rx (j ∘ e₂ b))
                  (pos-resp (⟺ (sub-0 _)) (posOn⇒pos pv))))))
    (inv-split arch 0<Ks (<⇒≤ 0<Kt) rs rt (null⇒conv (Rep-eq (Rep-· rx ry) Rep-1 e))))

------------------------------------------------------------------------
-- The ordered field

ℝ-isOrderedField : IsOrderedField ℝring
ℝ-isOrderedField = record
  { isPseudoOrder = record
    { <ₛ           = <ℝₛ
    ; <-asym       = <ℝ-asym
    ; <-cotrans    = <ℝ-cotrans
    ; ≤-antisym    = ≤ℝ-antisym
    }
  ; 0<1          = 0<ℝ1
  ; +-mono-<     = +-mono-<ℝ
  ; ·-pos        = ·-posℝ
  ; #⇒invertible = #⇒invertibleℝ
  ; invertible⇒# = invertible⇒#ℝ
  }

ℝᶜ : OrderedField
ℝᶜ = record { commutativeRing = ℝring ; isOrderedField = ℝ-isOrderedField }
