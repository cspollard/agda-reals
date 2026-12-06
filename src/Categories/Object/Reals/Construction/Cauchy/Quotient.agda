{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8, part 4: the Cauchy reals as a quotient, and their ring structure.
--
-- ℝ = R / Null, with q : R ⇒ ℝ the (effective, regular epi) quotient
-- map. Elements of ℝ lift along q locally (liftq). The ring operations
-- are first defined on R, on the sequences (addR, mulR, negR, constR),
-- and then descend along q (Descend) because they respect Null.
--
-- The ring laws on ℝ are then checked through lifts: Rep k x s says
-- that, at the stage k, x is the class of a regular sequence equal to
-- s; Rep is closed under the operations, and two elements with equal
-- sequences at a stage agree there (Rep-≈). Since equality is local
-- (≈-local), each law reduces to the pointwise law in the ring of
-- sequences.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Internal.Logic as Logic
import Categories.Internal.Sequence as Seq
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Construction.Cauchy.Quotient
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (heyting : Logic.HeytingSubobjects regular extensive)
  (F : OF.OrderedField regular extensive)
  (seqs : Seq.SequenceObject regular extensive pnno (OF.OrderedField.Carrier F))
  (quotients : Seq.EffectiveQuotients regular extensive pnno)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; module Equivalence)
open import Function.Construct.Composition using (_⇔-∘_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open Cover using (cover)
open Seq regular extensive pnno using (IsEquivalenceₛ; module Quotient)
open OF regular extensive using (cartesian; IsCommutativeRing; ElementLaws; fromElementLaws)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈; +-mono-≤)
open import Categories.Object.Reals.Analysis.Estimates regular extensive F using (0≤-·)
open import Categories.Object.Reals.Construction.Cauchy.Sequences regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Formulas regular extensive pnno heyting F seqs
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂-cong₂) renaming (_×_ to _×ᶜ_)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open OF.OrderedField F

private
  variable
    Γ Δ E X : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)

------------------------------------------------------------------------
-- The quotient

nullₛ-equiv : IsEquivalenceₛ Nullₛ
nullₛ-equiv = record
  { reflₛ  = λ x → from (null-⇔ x x) (null-refl (rep x))
  ; symₛ   = λ {_} {x} {y} p → from (null-⇔ y x) (null-sym (to (null-⇔ x y) p))
  ; transₛ = λ {_} {x} {y} {z} p p′ →
               from (null-⇔ x z) (null-trans (to (null-⇔ x y) p) (to (null-⇔ y z) p′))
  }

private
  module Qt = Quotient (quotients Nullₛ nullₛ-equiv)

ℝ : Obj
ℝ = Qt.X/E

q : R ⇒ ℝ
q = Qt.q

q-≈ : ∀ {x y : Γ ⇒ R} → q ∘ x ≈ q ∘ y ⇔ Null (rep x) (rep y)
q-≈ {x = x} {y} = null-⇔ x y ⇔-∘ Qt.effective

q-later : ∀ {x y : Γ ⇒ R} (k : Δ ⇒ Γ) → q ∘ x ≈ q ∘ y → q ∘ (x ∘ k) ≈ q ∘ (y ∘ k)
q-later k p = sym-assoc ○ (p ⟩∘⟨refl) ○ assoc

qcover : Cover ℝ
qcover = record { Γ′ = R ; cover = q ; covers = Qt.q-epi }

-- every element of ℝ is locally a class
opaque
  liftq : (x : Γ ⇒ ℝ) → Locally (λ {Δ} k → Σ[ a ∈ Δ ⇒ R ] q ∘ a ≈ x ∘ k)
  liftq x = let pulled d m eq = pullback-cover qcover x in d ▸ (m , ⟺ eq)

-- equality is local
≈-local : ∀ {f g : Γ ⇒ X} → Locally (λ k → f ∘ k ≈ g ∘ k) → f ≈ g
≈-local (c ▸ eq) = cover-epi c eq

------------------------------------------------------------------------
-- Regularity of the elements of R, at a stage

rep-cong : ∀ {a b : Γ ⇒ R} → a ≈ b → rep a ≈ rep b
rep-cong p = refl⟩∘⟨ ⁂-cong₂ (refl⟩∘⟨ p) refl

rep-sub : ∀ (a : Γ ⇒ R) (h : Δ ⇒ Γ) → rep a ∘ (h ⁂ id) ≈ rep (a ∘ h)
rep-sub a h = ⟺ (rep-∘ a h)

RegAt : (a : Γ ⇒ R) (k : Δ ⇒ Γ) → Δ ⇒ Carrier → Set (o ⊔ ℓ ⊔ e)
RegAt a k K = 0# ≤ K × LinReg K (rep (a ∘ k))

reg : (a : Γ ⇒ R) → Locally (λ k → Σ[ K ∈ _ ⇒ Carrier ] RegAt a k K)
reg a = mapᴸ (λ k (K , p , r) → K , p , linreg-resp refl (refl⟩∘⟨ ⁂-cong₂ assoc refl) r) (rep-reg a)

reg-stable : ∀ {a : Γ ⇒ R} {k : Δ ⇒ Γ} {K} → RegAt a k K → (j : E ⇒ Δ) → RegAt a (k ∘ j) (K ∘ j)
reg-stable {a = a} {k} (p , r) j =
  nonneg∘ j p , linreg-resp refl (rep-sub (a ∘ k) j ○ rep-cong assoc) (linreg-stable j r)

reg₂ : (a b : Γ ⇒ R) →
       Locally (λ k → Σ[ K ∈ _ ⇒ Carrier ] RegAt a k K × Σ[ L ∈ _ ⇒ Carrier ] RegAt b k L)
reg₂ a b = reg a >>=ᴸ λ k (K , ra) →
  mapᴸ (λ j (L , p , r) → K ∘ j , reg-stable ra j , L , p , linreg-resp refl (rep-cong assoc) r)
       (reg (b ∘ k))

------------------------------------------------------------------------
-- Elements of R from locally regular sequences

RegSeq : Γ ×ᶜ N ⇒ Carrier → Set (o ⊔ ℓ ⊔ e)
RegSeq x = Locally (λ k → Σ[ K ∈ _ ⇒ Carrier ] (0# ≤ K × LinReg K (x ∘ (k ⁂ id))))

opaque
  mkR : (x : Γ ×ᶜ N ⇒ Carrier) → RegSeq x → Γ ⇒ R
  mkR x p = elem (curry x) (mapᴸ (λ k (K , p₀ , r) → K , p₀ , linreg-resp refl (eq k) r) p)
    where
    eq : ∀ {Δ} (k : Δ ⇒ _) → x ∘ (k ⁂ id) ≈ seq (curry x ∘ k)
    eq k = ⟺ (seq-∘ (curry x) k ○ (seq-curry x ⟩∘⟨refl))

  rep-mkR : ∀ (x : Γ ×ᶜ N ⇒ Carrier) (p : RegSeq x) (h : Δ ⇒ Γ) → rep (mkR x p ∘ h) ≈ x ∘ (h ⁂ id)
  rep-mkR x p h = rep-∘ _ h ○ ((rep-elem (curry x) _ ○ seq-curry x) ⟩∘⟨refl)

0≤+ : ∀ {a b : Γ ⇒ Carrier} → 0# ≤ a → 0# ≤ b → 0# ≤ a + b
0≤+ {Γ} p p′ = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F p p′)

------------------------------------------------------------------------
-- The operations on R

addR : R ×ᶜ R ⇒ R
addR = mkR (rep π₁ + rep π₂) (mapᴸ (λ k (K , (p , r) , L , (p′ , r′)) →
         K + L , 0≤+ p p′ , linreg-resp refl (eq k) (linreg-+ r r′)) (reg₂ π₁ π₂))
  where
  eq : ∀ {Δ} (k : Δ ⇒ R ×ᶜ R) → rep (π₁ ∘ k) + rep (π₂ ∘ k) ≈ (rep π₁ + rep π₂) ∘ (k ⁂ id)
  eq k = ⟺ (∘-+ _ _ _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-sub π₁ k) (rep-sub π₂ k)))

mulR : R ×ᶜ R ⇒ R
mulR = mkR (rep π₁ · rep π₂) (mapᴸ (λ k (K , (p , r) , L , (p′ , r′)) →
         bound K (rep (π₁ ∘ k)) · L + bound L (rep (π₂ ∘ k)) · K ,
         0≤+ (0≤-· (<⇒≤ (bound-pos {x = rep (π₁ ∘ k)} p)) p′)
             (0≤-· (<⇒≤ (bound-pos {x = rep (π₂ ∘ k)} p′)) p) ,
         linreg-resp refl (eq k) (linreg-· p p′ r r′)) (reg₂ π₁ π₂))
  where
  eq : ∀ {Δ} (k : Δ ⇒ R ×ᶜ R) → rep (π₁ ∘ k) · rep (π₂ ∘ k) ≈ (rep π₁ · rep π₂) ∘ (k ⁂ id)
  eq k = ⟺ (∘-· _ _ _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-sub π₁ k) (rep-sub π₂ k)))

negR : R ⇒ R
negR = mkR (- rep id) (mapᴸ (λ k (K , p , r) → K , p , linreg-resp refl (eq k) (linreg-neg r)) (reg id))
  where
  eq : ∀ {Δ} (k : Δ ⇒ R) → - rep (id ∘ k) ≈ (- rep id) ∘ (k ⁂ id)
  eq k = ⟺ (∘-- (rep id) _ ○ (refl⟩∘⟨ rep-sub id k))

-- the constant sequence
constR : (c : Γ ⇒ Carrier) → Γ ⇒ R
constR c = mkR (c ∘ π₁) (pureᴸ (0# , ≤-refl , linreg-resp refl eq (linreg-const c)))
  where
  eq : c ∘ π₁ ≈ (c ∘ π₁) ∘ (id ⁂ id)
  eq = ⟺ (pullʳ project₁ ○ (refl⟩∘⟨ identityˡ))

rep-add : ∀ (a b : Γ ⇒ R) → rep (addR ∘ ⟨ a , b ⟩) ≈ rep a + rep b
rep-add a b = rep-mkR (rep π₁ + rep π₂) _ _ ○ ∘-+ _ _ _ ○
  (refl⟩∘⟨ ⟨⟩-cong₂ (rep-sub π₁ _ ○ rep-cong project₁) (rep-sub π₂ _ ○ rep-cong project₂))

rep-mul : ∀ (a b : Γ ⇒ R) → rep (mulR ∘ ⟨ a , b ⟩) ≈ rep a · rep b
rep-mul a b = rep-mkR (rep π₁ · rep π₂) _ _ ○ ∘-· _ _ _ ○
  (refl⟩∘⟨ ⟨⟩-cong₂ (rep-sub π₁ _ ○ rep-cong project₁) (rep-sub π₂ _ ○ rep-cong project₂))

rep-neg : ∀ (a : Γ ⇒ R) → rep (negR ∘ a) ≈ - rep a
rep-neg a = rep-mkR (- rep id) _ _ ○ ∘-- (rep id) _ ○ (refl⟩∘⟨ (rep-sub id a ○ rep-cong identityˡ))

rep-const : ∀ (c : Γ ⇒ Carrier) (h : Δ ⇒ Γ) → rep (constR c ∘ h) ≈ (c ∘ h) ∘ π₁
rep-const c h = rep-mkR (c ∘ π₁) _ _ ○ pullʳ project₁ ○ sym-assoc

------------------------------------------------------------------------
-- Descent of a binary operation along q

Compat : (R ×ᶜ R ⇒ R) → Set (o ⊔ ℓ ⊔ e)
Compat f = ∀ {Γ} {u u′ v v′ : Γ ⇒ R} → q ∘ u ≈ q ∘ u′ → q ∘ v ≈ q ∘ v′ →
           q ∘ f ∘ ⟨ u , v ⟩ ≈ q ∘ f ∘ ⟨ u′ , v′ ⟩

push : ∀ (f : R ×ᶜ R ⇒ R) {u v : Γ ⇒ R} (h : Δ ⇒ Γ) →
       (q ∘ f ∘ ⟨ u , v ⟩) ∘ h ≈ q ∘ f ∘ ⟨ u ∘ h , v ∘ h ⟩
push f h = pullʳ (pullʳ ⟨⟩∘)

opaque
  lift₂ : (x y : Γ ⇒ ℝ) →
          Locally (λ {Δ} k → Σ[ a ∈ Δ ⇒ R ] q ∘ a ≈ x ∘ k × Σ[ b ∈ Δ ⇒ R ] q ∘ b ≈ y ∘ k)
  lift₂ x y = liftq x >>=ᴸ λ k (a , ea) →
    mapᴸ (λ j (b , eb) → a ∘ j , (sym-assoc ○ (ea ⟩∘⟨refl) ○ assoc) , b , (eb ○ assoc)) (liftq (y ∘ k))

module Descend (f : R ×ᶜ R ⇒ R) (compat : Compat f) where
  private
    l = lift₂ {Γ = ℝ ×ᶜ ℝ} π₁ π₂
    c = Locally.cov l
    C = cover c
    a = proj₁ (Locally.val l)
    ea = proj₁ (proj₂ (Locally.val l))
    b = proj₁ (proj₂ (proj₂ (Locally.val l)))
    eb = proj₂ (proj₂ (proj₂ (Locally.val l)))

    same : ∀ {z : _ ⇒ R} {π : ℝ ×ᶜ ℝ ⇒ ℝ} {D} {h g : D ⇒ _} →
           q ∘ z ≈ π ∘ C → C ∘ h ≈ C ∘ g → q ∘ (z ∘ h) ≈ q ∘ (z ∘ g)
    same ez e = sym-assoc ○ (ez ⟩∘⟨refl) ○ pullʳ e ○ sym-assoc ○ (⟺ ez ⟩∘⟨refl) ○ assoc

    D = descend c (q ∘ f ∘ ⟨ a , b ⟩) λ h g e →
          push f h ○ compat (same ea e) (same eb e) ○ ⟺ (push f g)

  opaque
    opℝ : ℝ ×ᶜ ℝ ⇒ ℝ
    opℝ = proj₁ D

    opℝ-β : ∀ (u v : Γ ⇒ R) → opℝ ∘ ⟨ q ∘ u , q ∘ v ⟩ ≈ q ∘ f ∘ ⟨ u , v ⟩
    opℝ-β u v = go (pullback-cover c ⟨ q ∘ u , q ∘ v ⟩)
      where
      go : PulledBack c ⟨ q ∘ u , q ∘ v ⟩ → opℝ ∘ ⟨ q ∘ u , q ∘ v ⟩ ≈ q ∘ f ∘ ⟨ u , v ⟩
      go (pulled d m e) = cover-epi d (begin
          (opℝ ∘ ⟨ q ∘ u , q ∘ v ⟩) ∘ cover d   ≈⟨ pullʳ e ⟩
          opℝ ∘ C ∘ m                            ≈⟨ pullˡ (proj₂ D) ⟩
          (q ∘ f ∘ ⟨ a , b ⟩) ∘ m               ≈⟨ push f m ⟩
          q ∘ f ∘ ⟨ a ∘ m , b ∘ m ⟩             ≈⟨ compat (at ea project₁) (at eb project₂) ⟩
          q ∘ f ∘ ⟨ u ∘ cover d , v ∘ cover d ⟩ ≈˘⟨ push f (cover d) ⟩
          (q ∘ f ∘ ⟨ u , v ⟩) ∘ cover d         ∎)
        where
        at : ∀ {z : _ ⇒ R} {π : ℝ ×ᶜ ℝ ⇒ ℝ} {w : _ ⇒ R} → q ∘ z ≈ π ∘ C →
             π ∘ ⟨ q ∘ u , q ∘ v ⟩ ≈ q ∘ w → q ∘ (z ∘ m) ≈ q ∘ (w ∘ cover d)
        at ez p = sym-assoc ○ (ez ⟩∘⟨refl) ○ pullʳ (⟺ e) ○ sym-assoc ○ (p ⟩∘⟨refl) ○ assoc

------------------------------------------------------------------------
-- The operations respect Null

compat-add : Compat addR
compat-add {u = u} {u′} {v} {v′} p p′ =
  from q-≈ (null-resp (⟺ (rep-add u v)) (⟺ (rep-add u′ v′)) (null-+ (to q-≈ p) (to q-≈ p′)))

compat-neg : Compat (negR ∘ π₁)
compat-neg {u = u} {u′} {v} {v′} p p′ =
  from q-≈ (null-resp (⟺ (rep-cong (pullʳ project₁) ○ rep-neg u))
                      (⟺ (rep-cong (pullʳ project₁) ○ rep-neg u′)) (null-neg (to q-≈ p)))

compat-mul : Compat mulR
compat-mul {u = u} {u′} {v} {v′} p p′ = ≈-local (mapᴸ (λ k (K , (pK , rK) , L , (pL , rL)) →
    push mulR k ○
    from q-≈ (null-resp (⟺ (rep-mul (u ∘ k) (v ∘ k))) (⟺ (rep-mul (u′ ∘ k) (v′ ∘ k)))
                        (null-· pK pL rK rL (to q-≈ (q-later k p)) (to q-≈ (q-later k p′)))) ○
    ⟺ (push mulR k))
  (reg₂ u v′))

------------------------------------------------------------------------
-- The ring operations on ℝ

private
  module Add = Descend addR compat-add
  module Mul = Descend mulR compat-mul
  module Neg = Descend (negR ∘ π₁) compat-neg

addℝ mulℝ : ℝ ×ᶜ ℝ ⇒ ℝ
addℝ = Add.opℝ
mulℝ = Mul.opℝ


zeroR oneR : ⊤ ⇒ R
zeroR = constR zero
oneR  = constR one

zeroℝ oneℝ : ⊤ ⇒ ℝ
zeroℝ = q ∘ zeroR
oneℝ  = q ∘ oneR

addℝ-β : ∀ (u v : Γ ⇒ R) → addℝ ∘ ⟨ q ∘ u , q ∘ v ⟩ ≈ q ∘ addR ∘ ⟨ u , v ⟩
addℝ-β = Add.opℝ-β

mulℝ-β : ∀ (u v : Γ ⇒ R) → mulℝ ∘ ⟨ q ∘ u , q ∘ v ⟩ ≈ q ∘ mulR ∘ ⟨ u , v ⟩
mulℝ-β = Mul.opℝ-β

opaque
  negℝ : ℝ ⇒ ℝ
  negℝ = Neg.opℝ ∘ ⟨ id , id ⟩

  negℝ-β : ∀ (u : Γ ⇒ R) → negℝ ∘ q ∘ u ≈ q ∘ negR ∘ u
  negℝ-β u = begin
    (Neg.opℝ ∘ ⟨ id , id ⟩) ∘ q ∘ u        ≈⟨ pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ identityˡ) ⟩
    Neg.opℝ ∘ ⟨ q ∘ u , q ∘ u ⟩            ≈⟨ Neg.opℝ-β u u ⟩
    q ∘ (negR ∘ π₁) ∘ ⟨ u , u ⟩            ≈⟨ refl⟩∘⟨ pullʳ project₁ ⟩
    q ∘ negR ∘ u                           ∎

------------------------------------------------------------------------
-- Lifts with their sequences

record Rep {Γ Δ} (k : Δ ⇒ Γ) (x : Γ ⇒ ℝ) (s : Δ ×ᶜ N ⇒ Carrier) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkRep
  field
    pt     : Δ ⇒ R
    q-pt   : q ∘ pt ≈ x ∘ k
    rep-pt : rep pt ≈ s

open Rep

Rep-≈ : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t → s ≈ t → x ∘ k ≈ y ∘ k
Rep-≈ rx ry st = ⟺ (q-pt rx) ○ (refl⟩∘⟨ rep-ext (rep-pt rx ○ st ○ ⟺ (rep-pt ry))) ○ q-pt ry

Rep-stable : ∀ {k : Δ ⇒ Γ} {x : Γ ⇒ ℝ} {s} → Rep k x s → (j : E ⇒ Δ) → Rep (k ∘ j) x (s ∘ (j ⁂ id))
Rep-stable rx j = mkRep (pt rx ∘ j) (sym-assoc ○ (q-pt rx ⟩∘⟨refl) ○ assoc)
                        (rep-∘ (pt rx) j ○ (rep-pt rx ⟩∘⟨refl))

private
  bin : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} (f : R ×ᶜ R ⇒ R) (fℝ : ℝ ×ᶜ ℝ ⇒ ℝ) (a b : Δ ⇒ R) →
        fℝ ∘ ⟨ q ∘ a , q ∘ b ⟩ ≈ q ∘ f ∘ ⟨ a , b ⟩ → q ∘ a ≈ x ∘ k → q ∘ b ≈ y ∘ k →
        q ∘ f ∘ ⟨ a , b ⟩ ≈ (fℝ ∘ ⟨ x , y ⟩) ∘ k
  bin f fℝ a b β ea eb = ⟺ β ○ (refl⟩∘⟨ ⟨⟩-cong₂ ea eb) ○ ⟺ (pullʳ ⟨⟩∘)

Rep-+ : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t →
        Rep k (addℝ ∘ ⟨ x , y ⟩) (s + t)
Rep-+ rx ry = mkRep (addR ∘ ⟨ pt rx , pt ry ⟩)
  (bin addR addℝ _ _ (addℝ-β (pt rx) (pt ry)) (q-pt rx) (q-pt ry))
  (rep-add _ _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-pt rx) (rep-pt ry)))

Rep-· : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t →
        Rep k (mulℝ ∘ ⟨ x , y ⟩) (s · t)
Rep-· rx ry = mkRep (mulR ∘ ⟨ pt rx , pt ry ⟩)
  (bin mulR mulℝ _ _ (mulℝ-β (pt rx) (pt ry)) (q-pt rx) (q-pt ry))
  (rep-mul _ _ ○ (refl⟩∘⟨ ⟨⟩-cong₂ (rep-pt rx) (rep-pt ry)))

Rep-neg : ∀ {k : Δ ⇒ Γ} {x : Γ ⇒ ℝ} {s} → Rep k x s → Rep k (negℝ ∘ x) (- s)
Rep-neg rx = mkRep (negR ∘ pt rx)
  (⟺ (negℝ-β (pt rx)) ○ (refl⟩∘⟨ q-pt rx) ○ sym-assoc)
  (rep-neg _ ○ (refl⟩∘⟨ rep-pt rx))

-- the class of a constant
Rep-const : ∀ {k : Δ ⇒ Γ} (c : ⊤ ⇒ Carrier) → Rep k ((q ∘ constR c) ∘ !) ((c ∘ !) ∘ π₁)
Rep-const {k = k} c = mkRep (constR c ∘ !) (sym-assoc ○ (refl⟩∘⟨ !-unique (! ∘ k)) ○ sym-assoc)
  (rep-const c !)

Rep-0 : ∀ {k : Δ ⇒ Γ} → Rep k (zeroℝ ∘ !) 0#
Rep-0 = let r = Rep-const zero in mkRep (pt r) (q-pt r) (rep-pt r ○ ∘-0 π₁)

Rep-1 : ∀ {k : Δ ⇒ Γ} → Rep k (oneℝ ∘ !) 1#
Rep-1 = let r = Rep-const one in mkRep (pt r) (q-pt r) (rep-pt r ○ ∘-1 π₁)

Rep-lift : ∀ (x : Γ ⇒ ℝ) → Locally (λ k → Σ[ s ∈ _ ] Rep k x s)
Rep-lift x = mapᴸ (λ k (a , ea) → rep a , mkRep a ea refl) (liftq x)

Rep-lift₂ : ∀ (x y : Γ ⇒ ℝ) → Locally (λ k → Σ[ s ∈ _ ] Rep k x s × Σ[ t ∈ _ ] Rep k y t)
Rep-lift₂ x y = Rep-lift x >>=ᴸ λ k (s , rx) →
  mapᴸ (λ j (t , ry) → _ , Rep-stable rx j , t , mkRep (pt ry) (q-pt ry ○ assoc) (rep-pt ry))
       (Rep-lift (y ∘ k))

Rep-lift₃ : ∀ (x y z : Γ ⇒ ℝ) →
            Locally (λ k → Σ[ s ∈ _ ] Rep k x s × Σ[ t ∈ _ ] Rep k y t × Σ[ u ∈ _ ] Rep k z u)
Rep-lift₃ x y z = Rep-lift₂ x y >>=ᴸ λ k (s , rx , t , ry) →
  mapᴸ (λ j (u , rz) → _ , Rep-stable rx j , _ , Rep-stable ry j ,
                        u , mkRep (pt rz) (q-pt rz ○ assoc) (rep-pt rz))
       (Rep-lift (z ∘ k))

------------------------------------------------------------------------
-- The ring laws

private
  infixl 7 _·ℝ_
  infixl 6 _+ℝ_
  _+ℝ_ _·ℝ_ : (x y : Γ ⇒ ℝ) → Γ ⇒ ℝ
  x +ℝ y = addℝ ∘ ⟨ x , y ⟩
  x ·ℝ y = mulℝ ∘ ⟨ x , y ⟩

ℝ-laws : ElementLaws addℝ mulℝ zeroℝ oneℝ negℝ
ℝ-laws = record
  { +-assoc = λ x y z → ≈-local (mapᴸ (λ _ (s , rx , t , ry , u , rz) →
      Rep-≈ (Rep-+ (Rep-+ rx ry) rz) (Rep-+ rx (Rep-+ ry rz)) (H.+-assoc _ s t u)) (Rep-lift₃ x y z))
  ; +-identityˡ = λ x → ≈-local (mapᴸ (λ _ (s , rx) →
      Rep-≈ (Rep-+ Rep-0 rx) rx (H.+-identityˡ _ s)) (Rep-lift x))
  ; +-identityʳ = λ x → ≈-local (mapᴸ (λ _ (s , rx) →
      Rep-≈ (Rep-+ rx Rep-0) rx (H.+-identityʳ _ s)) (Rep-lift x))
  ; -‿inverseˡ = λ x → ≈-local (mapᴸ (λ _ (s , rx) →
      Rep-≈ (Rep-+ (Rep-neg rx) rx) Rep-0 (H.-‿inverseˡ _ s)) (Rep-lift x))
  ; -‿inverseʳ = λ x → ≈-local (mapᴸ (λ _ (s , rx) →
      Rep-≈ (Rep-+ rx (Rep-neg rx)) Rep-0 (H.-‿inverseʳ _ s)) (Rep-lift x))
  ; ·-assoc = λ x y z → ≈-local (mapᴸ (λ _ (s , rx , t , ry , u , rz) →
      Rep-≈ (Rep-· (Rep-· rx ry) rz) (Rep-· rx (Rep-· ry rz)) (H.*-assoc _ s t u)) (Rep-lift₃ x y z))
  ; ·-identityˡ = λ x → ≈-local (mapᴸ (λ _ (s , rx) →
      Rep-≈ (Rep-· Rep-1 rx) rx (H.*-identityˡ _ s)) (Rep-lift x))
  ; ·-identityʳ = λ x → ≈-local (mapᴸ (λ _ (s , rx) →
      Rep-≈ (Rep-· rx Rep-1) rx (H.*-identityʳ _ s)) (Rep-lift x))
  ; +-comm = λ x y → ≈-local (mapᴸ (λ _ (s , rx , t , ry) →
      Rep-≈ (Rep-+ rx ry) (Rep-+ ry rx) (H.+-comm _ s t)) (Rep-lift₂ x y))
  ; ·-comm = λ x y → ≈-local (mapᴸ (λ _ (s , rx , t , ry) →
      Rep-≈ (Rep-· rx ry) (Rep-· ry rx) (H.*-comm _ s t)) (Rep-lift₂ x y))
  ; distribˡ = λ x y z → ≈-local (mapᴸ (λ _ (s , rx , t , ry , u , rz) →
      Rep-≈ (Rep-· rx (Rep-+ ry rz)) (Rep-+ (Rep-· rx ry) (Rep-· rx rz)) (H.distribˡ _ s t u))
      (Rep-lift₃ x y z))
  }

ℝ-isCommutativeRing : IsCommutativeRing ℝ
ℝ-isCommutativeRing = fromElementLaws addℝ mulℝ zeroℝ oneℝ negℝ ℝ-laws
