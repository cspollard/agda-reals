{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8, part 6: F inside the Cauchy reals.
--
-- ι : F ⇒ ℝ sends c to the class of the constant sequence; it is a ring
-- map. A 1-regular sequence x has a class [ x ] (cls), two classes agree
-- iff the sequences are Null, every element of ℝ is locally a class
-- (cls-lift: rescale the index of a K-regular representative by the
-- Archimedean P > K), and ι ∘ x converges to [ x ] at rate 1/(n+1)
-- (cls-limit).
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

module Categories.Object.Reals.Construction.Cauchy.Embedding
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
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)

open Logic regular extensive
open OF regular extensive using (cartesian; CommutativeRing; OrderedField; CommutativeRing⇒)
open import Categories.Object.OrderedField.Properties regular extensive using (≤-resp-≈; +-mono-≤; <+1; 0<1′)
open Spec regular extensive pnno using (Within; mkWithin; IsArchimedean)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F using (ι; r-pos; 1/[1+_]; within-resp; within-mono)
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (r-anti; r-scale; ι-suc)
open import Categories.Object.Reals.Analysis.Cauchy regular extensive pnno F using (small)
open import Categories.Object.Reals.Construction.Cauchy.Sequences regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Positive regular extensive pnno F
open import Categories.Object.Reals.Construction.Cauchy.Formulas regular extensive pnno heyting F seqs using (rep)
open import Categories.Object.Reals.Construction.Cauchy.Quotient regular extensive pnno heyting F seqs quotients
open import Categories.Object.Reals.Construction.Cauchy.Order regular extensive pnno heyting F seqs quotients arch
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩; η)
  renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open Rep

private
  variable
    Γ Δ E : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)
  module ℝ = OrderedField ℝᶜ

  idid : id ⁂ id ≈ id {Γ ×ᶜ N}
  idid = ⟨⟩-cong₂ identityˡ identityˡ ○ η

  rearr : ∀ {A B R ρ : Γ ⇒ Carrier} → A - B ≤ R + ρ → (A - B) - R ≤ ρ
  rearr {Γ} {A} {B} {R} {ρ} le = ≤-resp-≈ F refl eq (+-mono-≤ F le ≤-refl)
    where
    open RS Γ
    eq : (R + ρ) - R ≈ ρ
    eq = solve 2 (λ R ρ → (R :+ ρ) :- R := ρ) refl R ρ

------------------------------------------------------------------------
-- The constant classes

ιℝ : Carrier ⇒ ℝ
ιℝ = q ∘ constR id

Rep-ι : ∀ (c : Γ ⇒ Carrier) {k : Δ ⇒ Γ} → Rep k (ιℝ ∘ c) ((c ∘ k) ∘ π₁)
Rep-ι c {k} = mkRep (constR id ∘ (c ∘ k)) (sym-assoc ○ sym-assoc)
                    (rep-const id (c ∘ k) ○ (identityˡ ⟩∘⟨refl))

ι-const : ∀ (c : Γ ⇒ Carrier) → ιℝ ∘ c ≈ q ∘ constR c
ι-const c = assoc
  ○ from q-≈ (null-resp (⟺ (rep-const id c)) (⟺ (rep-const c id))
       (null-resp refl ((identityˡ ○ ⟺ identityʳ) ⟩∘⟨refl) (null-refl _)))
  ○ (refl⟩∘⟨ identityʳ)

private
  Rep-same : ∀ {k : Δ ⇒ Γ} {x y : Γ ⇒ ℝ} {s t} → Rep k x s → Rep k y t → s ≈ t → x ≈ y → x ∘ k ≈ y ∘ k
  Rep-same rx ry e _ = Rep-null rx ry (null-resp refl e (null-refl _))

  -- a map out of Carrier × Carrier is determined by its value at id
  at-id : ∀ {f g : Γ ⇒ ℝ} → f ∘ id ≈ g ∘ id → f ≈ g
  at-id e = ⟺ identityʳ ○ e ○ identityʳ

  pair : ∀ (op : Carrier ×ᶜ Carrier ⇒ Carrier) → op ≈ op ∘ ⟨ π₁ , π₂ ⟩
  pair op = ⟺ ((refl⟩∘⟨ η) ○ identityʳ)

ι-hom : CommutativeRing⇒ commutativeRing ℝring
ι-hom = record
  { arr           = ιℝ
  ; preserves-add = at-id (Rep-null (Rep-ι add) (Rep-+ (Rep-ι π₁) (Rep-ι π₂))
      (null-resp refl (eq∘ add ○ ∘-+ π₁ π₂ π₁ ○ H.+-cong _ (⟺ identityʳ ⟩∘⟨refl) (⟺ identityʳ ⟩∘⟨refl))
        (null-refl _)))
  ; preserves-mul = at-id (Rep-null (Rep-ι mul) (Rep-· (Rep-ι π₁) (Rep-ι π₂))
      (null-resp refl (eq∘ mul ○ ∘-· π₁ π₂ π₁ ○ H.*-cong _ (⟺ identityʳ ⟩∘⟨refl) (⟺ identityʳ ⟩∘⟨refl))
        (null-refl _)))
  ; preserves-0   = ι-const zero
  ; preserves-1   = ι-const one
  }
  where
  eq∘ : ∀ (op : Carrier ×ᶜ Carrier ⇒ Carrier) → (op ∘ id) ∘ π₁ ≈ (op ∘ ⟨ π₁ , π₂ ⟩) ∘ π₁
  eq∘ op = (identityʳ ○ pair op) ⟩∘⟨refl

------------------------------------------------------------------------
-- Classes of 1-regular sequences

private
  regseq : ∀ {x : Γ ×ᶜ N ⇒ Carrier} → LinReg 1# x → RegSeq x
  regseq r = pureᴸ (1# , <⇒≤ (0<1′ F) , linreg-resp refl (⟺ (refl⟩∘⟨ idid ○ identityʳ)) r)

cls : (x : Γ ×ᶜ N ⇒ Carrier) → LinReg 1# x → Γ ⇒ ℝ
cls x r = q ∘ mkR x (regseq r)

rep-cls : ∀ (x : Γ ×ᶜ N ⇒ Carrier) (r : LinReg 1# x) → rep (mkR x (regseq r)) ≈ x
rep-cls x r = rep-cong (⟺ identityʳ) ○ rep-mkR x _ id ○ (refl⟩∘⟨ idid) ○ identityʳ

Rep-cls : ∀ {x : Γ ×ᶜ N ⇒ Carrier} (r : LinReg 1# x) (g : Δ ⇒ Γ) {h : E ⇒ Δ} →
          Rep h (cls x r ∘ g) (x ∘ ((g ∘ h) ⁂ id))
Rep-cls {x = x} r g {h} = mkRep (mkR x (regseq r) ∘ (g ∘ h)) (sym-assoc ○ sym-assoc) (rep-mkR x _ (g ∘ h))

cls-≈ : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} (rx : LinReg 1# x) (ry : LinReg 1# y) →
        cls x rx ≈ cls y ry ⇔ Null x y
cls-≈ {x = x} {y} rx ry = mk⇔ there back
  where
  there : cls x rx ≈ cls y ry → Null x y
  there e = null-resp (rep-cls x rx) (rep-cls y ry) (to q-≈ e)
  back : Null x y → cls x rx ≈ cls y ry
  back n = from q-≈ (null-resp (⟺ (rep-cls x rx)) (⟺ (rep-cls y ry)) n)

-- every element is locally a class
cls-lift : (z : Γ ⇒ ℝ) →
           Locally (λ k → Σ[ x ∈ _ ×ᶜ N ⇒ Carrier ] Σ[ r ∈ LinReg 1# x ] cls x r ≈ z ∘ k)
cls-lift z = lift⁺ z >>=ᴸ λ k (s , rz , (K , 0<K , rs)) →
  mapᴸ (λ j (P , lt) → step k j rz 0<K rs P lt) (IsArchimedean.archimedean arch K)
  where
  step : ∀ {D D′} (k : D ⇒ _) (j : D′ ⇒ D) {s K} → Rep k z s → 0# < K → LinReg K s →
         (P : D′ ⇒ N) → K ∘ j < ι ∘ P →
         Σ[ x ∈ D′ ×ᶜ N ⇒ Carrier ] Σ[ r ∈ LinReg 1# x ] cls x r ≈ z ∘ (k ∘ j)
  step {D′ = D′} k j {s} {K} rz 0<K rs P lt = x , rx , eq
    where
    s′ = s ∘ (j ⁂ id)
    K′ = K ∘ j
    rs′ : LinReg K′ s′
    rs′ = linreg-stable j rs
    0<K′ : 0# < K′
    0<K′ = pos∘ j 0<K
    d : D′ ×ᶜ N ⇒ N
    d = (P ∘ π₁) ℕ.· ℕ.suc π₂
    x = reindex s′ d

    Ω : ∀ {G} (g : G ⇒ D′) (m : G ⇒ N) → (P ∘ g) ℕ.· ℕ.suc m ℕ.+ m ≈ m ℕ.+ d ∘ ⟨ g , m ⟩
    Ω g m = ℕ.+-comm _ m ○ ℕ.+-cong refl (⟺ (ℕ.∘-· (P ∘ π₁) (ℕ.suc π₂) ⟨ g , m ⟩
                                              ○ ℕ.·-cong (pullʳ project₁) (pullʳ project₂)))

    Kle : ∀ {G} (g : G ⇒ D′) → K′ ∘ g ≤ ι ∘ ℕ.suc (P ∘ g)
    Kle g = ≤-trans (<⇒≤ (<-resp-≈ refl assoc (<-stable g lt)))
                    (≤-resp-≈ F refl (⟺ (ι-suc (P ∘ g))) (<⇒≤ (<+1 F _)))

    sc : ∀ {G} (g : G ⇒ D′) (m : G ⇒ N) → 1/[1+ m ℕ.+ d ∘ ⟨ g , m ⟩ ] · (K′ ∘ g) ≤ 1/[1+ m ]
    sc g m = ≤-resp-≈ F (H.*-congʳ _ (refl⟩∘⟨ Ω g m)) refl (r-scale (P ∘ g) m (Kle g))

    rx : LinReg 1# x
    rx = mkLinReg λ {G} g m n →
      within-resp refl (⟺ (reindex-at s′ d g m)) (⟺ (reindex-at s′ d g n))
        (within-mono (le g m n) (linreg rs′ g (m ℕ.+ d ∘ ⟨ g , m ⟩) (n ℕ.+ d ∘ ⟨ g , n ⟩)))
      where
      le : ∀ {G} (g : G ⇒ D′) (m n : G ⇒ N) →
           (K′ ∘ g) · (1/[1+ m ℕ.+ d ∘ ⟨ g , m ⟩ ] + 1/[1+ n ℕ.+ d ∘ ⟨ g , n ⟩ ]) ≤ (1# ∘ g) · (1/[1+ m ] + 1/[1+ n ])
      le {G} g m n = ≤-resp-≈ F (⟺ e₁) (⟺ e₂) (+-mono-≤ F (sc g m) (sc g n))
        where
        open RS G
        e₁ : (K′ ∘ g) · (1/[1+ m ℕ.+ d ∘ ⟨ g , m ⟩ ] + 1/[1+ n ℕ.+ d ∘ ⟨ g , n ⟩ ])
             ≈ 1/[1+ m ℕ.+ d ∘ ⟨ g , m ⟩ ] · (K′ ∘ g) + 1/[1+ n ℕ.+ d ∘ ⟨ g , n ⟩ ] · (K′ ∘ g)
        e₁ = solve 3 (λ k a b → k :* (a :+ b) := a :* k :+ b :* k) refl _ _ _
        e₂ : (1# ∘ g) · (1/[1+ m ] + 1/[1+ n ]) ≈ 1/[1+ m ] + 1/[1+ n ]
        e₂ = H.*-congʳ G (∘-1 g) ○ H.*-identityˡ G _

    rz′ = Rep-stable rz j

    eq : cls x rx ≈ z ∘ (k ∘ j)
    eq = from q-≈ (null-resp (⟺ (rep-cls x rx)) (⟺ (rep-pt rz′))
                    (null-sym (null-reindex arch d 0<K′ rs′)))
       ○ q-pt rz′


------------------------------------------------------------------------
-- ι ∘ x converges to [ x ]

-- an eventually positive z below 1/(m+1) is impossible
pos-below : ∀ {z : Γ ×ᶜ N ⇒ Carrier} → Pos z →
            (∀ {D} (g : D ⇒ Γ) (m : D ⇒ N) → z ∘ ⟨ g , m ⟩ ≤ 1/[1+ m ]) → IsInitial Γ
pos-below pz bd = runᴸ initial-descends (pz >>=ᴸ λ k (ε , M , p) →
  mapᴸ (λ j (n , le) →
    let p′ = posAt-stable p j
        a₁ = posAt-at p′ n
        a₂ = bd (k ∘ j) (M ∘ j ℕ.+ n)
        a₃ = ≤-resp-≈ F (refl⟩∘⟨ ℕ.+-comm n (M ∘ j)) refl (r-anti n (M ∘ j))
        a₄ = <-resp-≈ (H.+-identityˡ _ _) refl (+-mono-< 1/[1+ n ] (r-pos n))
    in <-irrefl (<-≤-trans (≤-<-trans (≤-trans a₁ (≤-trans a₂ a₃)) a₄) le))
  (small arch (pos-ε p)))

private
  -- pointwise forms of the two differences
  pt₁ : ∀ {x : Γ ×ᶜ N ⇒ Carrier} (a b : Δ ⇒ Carrier) (G : Δ ⇒ Γ) (g′ : E ⇒ Δ) (m : E ⇒ N) →
        (((a ∘ π₁) - x ∘ (G ⁂ id)) - b ∘ π₁) ∘ ⟨ g′ , m ⟩ ≈ (a ∘ g′ - x ∘ ⟨ G ∘ g′ , m ⟩) - b ∘ g′
  pt₁ {E = E} {x = x} a b G g′ m =
    ∘-− _ (b ∘ π₁) _ ○ H.+-cong E (∘-− (a ∘ π₁) (x ∘ (G ⁂ id)) _ ○ H.+-cong E (pullʳ project₁)
                                     (H.-‿cong E (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ))))
                                  (H.-‿cong E (pullʳ project₁))

  pt₂ : ∀ {x : Γ ×ᶜ N ⇒ Carrier} (a b : Δ ⇒ Carrier) (G : Δ ⇒ Γ) (g′ : E ⇒ Δ) (m : E ⇒ N) →
        ((x ∘ (G ⁂ id) - a ∘ π₁) - b ∘ π₁) ∘ ⟨ g′ , m ⟩ ≈ (x ∘ ⟨ G ∘ g′ , m ⟩ - a ∘ g′) - b ∘ g′
  pt₂ {E = E} {x = x} a b G g′ m =
    ∘-− _ (b ∘ π₁) _ ○ H.+-cong E (∘-− (x ∘ (G ⁂ id)) (a ∘ π₁) _ ○ H.+-cong E
                                     (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl identityˡ)) (H.-‿cong E (pullʳ project₁)))
                                  (H.-‿cong E (pullʳ project₁))

cls-limit : ∀ {x : Γ ×ᶜ N ⇒ Carrier} (r : LinReg 1# x) (g : Δ ⇒ Γ) (n : Δ ⇒ N) →
            Within ℝᶜ (ιℝ ∘ 1/[1+ n ]) (ιℝ ∘ (x ∘ ⟨ g , n ⟩)) (cls x r ∘ g)
cls-limit {x = x} r g n = mkWithin (ℝ.mk≤ up) (ℝ.mk≤ lo)
  where
  u = x ∘ ⟨ g , n ⟩
  c = 1/[1+ n ]

  -- the regularity estimate at stage h ∘ g′
  module _ {D E} (h : D ⇒ _) (g′ : E ⇒ D) (m : E ⇒ N) where
    G′ = g ∘ (h ∘ g′)
    N′ = n ∘ (h ∘ g′)
    w = linreg r G′ N′ m
    eu : (u ∘ h) ∘ g′ ≈ x ∘ ⟨ G′ , N′ ⟩
    eu = assoc ○ assoc ○ (refl⟩∘⟨ ⟨⟩∘)
    ex : x ∘ ⟨ (g ∘ h) ∘ g′ , m ⟩ ≈ x ∘ ⟨ G′ , m ⟩
    ex = refl⟩∘⟨ ⟨⟩-cong₂ assoc refl
    ec : (c ∘ h) ∘ g′ ≈ 1/[1+ N′ ]
    ec = assoc ○ assoc
    e1 : (1# ∘ G′) · (1/[1+ N′ ] + 1/[1+ m ]) ≈ 1/[1+ N′ ] + 1/[1+ m ]
    e1 = H.*-congʳ E (∘-1 G′) ○ H.*-identityˡ E _

  up : ∀ {D} (h : D ⇒ _) → (ιℝ ∘ c) ∘ h <ℝ (addℝ ∘ ⟨ ιℝ ∘ u , negℝ ∘ (cls x r ∘ g) ⟩) ∘ h → IsInitial D
  up h p = pos-below (lt-elim (Rep-ι c) (Rep-+ (Rep-ι u) (Rep-neg (Rep-cls r g))) p) λ g′ m →
    ≤-resp-≈ F (⟺ (pt₁ (u ∘ h) (c ∘ h) (g ∘ h) g′ m
                   ○ H.+-cong _ (H.+-cong _ (eu h g′ m) (H.-‿cong _ (ex h g′ m))) (H.-‿cong _ (ec h g′ m))))
             refl
             (rearr (≤-resp-≈ F refl (e1 h g′ m) (Within.upper (w h g′ m))))

  lo : ∀ {D} (h : D ⇒ _) → (ιℝ ∘ c) ∘ h <ℝ (addℝ ∘ ⟨ cls x r ∘ g , negℝ ∘ (ιℝ ∘ u) ⟩) ∘ h → IsInitial D
  lo h p = pos-below (lt-elim (Rep-ι c) (Rep-+ (Rep-cls r g) (Rep-neg (Rep-ι u))) p) λ g′ m →
    ≤-resp-≈ F (⟺ (pt₂ (u ∘ h) (c ∘ h) (g ∘ h) g′ m
                   ○ H.+-cong _ (H.+-cong _ (ex h g′ m) (H.-‿cong _ (eu h g′ m))) (H.-‿cong _ (ec h g′ m))))
             refl
             (rearr (≤-resp-≈ F refl (e1 h g′ m) (Within.lower (w h g′ m))))
