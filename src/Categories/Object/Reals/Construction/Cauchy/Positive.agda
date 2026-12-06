{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- M8, part 2: positive sequences in an ordered field F.
--
-- z is positive (Pos z) when, locally, it is eventually bounded below
-- by some ε > 0: ε ≤ z (M + j) for all j. Positivity respects Null; it
-- is asymmetric (z and − z are not both positive); for linearly
-- regular sequences it is cotransitive, and a regular z for which
-- neither z nor − z is ever positive is Null. Products of positives are
-- positive, and a positive regular sequence has a regular inverse.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF

module Categories.Object.Reals.Construction.Cauchy.Positive
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  (F : OF.OrderedField regular extensive)
  where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; +-mono-<-≤; ≤⇒0≤-; 0≤-⇒≤; <⇒0<-; dense; 0<1′;
         inv-pos; neg-pos; neg-≤)
import Categories.Object.Reals.Specification regular extensive pnno as Spec
open Spec using (Within; mkWithin; IsArchimedean)
open import Categories.Object.Reals.Analysis.Within regular extensive pnno F
open import Categories.Object.Reals.Analysis.Estimates regular extensive F
open import Categories.Object.Reals.Analysis.Limits regular extensive pnno F
open import Categories.Object.Reals.Analysis.Bridge regular extensive pnno F using (r-anti; r≤2r)
open import Categories.Object.Reals.Construction.Cauchy.Sequences regular extensive pnno F
import Categories.Object.NaturalNumbers.Arithmetic cartesian pnno as ℕ
open ℕ using (N)
import Data.Real.Algebra.Solver.Ring as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open OF.OrderedField F
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Δ E : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  W : ∀ {Γ} (ε a b : Γ ⇒ Carrier) → Set _
  W = Within F

------------------------------------------------------------------------
-- Eventual lower bounds

-- From the index M on, z (at stage g) is at least ε > 0.
record PosAt {Γ E} (z : Γ ×ᶜ N ⇒ Carrier) (g : E ⇒ Γ) (ε : E ⇒ Carrier) (M : E ⇒ N) : Set (o ⊔ ℓ ⊔ e) where
  constructor mkPosAt
  field
    pos-ε : 0# < ε
    above : ∀ {D} (h : D ⇒ E) (j : D ⇒ N) → ε ∘ h ≤ z ∘ ⟨ g ∘ h , M ∘ h ℕ.+ j ⟩

open PosAt public

PosOn : (z : Γ ×ᶜ N ⇒ Carrier) (g : E ⇒ Γ) → Set (o ⊔ ℓ ⊔ e)
PosOn {E = E} z g = Σ[ ε ∈ E ⇒ Carrier ] Σ[ M ∈ E ⇒ N ] PosAt z g ε M

-- z is positive: locally, z has an eventual positive lower bound.
Pos : (z : Γ ×ᶜ N ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
Pos z = Locally (λ k → PosOn z k)

module _ {z : Γ ×ᶜ N ⇒ Carrier} {g : E ⇒ Γ} {ε : E ⇒ Carrier} {M : E ⇒ N} where

  posAt-at : PosAt z g ε M → (j : E ⇒ N) → ε ≤ z ∘ ⟨ g , M ℕ.+ j ⟩
  posAt-at p j = ≤-resp-≈ F identityʳ (refl⟩∘⟨ ⟨⟩-cong₂ identityʳ (ℕ.+-cong identityʳ refl)) (above p id j)

  posAt-stable : PosAt z g ε M → ∀ {E′} (k : E′ ⇒ E) → PosAt z (g ∘ k) (ε ∘ k) (M ∘ k)
  posAt-stable p k = mkPosAt (pos∘ k (pos-ε p)) λ h j →
    ≤-resp-≈ F sym-assoc (refl⟩∘⟨ ⟨⟩-cong₂ sym-assoc (ℕ.+-cong sym-assoc refl)) (above p (k ∘ h) j)

  posAt-shift : PosAt z g ε M → (i : E ⇒ N) → PosAt z g ε (M ℕ.+ i)
  posAt-shift p i = mkPosAt (pos-ε p) λ h j →
    ≤-resp-≈ F refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (⟺ (ℕ.+-assoc _ _ _) ○ ℕ.+-cong (⟺ (ℕ.∘-+ M i h)) refl))
      (above p h (i ∘ h ℕ.+ j))

  posAt-resp : ∀ {z′ g′ ε′ M′} → z ≈ z′ → g ≈ g′ → ε ≈ ε′ → M ≈ M′ → PosAt z g ε M → PosAt z′ g′ ε′ M′
  posAt-resp pz pg pε pM p = mkPosAt (<-resp-≈ refl pε (pos-ε p)) λ h j →
    ≤-resp-≈ F (pε ⟩∘⟨refl) (pz ⟩∘⟨ ⟨⟩-cong₂ (pg ⟩∘⟨refl) (ℕ.+-cong (pM ⟩∘⟨refl) refl)) (above p h j)

  posAt-mono : ∀ {δ} → 0# < δ → δ ≤ ε → PosAt z g ε M → PosAt z g δ M
  posAt-mono 0<δ le p = mkPosAt 0<δ λ h j → ≤-trans (≤-stable h le) (above p h j)

posOn-Stable : ∀ {z : Γ ×ᶜ N ⇒ Carrier} → Stable (PosOn z)
posOn-Stable j eq (ε , M , p) = ε ∘ j , M ∘ j , posAt-resp refl eq refl refl (posAt-stable p j)

-- moving a sequence along a stage
posAt-reindex : ∀ {z : Γ ×ᶜ N ⇒ Carrier} (h : Δ ⇒ Γ) {g : E ⇒ Δ} {ε M} →
                PosAt z (h ∘ g) ε M → PosAt (z ∘ (h ⁂ id)) g ε M
posAt-reindex {z = z} h p = mkPosAt (pos-ε p) λ k j →
  ≤-resp-≈ F refl (⟺ (pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ sym-assoc identityˡ))) (above p k j)

pos-reindex : ∀ {z : Γ ×ᶜ N ⇒ Carrier} (h : Δ ⇒ Γ) → Pos z → Pos (z ∘ (h ⁂ id))
pos-reindex h pz = mapᴸ (λ k (ε , M , p) → ε , M , posAt-reindex h p) (restrictᴸ posOn-Stable h pz)

pos-resp : ∀ {z z′ : Γ ×ᶜ N ⇒ Carrier} → z ≈ z′ → Pos z → Pos z′
pos-resp pz = mapᴸ (λ k (ε , M , p) → ε , M , posAt-resp pz refl refl refl p)

------------------------------------------------------------------------
-- Positivity respects Null

-- δ + η ≤ a and a − b ≤ η give δ ≤ b
lower-from′ : ∀ {δ η a b : Γ ⇒ Carrier} → δ + η ≤ a → a - b ≤ η → δ ≤ b
lower-from′ {Γ} {δ} {η} {a} {b} le u = 0≤-⇒≤ F (≤-resp-≈ F (H.+-identityʳ Γ 0#)
  (solve 4 (λ d e a b → (a :- (d :+ e)) :+ (e :- (a :- b)) := b :- d) refl δ η a b)
  (+-mono-≤ F (≤⇒0≤- F le) (≤⇒0≤- F u)))
  where open RS Γ

lower-from : ∀ {δ η a b : Γ ⇒ Carrier} → δ + η ≤ a → W η (a - b) 0# → δ ≤ b
lower-from {Γ} le w = lower-from′ le (≤-resp-≈ F (H.+-congˡ Γ neg-0 ○ H.+-identityʳ Γ _) refl (Within.upper w))

posAt-tail : ∀ {z z′ : Γ ×ᶜ N ⇒ Carrier} {g : E ⇒ Γ} {ε M} →
             PosAt z g ε M → Tail (z - z′) 0# g (ε · half) M → PosAt z′ g (ε · half) M
posAt-tail {z = z} {z′} {g} {ε} p t = mkPosAt (·-pos (pos-ε p) half-pos) λ {D} h j →
  let εh = (ε ∘ h) · half
      e : (ε · half) ∘ h ≈ εh
      e = ∘-· ε half h ○ H.*-congˡ D (half-∘ h)
  in ≤-resp-≈ F (⟺ e) refl
       (lower-from (≤-resp-≈ F (⟺ (halves (ε ∘ h))) refl (above p h j))
                   (within-resp e (∘-− z z′ _) (∘-0 _) (tail t h j)))

pos-resp-null : ∀ {z z′ : Γ ×ᶜ N ⇒ Carrier} → Null z z′ → Pos z → Pos z′
pos-resp-null {z = z} {z′} nz pz = pz >>=ᴸ λ k (ε , M , p) →
  mapᴸ (λ k′ (M′ , t) →
         let p′ = posAt-shift (posAt-stable p k′) M′
             t′ = tail-resp refl (∘-· ε half k′ ○ H.*-congˡ _ (half-∘ k′)) (ℕ.+-comm M′ (M ∘ k′))
                    (tail-shift t (M ∘ k′))
         in (ε ∘ k′) · half , M ∘ k′ ℕ.+ M′ , posAt-tail p′ t′)
       (nz k (ε · half) (·-pos (pos-ε p) half-pos))

------------------------------------------------------------------------
-- Asymmetry

posAt-asym : ∀ {z : Γ ×ᶜ N ⇒ Carrier} {g : E ⇒ Γ} {ε ε′ M M′} →
             PosAt z g ε M → PosAt (- z) g ε′ M′ → IsInitial E
posAt-asym {E = E} {z = z} {g} {ε} {ε′} {M} {M′} p q =
  <-irrefl (<-resp-≈ (H.+-identityʳ E 0#) refl (<-≤-trans (+-mono-<-≤ F (pos-ε p) (<⇒≤ (pos-ε q))) le))
  where
  i = M ℕ.+ M′
  a = z ∘ ⟨ g , i ⟩
  le : ε + ε′ ≤ 0#
  le = ≤-resp-≈ F refl (H.+-congˡ E (∘-- z _) ○ H.-‿inverseʳ E a)
         (+-mono-≤ F (posAt-at p M′)
                     (≤-resp-≈ F refl (refl⟩∘⟨ ⟨⟩-cong₂ refl (ℕ.+-comm M′ M)) (posAt-at q M)))

pos-asym : ∀ {z : Γ ×ᶜ N ⇒ Carrier} → Pos z → Pos (- z) → IsInitial Γ
pos-asym {z = z} pz pn = runᴸ initial-descends
  (pz >>=ᴸ λ k (ε , M , p) →
     mapᴸ {Q = λ {D} _ → IsInitial D} (λ j (ε′ , M′ , q) → posAt-asym (posAt-stable p j) q)
          (restrictᴸ posOn-Stable k pn))

------------------------------------------------------------------------
-- Positivity from a single point of a regular sequence

r2-cong : ∀ {n n′ : Γ ⇒ N} → n ≈ n′ → 2/[1+ n ] ≈ 2/[1+ n′ ]
r2-cong {Γ} p = H.+-cong Γ (refl⟩∘⟨ p) (refl⟩∘⟨ p)

r2-nonneg : ∀ (n : Γ ⇒ N) → 0# ≤ 2/[1+ n ]
r2-nonneg {Γ} n = ≤-resp-≈ F (H.+-identityʳ Γ 0#) refl (+-mono-≤ F (r-nonneg n) (r-nonneg n))

≤-+ʳ : ∀ {A B : Γ ⇒ Carrier} → 0# ≤ B → A ≤ A + B
≤-+ʳ {Γ} {A} 0≤B = ≤-resp-≈ F (H.+-identityʳ Γ A) refl (+-monoˡ-≤ F A 0≤B)

≤-+ˡ : ∀ {A B : Γ ⇒ Carrier} → 0# ≤ A → B ≤ A + B
≤-+ˡ {Γ} {B = B} 0≤A = ≤-resp-≈ F (H.+-identityˡ Γ B) refl (+-monoʳ-≤ F B 0≤A)

twice-∘ : ∀ {a b : Γ ⇒ Carrier} → a + a ≈ b → (h : Δ ⇒ Γ) → a ∘ h + a ∘ h ≈ b ∘ h
twice-∘ {a = a} eq h = ⟺ (∘-+ a a h) ○ (eq ⟩∘⟨refl)

bnd-∘ : ∀ {S : Γ ⇒ Carrier} (g : E ⇒ Γ) (n : E ⇒ N) {δ : E ⇒ Carrier} → (S ∘ g) · 2/[1+ n ] ≤ δ →
        ∀ {D} (h : D ⇒ E) → (S ∘ (g ∘ h)) · 2/[1+ n ∘ h ] ≤ δ ∘ h
bnd-∘ g n le {D} h = ≤-resp-≈ F (∘-· _ _ h ○ H.*-cong D assoc (r2-∘ n h)) refl (≤-stable h le)

-- z n ≥ S·2/(n+1) + α makes z eventually ≥ α
pos-intro : ∀ {S : Γ ⇒ Carrier} {z : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ S → LinReg S z →
            ∀ {E} (g : E ⇒ Γ) (n : E ⇒ N) {α : E ⇒ Carrier} → 0# < α →
            (S ∘ g) · 2/[1+ n ] + α ≤ z ∘ ⟨ g , n ⟩ → PosAt z g α n
pos-intro {S = S} {z} 0≤S r g n {α} 0<α le = mkPosAt 0<α λ {D} h j →
  let G = g ∘ h
      m = n ∘ h
      C≤D : (S ∘ G) · (1/[1+ m ] + 1/[1+ m ℕ.+ j ]) ≤ (S ∘ G) · 2/[1+ m ]
      C≤D = ·-monoˡ-≤ (nonneg∘ G 0≤S) (+-monoˡ-≤ F 1/[1+ m ] (r-anti m j))
      le′ : α ∘ h + (S ∘ G) · 2/[1+ m ] ≤ z ∘ ⟨ G , m ⟩
      le′ = ≤-resp-≈ F (∘-+ _ _ h ○ H.+-comm D _ _ ○ H.+-congˡ D (∘-· _ _ h ○ H.*-cong D assoc (r2-∘ n h)))
                       (pt-∘ z g n h) (≤-stable h le)
  in lower-from′ le′ (≤-trans (Within.upper (linreg r G m (m ℕ.+ j))) C≤D)

-- z n ≥ 2δ with S·2/(n+1) ≤ δ makes z eventually ≥ δ
posAt-pt : ∀ {S : Γ ⇒ Carrier} {z : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ S → LinReg S z →
           ∀ {E} (g : E ⇒ Γ) (n : E ⇒ N) {δ : E ⇒ Carrier} → 0# < δ →
           (S ∘ g) · 2/[1+ n ] ≤ δ → δ + δ ≤ z ∘ ⟨ g , n ⟩ → PosAt z g δ n
posAt-pt 0≤S r g n {δ} 0<δ le le₂ = pos-intro 0≤S r g n 0<δ (≤-trans (+-monoʳ-≤ F δ le) le₂)

-- ε ≤ a + b and a < c + q, with ε = 2c and c = 2q, give q ≤ b
split-pt : ∀ {ε a b c q : Γ ⇒ Carrier} → ε ≤ a + b → a < c + q → c + c ≈ ε → q + q ≈ c → q ≤ b
split-pt {Γ} {ε} {a} {b} {c} {q} le lt ec eq =
  0≤-⇒≤ F (≤-resp-≈ F z≈ ident (+-mono-≤ F (+-mono-≤ F n₁ n₂) ≤-refl))
  where
  open RS Γ
  n₁ : 0# ≤ (a + b) - (c + c)
  n₁ = ≤⇒0≤- F (≤-resp-≈ F (⟺ ec) refl le)
  n₂ : 0# ≤ (c + q) - a
  n₂ = <⇒≤ (<⇒0<- F lt)
  z≈ : (0# + 0#) + (c - (q + q)) ≈ 0#
  z≈ = H.+-cong Γ (H.+-identityʳ Γ 0#) (H.+-congˡ Γ (H.-‿cong Γ eq) ○ H.-‿inverseʳ Γ c) ○ H.+-identityʳ Γ 0#
  ident : ((a + b) - (c + c) + ((c + q) - a)) + (c - (q + q)) ≈ b - q
  ident = solve 4 (λ a b c q → ((a :+ b) :- (c :+ c) :+ ((c :+ q) :- a)) :+ (c :- (q :+ q)) := b :- q) refl a b c q

------------------------------------------------------------------------
-- Not positive

NotPos : (z : Γ ×ᶜ N ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
NotPos {Γ} z = ∀ {Δ} (g : Δ ⇒ Γ) → PosOn z g → IsInitial Δ

plus-minus : ∀ (b z : Γ ⇒ Carrier) → b + (z - b) ≈ z
plus-minus {Γ} b z = solve 2 (λ b z → b :+ (z :- b) := z) refl b z
  where open RS Γ

-- a regular z that is never positive is below S·2/(n+1)
notpos-≤ : ∀ {S : Γ ⇒ Carrier} {z : Γ ×ᶜ N ⇒ Carrier} → 0# ≤ S → LinReg S z → NotPos z →
           ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → z ∘ ⟨ g , n ⟩ ≤ (S ∘ g) · 2/[1+ n ]
notpos-≤ {S = S} {z} 0≤S r np g n = mk≤ λ {D} h lt →
  let G = g ∘ h
      m = n ∘ h
      B = (S ∘ G) · 2/[1+ m ]
      Z = z ∘ ⟨ G , m ⟩
      lt′ : B < Z
      lt′ = <-resp-≈ (∘-· _ _ h ○ H.*-cong D assoc (r2-∘ n h)) (pt-∘ z g n h) lt
  in np G (Z - B , m , pos-intro 0≤S r G m (<⇒0<- F lt′) (≤-resp-≈ F (⟺ (plus-minus B Z)) refl ≤-refl))

------------------------------------------------------------------------
-- Constants and products

posAt-const : ∀ {c : Γ ⇒ Carrier} (g : E ⇒ Γ) (M : E ⇒ N) → 0# < c → PosAt (c ∘ π₁) g (c ∘ g) M
posAt-const {c = c} g M 0<c = mkPosAt (pos∘ g 0<c) λ h j → ≤-resp-≈ F refl (assoc ○ ⟺ (pullʳ project₁)) ≤-refl

pos-const : ∀ {c : Γ ⇒ Carrier} → 0# < c → Pos (c ∘ π₁)
pos-const {c = c} 0<c = pureᴸ (c ∘ id , ℕ.zero , posAt-const id ℕ.zero 0<c)

·-mono-nonneg : ∀ {a a′ b b′ : Γ ⇒ Carrier} → 0# ≤ a → 0# ≤ b → a ≤ a′ → b ≤ b′ → a · b ≤ a′ · b′
·-mono-nonneg 0≤a 0≤b p q = ≤-trans (·-monoʳ-≤ 0≤b p) (·-monoˡ-≤ (≤-trans 0≤a p) q)

posAt-· : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} {g : E ⇒ Γ} {ε ε′ M} →
          PosAt x g ε M → PosAt y g ε′ M → PosAt (x · y) g (ε · ε′) M
posAt-· {x = x} {y} {ε = ε} {ε′} p q = mkPosAt (·-pos (pos-ε p) (pos-ε q)) λ h j →
  ≤-resp-≈ F (⟺ (∘-· ε ε′ h)) (⟺ (∘-· x y _))
    (·-mono-nonneg (<⇒≤ (pos∘ h (pos-ε p))) (<⇒≤ (pos∘ h (pos-ε q))) (above p h j) (above q h j))

pos-· : ∀ {x y : Γ ×ᶜ N ⇒ Carrier} → Pos x → Pos y → Pos (x · y)
pos-· px py = px >>=ᴸ λ k (ε , M , p) →
  mapᴸ (λ j (ε′ , M′ , q) →
          (ε ∘ j) · ε′ , M ∘ j ℕ.+ M′ ,
          posAt-· (posAt-shift (posAt-stable p j) M′)
                  (posAt-resp refl refl refl (ℕ.+-comm M′ (M ∘ j)) (posAt-shift q (M ∘ j))))
       (restrictᴸ posOn-Stable k py)

------------------------------------------------------------------------
-- With the Archimedean property

-- a binary split of positivity
Split : (u v : Γ ×ᶜ N ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
Split u v = Locally (λ k → Σ[ b ∈ BinaryCover _ ] (PosOn u (k ∘ e₁ b) × PosOn v (k ∘ e₂ b)))

module _ (arch : IsArchimedean F) where

  -- cotransitivity: if u + v is positive, then locally u or v is
  pos-split : ∀ {A B : Γ ⇒ Carrier} {u v : Γ ×ᶜ N ⇒ Carrier} → 0# < A → 0# < B →
              LinReg A u → LinReg B v → Pos (u + v) → Split u v
  pos-split {Γ} {A} {B} {u} {v} 0<A 0<B ru rv puv = puv >>=ᴸ λ k (ε , M , p) →
    mapᴸ (λ k′ (n₀ , s) → step k k′ ε M p n₀ s)
         (index arch (pos∘ k 0<AB) (·-pos (·-pos (·-pos (pos-ε p) half-pos) half-pos) half-pos))
    where
    0<AB : 0# < A + B
    0<AB = <-resp-≈ (H.+-identityʳ Γ 0#) refl (+-mono-<-≤ F 0<A (<⇒≤ 0<B))

    step : ∀ {E E′} (k : E ⇒ Γ) (k′ : E′ ⇒ E) (ε : E ⇒ Carrier) (M : E ⇒ N) → PosAt (u + v) k ε M →
           (n₀ : E′ ⇒ N) → (((A + B) ∘ k) ∘ k′) · 2/[1+ n₀ ] ≤ (((ε · half) · half) · half) ∘ k′ →
           Σ[ b ∈ BinaryCover E′ ] (PosOn u ((k ∘ k′) ∘ e₁ b) × PosOn v ((k ∘ k′) ∘ e₂ b))
    step {E} {E′} k k′ ε M p n₀ s = b , bu , bv
      where
      G = k ∘ k′
      n = M ∘ k′ ℕ.+ n₀
      c = (ε · half) ∘ k′
      q = ((ε · half) · half) ∘ k′
      η₈ = (((ε · half) · half) · half) ∘ k′
      ec : c + c ≈ ε ∘ k′
      ec = twice-∘ (halves ε) k′
      eq : q + q ≈ c
      eq = twice-∘ (halves (ε · half)) k′
      eη₈ : η₈ + η₈ ≈ q
      eη₈ = twice-∘ (halves ((ε · half) · half)) k′
      0<c : 0# < c
      0<c = pos∘ k′ (·-pos (pos-ε p) half-pos)
      0<η₈ : 0# < η₈
      0<η₈ = pos∘ k′ (·-pos (·-pos (·-pos (pos-ε p) half-pos) half-pos) half-pos)
      a = u ∘ ⟨ G , n ⟩
      b′ = v ∘ ⟨ G , n ⟩
      sum : ε ∘ k′ ≤ a + b′
      sum = ≤-resp-≈ F refl (∘-+ u v _) (posAt-at (posAt-stable p k′) n₀)
      rn : 2/[1+ n ] ≤ 2/[1+ n₀ ]
      rn = ≤-resp-≈ F (r2-cong (ℕ.+-comm n₀ (M ∘ k′))) refl (r2-anti n₀ (M ∘ k′))
      sAB : ((A + B) ∘ G) · 2/[1+ n₀ ] ≤ η₈
      sAB = ≤-resp-≈ F (H.*-congʳ E′ assoc) refl s
      shrink : ∀ {P : Γ ⇒ Carrier} → 0# ≤ P → P ≤ A + B → (P ∘ G) · 2/[1+ n ] ≤ η₈
      shrink 0≤P P≤ = ≤-trans (·-monoˡ-≤ (nonneg∘ G 0≤P) rn)
                        (≤-trans (·-monoʳ-≤ (r2-nonneg n₀) (≤-stable G P≤)) sAB)
      lt : q < c + q
      lt = <-resp-≈ (H.+-identityˡ E′ q) refl (+-mono-<-≤ F 0<c ≤-refl)
      cot = <-cotrans lt a
      b = proj₁ cot
      bu : PosOn u (G ∘ e₁ b)
      bu = η₈ ∘ e₁ b , n ∘ e₁ b ,
           posAt-pt (<⇒≤ 0<A) ru (G ∘ e₁ b) (n ∘ e₁ b) (pos∘ (e₁ b) 0<η₈)
             (bnd-∘ G n (shrink {A} (<⇒≤ 0<A) (≤-+ʳ (<⇒≤ 0<B))) (e₁ b))
             (≤-resp-≈ F (⟺ (twice-∘ eη₈ (e₁ b))) (pt-∘ u G n (e₁ b)) (<⇒≤ (proj₁ (proj₂ cot))))
      bv : PosOn v (G ∘ e₂ b)
      bv = η₈ ∘ e₂ b , n ∘ e₂ b ,
           posAt-pt (<⇒≤ 0<B) rv (G ∘ e₂ b) (n ∘ e₂ b) (pos∘ (e₂ b) 0<η₈)
             (bnd-∘ G n (shrink {B} (<⇒≤ 0<B) (≤-+ˡ (<⇒≤ 0<A))) (e₂ b))
             (≤-resp-≈ F (⟺ (twice-∘ eη₈ (e₂ b))) (pt-∘ v G n (e₂ b))
               (split-pt (≤-resp-≈ F refl (∘-+ a b′ (e₂ b)) (≤-stable (e₂ b) sum))
                         (<-resp-≈ refl (∘-+ c q (e₂ b)) (proj₂ (proj₂ cot)))
                         (twice-∘ ec (e₂ b)) (twice-∘ eq (e₂ b))))

  -- a regular z with neither z nor − z ever positive converges to 0
  notpos-null : ∀ {S : Γ ⇒ Carrier} {z : Γ ×ᶜ N ⇒ Carrier} → 0# < S → LinReg S z →
                NotPos z → NotPos (- z) → Converges z 0#
  notpos-null {Γ} {S} {z} 0<S r np nn = dominated arch S 0<S λ {Δ} g n j →
    let i = n ℕ.+ j
        Z = z ∘ ⟨ g , i ⟩
        le : (S ∘ g) · 2/[1+ i ] ≤ (S ∘ g) · 2/[1+ n ]
        le = ·-monoˡ-≤ (nonneg∘ g (<⇒≤ 0<S)) (r2-anti n j)
        up : Z ≤ (S ∘ g) · 2/[1+ n ]
        up = ≤-trans (notpos-≤ (<⇒≤ 0<S) r np g i) le
        lo : - Z ≤ (S ∘ g) · 2/[1+ n ]
        lo = ≤-trans (≤-resp-≈ F (∘-- z _) refl (notpos-≤ (<⇒≤ 0<S) (linreg-neg r) nn g i)) le
    in mkWithin (≤-resp-≈ F (⟺ (H.+-congˡ Δ neg-0 ○ H.+-identityʳ Δ Z)) refl up)
                (≤-resp-≈ F (⟺ (H.+-identityˡ Δ (- Z))) refl lo)

------------------------------------------------------------------------
-- Inverses

-- h ≤ X·Y, Y ≤ B and B·c = 1 give h·c ≤ X
inv-lower : ∀ {X Y B c h : Γ ⇒ Carrier} → 0# ≤ X → 0# ≤ c → B · c ≈ 1# → Y ≤ B → h ≤ X · Y → h · c ≤ X
inv-lower {Γ} {X} {Y} {B} {c} {h} 0≤X 0≤c Bc Y≤B le =
  ≤-trans (·-monoʳ-≤ 0≤c (≤-trans le (·-monoˡ-≤ 0≤X Y≤B)))
          (≤-resp-≈ F (⟺ (H.*-assoc Γ X B c ○ H.*-congˡ Γ Bc ○ H.*-identityʳ Γ X)) refl ≤-refl)

neg-neg : ∀ (a b : Γ ⇒ Carrier) → (- a) · (- b) ≈ a · b
neg-neg {Γ} a b = solve 2 (λ a b → (:- a) :* (:- b) := a :* b) refl a b
  where open RS Γ

half+half : ∀ {X} → half + half ≈ 1# {X}
half+half {X} = ⟺ (H.distribʳ X half 1# 1# ○ H.+-cong X (H.*-identityˡ X half) (H.*-identityˡ X half)) ○ two-half

-- A regular x, eventually ≥ ε > 0 from M on (at stage g): its tail from
-- M has a regular inverse, with constant K/ε².
module _ {K : Γ ⇒ Carrier} {x : Γ ×ᶜ N ⇒ Carrier} (0≤K : 0# ≤ K) (r : LinReg K x)
         {g : E ⇒ Γ} {ε : E ⇒ Carrier} {M : E ⇒ N} (p : PosAt x g ε M) where

  tailseq : E ×ᶜ N ⇒ Carrier
  tailseq = reindex (x ∘ (g ⁂ id)) (M ∘ π₁)

  tailseq-linreg : LinReg (K ∘ g) tailseq
  tailseq-linreg = linreg-reindex (M ∘ π₁) (nonneg∘ g 0≤K) (linreg-stable g r)

  private
    ts-ε : ε ∘ π₁ ≤ tailseq
    ts-ε = ≤-resp-≈ F refl (⟺ (assoc ○ (refl⟩∘⟨ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl (identityˡ ○ ℕ.+-comm π₂ (M ∘ π₁))))))
             (above p π₁ π₂)

    0<ts : 0# < tailseq
    0<ts = <-≤-trans (pos∘ π₁ (pos-ε p)) ts-ε

    w-inv = inverse (#-inr 0<ts)
    ε-inv = inverse (#-inr (pos-ε p))

    ε⁻¹ : E ⇒ Carrier
    ε⁻¹ = proj₁ ε-inv

    0≤ε⁻¹ : 0# ≤ ε⁻¹
    0≤ε⁻¹ = <⇒≤ (inv-pos F (pos-ε p) (proj₂ ε-inv))

  inv-seq : E ×ᶜ N ⇒ Carrier
  inv-seq = proj₁ w-inv

  inv-eq : tailseq · inv-seq ≈ 1#
  inv-eq = proj₂ w-inv

  inv-K : E ⇒ Carrier
  inv-K = (ε⁻¹ · ε⁻¹) · (K ∘ g)

  inv-K-nonneg : 0# ≤ inv-K
  inv-K-nonneg = 0≤-· (0≤-· 0≤ε⁻¹ 0≤ε⁻¹) (nonneg∘ g 0≤K)

  private
    pt : ∀ {D} (h : D ⇒ E) (n : D ⇒ N) → (tailseq ∘ ⟨ h , n ⟩) · (inv-seq ∘ ⟨ h , n ⟩) ≈ 1#
    pt h n = ⟺ (∘-· tailseq inv-seq _) ○ (inv-eq ⟩∘⟨refl) ○ ∘-1 _

    inv-bound : ∀ {D} (h : D ⇒ E) (n : D ⇒ N) → W (ε⁻¹ ∘ h) (inv-seq ∘ ⟨ h , n ⟩) 0#
    inv-bound {D} h n = mkWithin
        (≤-resp-≈ F (⟺ (H.+-congˡ D neg-0 ○ H.+-identityʳ D V)) refl V≤)
        (≤-trans (≤-resp-≈ F (⟺ (H.+-identityˡ D (- V))) neg-0 (neg-≤ F 0≤V)) 0≤e)
      where
      open RS D
      U = tailseq ∘ ⟨ h , n ⟩
      V = inv-seq ∘ ⟨ h , n ⟩
      eh = ε⁻¹ ∘ h
      0≤e : 0# ≤ eh
      0≤e = nonneg∘ h 0≤ε⁻¹
      εU : ε ∘ h ≤ U
      εU = ≤-resp-≈ F (pullʳ project₁) refl (≤-stable ⟨ h , n ⟩ ts-ε)
      0≤V : 0# ≤ V
      0≤V = <⇒≤ (inv-pos F (<-≤-trans (pos∘ h (pos-ε p)) εU) (pt h n))
      εe : (ε ∘ h) · eh ≈ 1#
      εe = ⟺ (∘-· ε ε⁻¹ h) ○ (proj₂ ε-inv ⟩∘⟨refl) ○ ∘-1 h
      eqL : ((ε ∘ h) · V) · eh ≈ V
      eqL = solve 3 (λ a v b → (a :* v) :* b := (a :* b) :* v) refl (ε ∘ h) V eh
          ○ H.*-congʳ D εe ○ H.*-identityˡ D V
      eqR : (U · V) · eh ≈ eh
      eqR = H.*-congʳ D (pt h n) ○ H.*-identityˡ D eh
      V≤ : V ≤ eh
      V≤ = ≤-resp-≈ F eqL eqR (·-monoʳ-≤ 0≤e (·-monoʳ-≤ 0≤V εU))

  inv-linreg : LinReg inv-K inv-seq
  inv-linreg = mkLinReg go
    where
    go : ∀ {D} (h : D ⇒ E) (m n : D ⇒ N) →
         W ((inv-K ∘ h) · (1/[1+ m ] + 1/[1+ n ])) (inv-seq ∘ ⟨ h , m ⟩) (inv-seq ∘ ⟨ h , n ⟩)
    go {D} h m n = from within-0 (within-resp eK eV refl w₃)
      where
      open RS D
      Um = tailseq ∘ ⟨ h , m ⟩
      Un = tailseq ∘ ⟨ h , n ⟩
      Vm = inv-seq ∘ ⟨ h , m ⟩
      Vn = inv-seq ∘ ⟨ h , n ⟩
      eh = ε⁻¹ ∘ h
      kh = (K ∘ g) ∘ h
      w₁ : W (kh · (1/[1+ n ] + 1/[1+ m ])) (Un - Um) 0#
      w₁ = to within-0 (linreg tailseq-linreg h n m)
      w₃ = bound-· w₁ (bound-· (inv-bound h n) (inv-bound h m))
      eK : (eh · eh) · (kh · (1/[1+ n ] + 1/[1+ m ])) ≈ (inv-K ∘ h) · (1/[1+ m ] + 1/[1+ n ])
      eK = solve 4 (λ a k rm rn → (a :* a) :* (k :* (rn :+ rm)) := ((a :* a) :* k) :* (rm :+ rn))
                 refl eh kh 1/[1+ m ] 1/[1+ n ]
         ○ ⟺ (H.*-congʳ D (∘-· _ _ h ○ H.*-congʳ D (∘-· ε⁻¹ ε⁻¹ h)))
      eV : (Vm · Vn) · (Un - Um) ≈ Vm - Vn
      eV = solve 4 (λ vm vn um un → (vm :* vn) :* (un :- um) := vm :* (un :* vn) :- vn :* (um :* vm))
                 refl Vm Vn Um Un
         ○ H.+-cong D (H.*-congˡ D (pt h n) ○ H.*-identityʳ D Vm)
                      (H.-‿cong D (H.*-congˡ D (pt h m) ○ H.*-identityʳ D Vn))

module _ (arch : IsArchimedean F) where

  -- an invertible regular x is, locally, negative or positive
  inv-split : ∀ {Kx Ky : Γ ⇒ Carrier} {x y : Γ ×ᶜ N ⇒ Carrier} → 0# < Kx → 0# ≤ Ky →
              LinReg Kx x → LinReg Ky y → Converges (x · y) 1# → Split (- x) x
  inv-split {Γ} {Kx} {Ky} {x} {y} 0<Kx 0≤Ky rx ry cxy =
    cxy id half half-pos >>=ᴸ λ k (M , t) →
    mapᴸ (λ k′ (n₀ , s) → step k k′ M t n₀ s) (index arch (pos∘ k 0<Kx) (pos∘ k 0<d₀))
    where
    B = bound Ky y
    0<B : 0# < B
    0<B = bound-pos {x = y} 0≤Ky
    B-inv = inverse (#-inr 0<B)
    c = proj₁ B-inv
    0<c : 0# < c
    0<c = inv-pos F 0<B (proj₂ B-inv)
    q = half · c
    d₀ = q · half
    0<d₀ : 0# < d₀
    0<d₀ = ·-pos (·-pos half-pos 0<c) half-pos

    step : ∀ {E E′} (k : E ⇒ Γ) (k′ : E′ ⇒ E) (M : E ⇒ N) → Tail (x · y) 1# (id ∘ k) (half ∘ k) M →
           (n₀ : E′ ⇒ N) → ((Kx ∘ k) ∘ k′) · 2/[1+ n₀ ] ≤ (d₀ ∘ k) ∘ k′ →
           Σ[ b ∈ BinaryCover E′ ] (PosOn (- x) ((k ∘ k′) ∘ e₁ b) × PosOn x ((k ∘ k′) ∘ e₂ b))
    step {E} {E′} k k′ M t n₀ s = b , neg-branch , pos-branch
      where
      G = k ∘ k′
      n = M ∘ k′ ℕ.+ n₀
      X = x ∘ ⟨ G , n ⟩
      Y = y ∘ ⟨ G , n ⟩
      wXY : W half (X · Y) 1#
      wXY = within-resp ((half-∘ k ⟩∘⟨refl) ○ half-∘ k′)
                        ((refl⟩∘⟨ ⟨⟩-cong₂ (identityˡ ⟩∘⟨refl) refl) ○ ∘-· x y _) (∘-1 _)
                        (tail-at (tail-stable t k′) n₀)
      hXY : half ≤ X · Y
      hXY = lower-from′ (≤-resp-≈ F refl half+half ≤-refl) (Within.lower wXY)
      0<XY : 0# < X · Y
      0<XY = <-≤-trans half-pos hXY
      XY-inv = inverse (#-inr 0<XY)
      X#0 : X # 0#
      X#0 = invertible⇒# {y = Y · proj₁ XY-inv} (⟺ (H.*-assoc E′ X Y _) ○ proj₂ XY-inv)
      split = to #⇔ X#0
      b = proj₁ split
      rn : 2/[1+ n ] ≤ 2/[1+ n₀ ]
      rn = ≤-resp-≈ F (r2-cong (ℕ.+-comm n₀ (M ∘ k′))) refl (r2-anti n₀ (M ∘ k′))
      sKx : (Kx ∘ G) · 2/[1+ n ] ≤ d₀ ∘ G
      sKx = ≤-trans (·-monoˡ-≤ (nonneg∘ G (<⇒≤ 0<Kx)) rn) (≤-resp-≈ F (H.*-congʳ E′ assoc) assoc s)

      module At {D} (h : D ⇒ E′) where
        Gh = G ∘ h
        nh = n ∘ h
        yb : W (B ∘ Gh) (y ∘ ⟨ Gh , nh ⟩) 0#
        yb = linreg-bound 0≤Ky ry Gh nh
        Bc : (B ∘ Gh) · (c ∘ Gh) ≈ 1#
        Bc = ⟺ (∘-· B c Gh) ○ (proj₂ B-inv ⟩∘⟨refl) ○ ∘-1 Gh
        qh : (d₀ ∘ G) ∘ h + (d₀ ∘ G) ∘ h ≈ half · (c ∘ Gh)
        qh = twice-∘ (twice-∘ (halves q) G) h ○ (∘-· half c G ⟩∘⟨refl) ○ ∘-· _ _ h
           ○ H.*-cong D ((half-∘ G ⟩∘⟨refl) ○ half-∘ h) assoc
        hXYh : half ≤ (X ∘ h) · (Y ∘ h)
        hXYh = ≤-resp-≈ F (half-∘ h) (∘-· X Y h) (≤-stable h hXY)
        0<d : 0# < (d₀ ∘ G) ∘ h
        0<d = pos∘ h (pos∘ G 0<d₀)
        bnd = bnd-∘ G n sKx h
        0≤c : 0# ≤ c ∘ Gh
        0≤c = nonneg∘ Gh (<⇒≤ 0<c)

      neg-branch : PosOn (- x) (G ∘ e₁ b)
      neg-branch = (d₀ ∘ G) ∘ e₁ b , n ∘ e₁ b ,
        posAt-pt (<⇒≤ 0<Kx) (linreg-neg rx) Gh nh 0<d bnd
          (≤-resp-≈ F (⟺ qh) eNX (inv-lower 0≤NX 0≤c Bc NY≤ (≤-resp-≈ F refl (⟺ (neg-neg (X ∘ e₁ b) (Y ∘ e₁ b))) hXYh)))
        where
        open At (e₁ b)
        0≤NX : 0# ≤ - (X ∘ e₁ b)
        0≤NX = <⇒≤ (neg-pos F (<-resp-≈ refl (∘-0 _) (proj₁ (proj₂ split))))
        NY≤ : - (Y ∘ e₁ b) ≤ B ∘ Gh
        NY≤ = ≤-resp-≈ F (H.+-identityˡ _ _ ○ H.-‿cong _ (⟺ (pt-∘ y G n (e₁ b)))) refl (Within.lower yb)
        eNX : - (X ∘ e₁ b) ≈ (- x) ∘ ⟨ Gh , nh ⟩
        eNX = H.-‿cong _ (pt-∘ x G n (e₁ b)) ○ ⟺ (∘-- x _)

      pos-branch : PosOn x (G ∘ e₂ b)
      pos-branch = (d₀ ∘ G) ∘ e₂ b , n ∘ e₂ b ,
        posAt-pt (<⇒≤ 0<Kx) rx Gh nh 0<d bnd
          (≤-resp-≈ F (⟺ qh) (pt-∘ x G n (e₂ b)) (inv-lower 0≤X 0≤c Bc Y≤ hXYh))
        where
        open At (e₂ b)
        0≤X : 0# ≤ X ∘ e₂ b
        0≤X = <⇒≤ (<-resp-≈ (∘-0 _) refl (proj₂ (proj₂ split)))
        Y≤ : Y ∘ e₂ b ≤ B ∘ Gh
        Y≤ = ≤-resp-≈ F (H.+-congˡ _ neg-0 ○ H.+-identityʳ _ _ ○ ⟺ (pt-∘ y G n (e₂ b))) refl (Within.upper yb)
