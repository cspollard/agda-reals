{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The internal logic of Setoids: a sanity check of the M2 layer.
--
-- Setoids is regular and extensive (agda-categories), and Heyting. A
-- subobject is a setoid embedding, and the logical operations agree
-- with the pointwise ones: x ∈ φ ∨ ψ iff x ∈ φ or x ∈ ψ, and so on.
-- Forcing at a : Γ ⇒ X means every a γ lies in φ.
--
-- The pointwise characterisations are read off the forcing clauses at
-- global elements pt X x : ⋆ ⇒ X. For ∨ and ∃ this needs a point of a
-- cover, i.e. that regular epis of setoids are surjective; that is
-- local character (⊩-local′) applied to the image subsetoid.
------------------------------------------------------------------------

open import Level using (Level)

module Categories.Internal.Instance.Setoids (ℓ : Level) where

open import Data.Empty using (⊥; ⊥-elim)
import Data.Empty.Polymorphic as P⊥
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic using (⊤; tt)
open import Function.Base using (case_of_)
open import Function.Bundles using (Func; _⟨$⟩_; _⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Category.Instance.Properties.Setoids.Exact using (Setoids-Regular; Surjective⇒RegularEpi)
open import Categories.Category.Instance.Properties.Setoids.Extensive using (Setoids-Extensive)
open import Categories.Morphism.Regular (Setoids ℓ ℓ) using (RegularEpi)
open import Categories.Object.Initial (Setoids ℓ ℓ) using (IsInitial)

𝒮 : Category _ _ _
𝒮 = Setoids ℓ ℓ

open import Categories.Internal.Logic (Setoids-Regular ℓ) (Setoids-Extensive ℓ)

open Category 𝒮 using (Obj; _⇒_; _∘_; id)
open Setoid using (Carrier; refl; sym; trans)
open Func using (cong)
open Equivalence using (to; from)

private
  variable
    Γ X Y : Obj

------------------------------------------------------------------------
-- Points

-- The one-point setoid, and global elements.
⋆ : Obj
⋆ = record { Carrier = ⊤ ; _≈_ = λ _ _ → ⊤ ; isEquivalence = _ }

pt : (X : Obj) → Carrier X → ⋆ ⇒ X
pt X x = record { to = λ _ → x ; cong = λ _ → refl X }

-- The empty setoid, to refute an initial stage that has a point.
∅ : Obj
∅ = record { Carrier = P⊥.⊥ ; _≈_ = λ _ _ → ⊤ ; isEquivalence = _ }

------------------------------------------------------------------------
-- Membership

infix 4 _∈_

-- A record rather than a Σ, so that x ∈ φ determines X (Sub X unfolds).
record _∈_ {X : Obj} (x : Carrier X) (φ : Sub X) : Set ℓ where
  constructor mk∈
  field
    elem : Carrier (domₛ φ)
    is   : Setoid._≈_ X (ιₛ φ ⟨$⟩ elem) x

-- Forcing is pointwise membership.
⊩⇔∈ : ∀ {a : Γ ⇒ X} {φ : Sub X} → a ⊩ φ ⇔ (∀ γ → a ⟨$⟩ γ ∈ φ)
⊩⇔∈ {Γ} {X} {a} {φ} = mk⇔
  (λ (mk⊩ w fac) γ → mk∈ (w ⟨$⟩ γ) fac)
  (λ h → mk⊩ (record
    { to   = λ γ → _∈_.elem (h γ)
    ; cong = λ {γ} {γ′} γ≈γ′ → inj (trans X (_∈_.is (h γ))
                                  (trans X (cong a γ≈γ′) (sym X (_∈_.is (h γ′)))))
    }) λ {γ} → _∈_.is (h γ))
  where
  -- A mono of setoids is injective (test it on points).
  inj : ∀ {s s′} → Setoid._≈_ X (ιₛ φ ⟨$⟩ s) (ιₛ φ ⟨$⟩ s′) →
        Setoid._≈_ (domₛ φ) s s′
  inj {s} {s′} eq = ιₛ-mono φ (pt (domₛ φ) s) (pt (domₛ φ) s′) eq {tt}

∈⇔⊩ : ∀ {x : Carrier X} {φ : Sub X} → x ∈ φ ⇔ pt X x ⊩ φ
∈⇔⊩ {φ = φ} = mk⇔ (λ e → from (⊩⇔∈ {φ = φ}) (λ _ → e)) (λ p → to (⊩⇔∈ {φ = φ}) p tt)

∈-≤ : ∀ {x : Carrier X} {φ ψ : Sub X} → φ ≤ₛ ψ → x ∈ φ → x ∈ ψ
∈-≤ {φ = φ} {ψ} p e = from (∈⇔⊩ {φ = ψ}) (⊩-≤ {φ = φ} {ψ} p (to (∈⇔⊩ {φ = φ}) e))

-- Regular epis of setoids are surjective: a regular epi c forces its
-- image subsetoid after precomposing with itself, so by local character
-- the identity forces it.
surjective : ∀ {A B : Obj} {c : A ⇒ B} → RegularEpi c →
             ∀ b → Σ[ a ∈ Carrier A ] Setoid._≈_ B (c ⟨$⟩ a) b
surjective {A} {B} {c} r b =
  let (mk⊩ w fac) = ⊩-local′ {a = id {B}} {φ = Im} r (mk⊩ w₀ (refl B))
      (_ , a , ca≈) = w ⟨$⟩ b
  in a , trans B ca≈ (fac {b})
  where
  ImS : Obj
  ImS = record
    { Carrier       = Σ[ b ∈ Carrier B ] Σ[ a ∈ Carrier A ] Setoid._≈_ B (c ⟨$⟩ a) b
    ; _≈_           = λ u v → Setoid._≈_ B (proj₁ u) (proj₁ v)
    ; isEquivalence = record { refl = refl B ; sym = sym B ; trans = trans B }
    }
  Im : Sub B
  Im = ImS , record { mor = record { to = proj₁ ; cong = λ e → e } ; mono = λ _ _ e → e }
  w₀ : A ⇒ ImS
  w₀ = record { to = λ a → c ⟨$⟩ a , a , refl B ; cong = cong c }

------------------------------------------------------------------------
-- Reindexing is pointwise (needed for ∀ below).

∈-^* : ∀ (f : X ⇒ Y) {x : Carrier X} {φ : Sub Y} → x ∈ f ^* φ ⇔ f ⟨$⟩ x ∈ φ
∈-^* {X} f {x} {φ} = mk⇔
  (λ e → to (⊩⇔∈ {φ = φ}) (to (⊩-^* {a = pt X x} f {φ}) (to (∈⇔⊩ {φ = f ^* φ}) e)) tt)
  (λ e → from (∈⇔⊩ {φ = f ^* φ}) (from (⊩-^* {a = pt X x} f {φ}) (from (⊩⇔∈ {φ = φ}) (λ _ → e))))

------------------------------------------------------------------------
-- Setoids is a Heyting category: ∀_f T is the subsetoid of those y all
-- of whose f-preimages lie in T.

module _ {X Y : Obj} (f : X ⇒ Y) (T : Sub X) where
  AllS : Obj
  AllS = record
    { Carrier       = Σ[ y ∈ Carrier Y ] (∀ x → Setoid._≈_ Y (f ⟨$⟩ x) y → x ∈ T)
    ; _≈_           = λ u v → Setoid._≈_ Y (proj₁ u) (proj₁ v)
    ; isEquivalence = record { refl = refl Y ; sym = sym Y ; trans = trans Y }
    }

  Allₛ : Sub Y
  Allₛ = AllS , record { mor = record { to = proj₁ ; cong = λ e → e } ; mono = λ _ _ e → e }

Setoids-Heyting : HeytingSubobjects
Setoids-Heyting = record
  { ∀ₛ   = Allₛ
  ; ^*⊣∀ = λ {X} {Y} f {S} {T} → mk⇔
      (λ p → ⊩⇒≤ {φ = S} {Allₛ f T} (mk⊩ (record
        { to   = λ s → ιₛ S ⟨$⟩ s , λ x fx≈ →
                   ∈-≤ {X = X} {φ = f ^* S} {T} p (from (∈-^* f {x} {S}) (mk∈ s (sym Y fx≈)))
        ; cong = cong (ιₛ S) }) (refl Y)))
      (λ q → ⊩⇒≤ {φ = f ^* S} {T} (from (⊩⇔∈ {φ = T}) λ e →
         let u        = ιₛ (f ^* S) ⟨$⟩ e
             (mk∈ z eq) = ∈-≤ {X = Y} {φ = S} {Allₛ f T} q (to (∈-^* f {u} {S}) (mk∈ e (refl X)))
         in proj₂ z u (sym Y eq)))
  }

open HeytingSubobjects Setoids-Heyting
open HeytingSubobjects-Properties Setoids-Heyting

------------------------------------------------------------------------
-- The operations are the pointwise ones

∈-⊤ : ∀ {x : Carrier X} → x ∈ ⊤ₛ {X}
∈-⊤ {X} = from (∈⇔⊩ {φ = ⊤ₛ {X}}) ⊩-⊤

∈-⊥ : ∀ {x : Carrier X} → x ∈ ⊥ₛ {X} → ⊥
∈-⊥ {X} {x} e = P⊥.⊥-elim (IsInitial.! init {∅} ⟨$⟩ tt)
  where
  init : IsInitial ⋆
  init = to (⊩-⊥ {a = pt X x}) (to (∈⇔⊩ {φ = ⊥ₛ {X}}) e)

∈-∧ : ∀ {x : Carrier X} {φ ψ : Sub X} → x ∈ φ ∧ₛ ψ ⇔ (x ∈ φ × x ∈ ψ)
∈-∧ {X} {x} {φ} {ψ} = mk⇔
  (λ e → let (p , q) = to (⊩-∧ {a = pt X x} {φ} {ψ}) (to (∈⇔⊩ {φ = φ ∧ₛ ψ}) e)
         in from (∈⇔⊩ {φ = φ}) p , from (∈⇔⊩ {φ = ψ}) q)
  (λ (p , q) → from (∈⇔⊩ {φ = φ ∧ₛ ψ})
     (from (⊩-∧ {a = pt X x} {φ} {ψ}) (to (∈⇔⊩ {φ = φ}) p , to (∈⇔⊩ {φ = ψ}) q)))

∈-∨ : ∀ {x : Carrier X} {φ ψ : Sub X} → x ∈ φ ∨ₛ ψ ⇔ (x ∈ φ ⊎ x ∈ ψ)
∈-∨ {X} {x} {φ} {ψ} = mk⇔
  (λ e → let (c , l , r) = to (⊩-∨ {a = pt X x} {φ} {ψ}) (to (∈⇔⊩ {φ = φ ∨ₛ ψ}) e)
         in case proj₁ (surjective (BinaryCover.covers c) tt) of λ where
              (inj₁ γ) → inj₁ (to (⊩⇔∈ {φ = φ}) l γ)
              (inj₂ γ) → inj₂ (to (⊩⇔∈ {φ = ψ}) r γ))
  (λ where
     (inj₁ p) → from (∈⇔⊩ {φ = φ ∨ₛ ψ}) (⊩-∨₁ {a = pt X x} {φ} {ψ} (to (∈⇔⊩ {φ = φ}) p))
     (inj₂ q) → from (∈⇔⊩ {φ = φ ∨ₛ ψ}) (⊩-∨₂ {a = pt X x} {φ} {ψ} (to (∈⇔⊩ {φ = ψ}) q)))

∈-∃ : ∀ (f : X ⇒ Y) {y : Carrier Y} {φ : Sub X} →
      y ∈ ∃ₛ f φ ⇔ (Σ[ x ∈ Carrier X ] (Setoid._≈_ Y (f ⟨$⟩ x) y × x ∈ φ))
∈-∃ {X} {Y} f {y} {φ} = mk⇔
  (λ e → let (c , b , eq , b⊩) = to (⊩-∃ {a = pt Y y} f {φ}) (to (∈⇔⊩ {φ = ∃ₛ f φ}) e)
             γ = proj₁ (surjective (Cover.covers c) tt)
         in b ⟨$⟩ γ , eq , to (⊩⇔∈ {φ = φ}) b⊩ γ)
  (λ (x , fx≈y , p) → from (∈⇔⊩ {φ = ∃ₛ f φ})
     (⊩-resp-≈ {a = f ∘ pt X x} {pt Y y} {∃ₛ f φ} fx≈y
       (⊩-∃-intro f {φ} {pt X x} (to (∈⇔⊩ {φ = φ}) p))))

∈-⇨ : ∀ {x : Carrier X} {φ ψ : Sub X} → x ∈ φ ⇨ₛ ψ ⇔ (x ∈ φ → x ∈ ψ)
∈-⇨ {X} {x} {φ} {ψ} = mk⇔
  (λ e p → to (⊩⇔∈ {φ = ψ})
     (to (⊩-⇨ {a = pt X x} {φ} {ψ}) (to (∈⇔⊩ {φ = φ ⇨ₛ ψ}) e) id
       (⊩-resp-≈ {a = pt X x} {pt X x ∘ id} {φ} (refl X) (to (∈⇔⊩ {φ = φ}) p))) tt)
  (λ h → from (∈⇔⊩ {φ = φ ⇨ₛ ψ}) (from (⊩-⇨ {a = pt X x} {φ} {ψ}) λ g p →
     from (⊩⇔∈ {φ = ψ}) λ δ → h (to (⊩⇔∈ {φ = φ}) p δ)))

∈-∀ : ∀ (f : X ⇒ Y) {y : Carrier Y} {φ : Sub X} →
      y ∈ ∀ₛ f φ ⇔ (∀ x → Setoid._≈_ Y (f ⟨$⟩ x) y → x ∈ φ)
∈-∀ {X} {Y} f {y} {φ} = mk⇔
  (λ (mk∈ (y′ , all) y′≈y) x fx≈y → all x (trans Y fx≈y (sym Y y′≈y)))
  (λ h → mk∈ (y , h) (refl Y))

------------------------------------------------------------------------
-- Covers and initial stages in Setoids, for building models (M6)

-- A stage is initial iff it has no elements.
empty⇒initial : (Carrier Γ → ⊥) → IsInitial Γ
empty⇒initial {Γ} e = record
  { !        = record { to = λ γ → ⊥-elim (e γ) ; cong = λ {γ} _ → ⊥-elim (e γ) }
  ; !-unique = λ _ {γ} → ⊥-elim (e γ)
  }

initial⇒empty : IsInitial Γ → Carrier Γ → ⊥
initial⇒empty init γ = P⊥.⊥-elim (IsInitial.! init {∅} ⟨$⟩ γ)

-- A surjection is a cover.
surjCover : ∀ {A} (c : A ⇒ Γ) → (∀ γ → Σ[ a ∈ Carrier A ] Setoid._≈_ Γ (c ⟨$⟩ a) γ) → Cover Γ
surjCover c s = record { cover = c ; covers = Surjective⇒RegularEpi ℓ c s }

-- The discrete cover: Γ with propositional equality. Maps out of it need
-- not respect the equality of Γ, so they may choose representatives.
discrete : Obj → Obj
discrete Γ = ≡.setoid (Carrier Γ)

discreteCover : (Γ : Obj) → Cover Γ
discreteCover Γ = surjCover {A = discrete Γ}
  (record { to = λ γ → γ ; cong = λ { ≡.refl → refl Γ } })
  (λ γ → γ , refl Γ)

-- The subsetoid of the elements satisfying P (proof-irrelevant equality).
restrictₛ : (Γ : Obj) → (Carrier Γ → Set ℓ) → Obj
restrictₛ Γ P = record
  { Carrier       = Σ (Carrier Γ) P
  ; _≈_           = λ u v → Setoid._≈_ Γ (proj₁ u) (proj₁ v)
  ; isEquivalence = record { refl = refl Γ ; sym = sym Γ ; trans = trans Γ }
  }

restrictι : ∀ {Γ} (P : Carrier Γ → Set ℓ) → restrictₛ Γ P ⇒ Γ
restrictι P = record { to = proj₁ ; cong = λ e → e }

-- A pointwise case split gives a binary cover by the two pieces.
splitCover : (P Q : Carrier Γ → Set ℓ) → (∀ γ → P γ ⊎ Q γ) → BinaryCover Γ
splitCover {Γ} P Q d = record
  { e₁     = restrictι P
  ; e₂     = restrictι Q
  ; covers = Surjective⇒RegularEpi ℓ _ λ γ → case d γ of λ where
      (inj₁ p) → inj₁ (γ , p) , refl Γ
      (inj₂ q) → inj₂ (γ , q) , refl Γ
  }
