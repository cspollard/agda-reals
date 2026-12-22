{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The subobject lattice of a regular extensive category (Johnstone,
-- Elephant A1.3–A1.4).
--
-- Subobjects are agda-categories' `Subobjects` poset. Meets and
-- reindexing f^* are pullbacks, ∃_f is the image of a composite, joins
-- are images of coproducts, and ⊥ is the (strict) initial object.
-- Extensivity makes joins stable under pullback, so a regular extensive
-- category is coherent: each Sub X is a distributive lattice and f^*
-- preserves the structure.
--
-- Method: each operation is characterised by which generalised elements
-- force it (the Kripke–Joyal clauses, Elephant D1.2.13), and every law
-- is then proved pointwise with ⊩-ext, since φ ≅ₛ ψ as soon as the same
-- elements force φ and ψ.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Subobject.Lattice
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Relation.Binary.Lattice using (IsBoundedLattice; IsDistributiveLattice)

open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Diagram.Pullback 𝒞 using (Pullback; Pullback-resp-Mono)
open import Categories.Morphism 𝒞 using (_↣_; Mono)
open import Categories.Morphism.Properties 𝒞 using (Mono-∘)
open import Categories.Morphism.Reasoning 𝒞
open import Categories.Morphism.Regular 𝒞 using (RegularEpi)
open import Categories.Object.Coproduct 𝒞 using (IsCoproduct)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Image regular
  using (Image; image; RegularEpi-resp-≈; RegularEpi-cancelʳ)
open import Categories.Internal.Subobject.Base regular extensive public

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open Regular regular using (finitely-complete; pullback-of-regularepi-is-regularepi)

-- Pullbacks, opaque so that conversion never unfolds agda-categories'
-- product-and-equaliser construction.
opaque
  pullback : ∀ {A B C} (f : A ⇒ C) (g : B ⇒ C) → Pullback f g
  pullback = FinitelyComplete.pullback finitely-complete

open Extensive extensive
  using (cocartesian; pullback₁; pullback₂; pullback-of-cp-is-cp; pullback-of-cp-is-cp';
         pullback₁-is-mono; pullback₂-is-mono)
open Cocartesian cocartesian
  using (⊥; ⊥-is-initial; ¡; ¡-unique₂; _+_; i₁; i₂; [_,_]; inject₁; inject₂; ∘-distribˡ-[]; []-cong₂)


private
  variable
    Γ Δ X Y Z : Obj

------------------------------------------------------------------------
-- Extensionality: subobjects forced by the same elements are equal.

⊩-ext : ∀ {φ ψ : Sub X} → (∀ {Γ} {a : Γ ⇒ X} → a ⊩ φ ⇔ a ⊩ ψ) → φ ≅ₛ ψ
⊩-ext {φ = φ} {ψ} h =
  ≤ₛ-antisym (⊩⇒≤ {φ = φ} {ψ} (to h (⊩-ι φ))) (⊩⇒≤ {φ = ψ} {φ} (from h (⊩-ι ψ)))

-- Forcing on a coproduct of stages.
⊩-[] : ∀ {Γ₁ Γ₂} {a : Γ ⇒ X} {e₁ : Γ₁ ⇒ Γ} {e₂ : Γ₂ ⇒ Γ} {φ} →
       a ∘ e₁ ⊩ φ → a ∘ e₂ ⊩ φ → a ∘ [ e₁ , e₂ ] ⊩ φ
⊩-[] {a = a} {e₁} {e₂} {φ} (mk⊩ w₁ f₁) (mk⊩ w₂ f₂) = mk⊩ [ w₁ , w₂ ] (begin
  ιₛ φ ∘ [ w₁ , w₂ ]          ≈⟨ ∘-distribˡ-[] ⟩
  [ ιₛ φ ∘ w₁ , ιₛ φ ∘ w₂ ]   ≈⟨ []-cong₂ f₁ f₂ ⟩
  [ a ∘ e₁ , a ∘ e₂ ]         ≈˘⟨ ∘-distribˡ-[] ⟩
  a ∘ [ e₁ , e₂ ]             ∎)

------------------------------------------------------------------------
-- Operations

infixr 7 _∧ₛ_
infixr 6 _∨ₛ_
infixr 8 _^*_

-- Top: the identity.
⊤ₛ : Sub X
⊤ₛ {X} = X , record { mor = id ; mono = λ g₁ g₂ eq → ⟺ identityˡ ○ eq ○ identityˡ }

-- Reindexing (pullback) along f.
_^*_ : (f : X ⇒ Y) → Sub Y → Sub X
f ^* S = Pullback.P (pullback f (ιₛ S)) , record
  { mor  = Pullback.p₁ (pullback f (ιₛ S))
  ; mono = Pullback-resp-Mono (pullback f (ιₛ S)) (ιₛ-mono S)
  }

-- Meet: pullback of one mono along the other.
_∧ₛ_ : Sub X → Sub X → Sub X
S ∧ₛ T = Pullback.P (pullback (ιₛ S) (ιₛ T)) , record
  { mor  = ιₛ S ∘ Pullback.p₁ (pullback (ιₛ S) (ιₛ T))
  ; mono = Mono-∘ (ιₛ-mono S) (Pullback-resp-Mono (pullback (ιₛ S) (ιₛ T)) (ιₛ-mono T))
  }

-- Existential quantification: the image of f ∘ ιₛ S.
∃ₛ : (f : X ⇒ Y) → Sub X → Sub Y
∃ₛ f S = Image.Im (image (f ∘ ιₛ S)) , Image.incl (image (f ∘ ιₛ S))

-- In an extensive category the initial object is strict: anything with
-- a map to ⊥ is initial. (The square with sides id and f is a pullback
-- of i₁ ∘ f along both injections of ⊥ + ⊥, so id, id is a coproduct
-- diagram on A, and any two maps out of A agree.)
strict : ∀ {A} → A ⇒ ⊥ → IsInitial A
strict {A} f = record { ! = ¡ ∘ f ; !-unique = λ _ → all-equal _ _ }
  where
  i₁≈i₂ : i₁ {⊥} {⊥} ≈ i₂
  i₁≈i₂ = ¡-unique₂ i₁ i₂
  pb₁ : Pullback (i₁ ∘ f) i₁
  pb₁ = record
    { p₁ = id ; p₂ = f ; isPullback = record
      { commute         = identityʳ
      ; universal       = λ {_} {h₁} _ → h₁
      ; p₁∘universal≈h₁ = identityˡ
      ; p₂∘universal≈h₂ = λ {_} {_} {_} {eq} → pullback₁-is-mono _ _ (sym-assoc ○ eq)
      ; unique-diagram  = λ eq _ → ⟺ identityˡ ○ eq ○ identityˡ
      } }
  pb₂ : Pullback (i₁ ∘ f) i₂
  pb₂ = record
    { p₁ = id ; p₂ = f ; isPullback = record
      { commute         = identityʳ ○ (i₁≈i₂ ⟩∘⟨refl)
      ; universal       = λ {_} {h₁} _ → h₁
      ; p₁∘universal≈h₁ = identityˡ
      ; p₂∘universal≈h₂ = λ {_} {_} {_} {eq} →
          pullback₂-is-mono _ _ (⟺ (i₁≈i₂ ⟩∘⟨refl) ○ sym-assoc ○ eq)
      ; unique-diagram  = λ eq _ → ⟺ identityˡ ○ eq ○ identityˡ
      } }
  module cp = IsCoproduct (pullback-of-cp-is-cp' pb₁ pb₂)
  all-equal : ∀ {Z} (u v : A ⇒ Z) → u ≈ v
  all-equal u v = ⟺ (cp.inject₁ {f = u} {g = v}) ○ cp.inject₂

-- More generally, anything with a map to an initial object is initial.
initial-from-map : ∀ {A B} → IsInitial B → A ⇒ B → IsInitial A
initial-from-map i f = strict (IsInitial.! i ∘ f)

-- Bottom: the initial object. (The mono proof is opaque, so that
-- comparing two ⊥ₛ never unfolds strict.)
opaque
  ¡-mono : ∀ {X} → Mono (¡ {X})
  ¡-mono g h _ = IsInitial.!-unique₂ (strict g) g h

⊥ₛ : Sub X
⊥ₛ = ⊥ , record { mor = ¡ ; mono = ¡-mono }

-- Join: the image of [ ιₛ S , ιₛ T ] : S + T ⇒ X.
_∨ₛ_ : Sub X → Sub X → Sub X
S ∨ₛ T = Image.Im (image [ ιₛ S , ιₛ T ]) , Image.incl (image [ ιₛ S , ιₛ T ])

------------------------------------------------------------------------
-- Forcing clauses for the operations (Elephant D1.2.13)

⊩-⊤ : ∀ {a : Γ ⇒ X} → a ⊩ ⊤ₛ
⊩-⊤ {a = a} = mk⊩ a identityˡ

⊩-^* : ∀ {a : Γ ⇒ X} (f : X ⇒ Y) {φ} → a ⊩ f ^* φ ⇔ f ∘ a ⊩ φ
⊩-^* {a = a} f {φ} = mk⇔
  (λ (mk⊩ w fac) → mk⊩ (pb.p₂ ∘ w) (extendʳ (⟺ pb.commute) ○ (refl⟩∘⟨ fac)))
  (λ (mk⊩ w fac) → mk⊩ (pb.universal (⟺ fac)) pb.p₁∘universal≈h₁)
  where module pb = Pullback (pullback f (ιₛ φ))

⊩-∧ : ∀ {a : Γ ⇒ X} {φ ψ} → a ⊩ φ ∧ₛ ψ ⇔ (a ⊩ φ × a ⊩ ψ)
⊩-∧ {a = a} {φ} {ψ} = mk⇔
  (λ (mk⊩ w fac) → mk⊩ (pb.p₁ ∘ w) (sym-assoc ○ fac)
                 , mk⊩ (pb.p₂ ∘ w) (extendʳ (⟺ pb.commute) ○ sym-assoc ○ fac))
  (λ (mk⊩ u fu , mk⊩ v fv) → mk⊩ (pb.universal (fu ○ ⟺ fv)) (pullʳ pb.p₁∘universal≈h₁ ○ fu))
  where module pb = Pullback (pullback (ιₛ φ) (ιₛ ψ))

⊩-∃-intro : ∀ (f : X ⇒ Y) {φ} {b : Γ ⇒ X} → b ⊩ φ → f ∘ b ⊩ ∃ₛ f φ
⊩-∃-intro f {φ} (mk⊩ w fac) =
  mk⊩ (im.cover ∘ w) (pullˡ im.factors ○ assoc ○ (refl⟩∘⟨ fac))
  where module im = Image (image (f ∘ ιₛ φ))

∃-least : ∀ (f : X ⇒ Y) {φ ψ} → f ∘ ιₛ φ ⊩ ψ → ∃ₛ f φ ≤ₛ ψ
∃-least f {φ} {ψ} (mk⊩ w fac) =
  let (h , ιh≈incl) = Image.least (image (f ∘ ιₛ φ)) (proj₂ ψ) fac in ⊩⇒≤ {φ = ∃ₛ f φ} {ψ} (mk⊩ h ιh≈incl)

⊩-∃ : ∀ {a : Γ ⇒ Y} (f : X ⇒ Y) {φ} →
      a ⊩ ∃ₛ f φ ⇔ (Σ[ c ∈ Cover Γ ] Σ[ b ∈ Cover.Γ′ c ⇒ X ]
                      (f ∘ b ≈ a ∘ Cover.cover c × b ⊩ φ))
⊩-∃ {a = a} f {φ} = mk⇔ forward
  (λ (c , b , eq , b⊩φ) → ⊩-local c (⊩-resp-≈ eq (⊩-∃-intro f b⊩φ)))
  where
  module im = Image (image (f ∘ ιₛ φ))
  forward : a ⊩ ∃ₛ f φ → _
  forward (mk⊩ w fac) =
      record { cover = pb.p₂
             ; covers = pullback-of-regularepi-is-regularepi im.cover im.cover-regular
                          (pullback im.cover w) }
    , ιₛ φ ∘ pb.p₁
    , (begin
        f ∘ ιₛ φ ∘ pb.p₁            ≈⟨ sym-assoc ⟩
        (f ∘ ιₛ φ) ∘ pb.p₁          ≈˘⟨ im.factors ⟩∘⟨refl ⟩
        (_↣_.mor im.incl ∘ im.cover) ∘ pb.p₁  ≈⟨ pullʳ pb.commute ⟩
        _↣_.mor im.incl ∘ w ∘ pb.p₂  ≈⟨ pullˡ fac ⟩
        a ∘ pb.p₂                   ∎)
    , mk⊩ pb.p₁ Equiv.refl
    where module pb = Pullback (pullback im.cover w)

⊩-⊥ : ∀ {a : Γ ⇒ X} → a ⊩ ⊥ₛ ⇔ IsInitial Γ
⊩-⊥ {a = a} = mk⇔ (λ (mk⊩ w _) → strict w)
  (λ init → mk⊩ (IsInitial.! init) (IsInitial.!-unique₂ init _ _))

⊩-∨₁ : ∀ {a : Γ ⇒ X} {φ ψ} → a ⊩ φ → a ⊩ φ ∨ₛ ψ
⊩-∨₁ {a = a} {φ} {ψ} (mk⊩ w fac) = mk⊩ (im.cover ∘ i₁ ∘ w) (begin
  _↣_.mor im.incl ∘ im.cover ∘ i₁ ∘ w  ≈⟨ pullˡ im.factors ⟩
  [ ιₛ φ , ιₛ ψ ] ∘ i₁ ∘ w             ≈⟨ pullˡ inject₁ ⟩
  ιₛ φ ∘ w                             ≈⟨ fac ⟩
  a                                    ∎)
  where module im = Image (image [ ιₛ φ , ιₛ ψ ])

⊩-∨₂ : ∀ {a : Γ ⇒ X} {φ ψ} → a ⊩ ψ → a ⊩ φ ∨ₛ ψ
⊩-∨₂ {a = a} {φ} {ψ} (mk⊩ w fac) = mk⊩ (im.cover ∘ i₂ ∘ w) (begin
  _↣_.mor im.incl ∘ im.cover ∘ i₂ ∘ w  ≈⟨ pullˡ im.factors ⟩
  [ ιₛ φ , ιₛ ψ ] ∘ i₂ ∘ w             ≈⟨ pullˡ inject₂ ⟩
  ιₛ ψ ∘ w                             ≈⟨ fac ⟩
  a                                    ∎)
  where module im = Image (image [ ιₛ φ , ιₛ ψ ])

∨-least : ∀ {φ ψ χ : Sub X} → φ ≤ₛ χ → ψ ≤ₛ χ → φ ∨ₛ ψ ≤ₛ χ
∨-least {φ = φ} {ψ} {χ} p q =
  let mk⊩ u fu = ≤⇒⊩ {φ = φ} {χ} p ; mk⊩ v fv = ≤⇒⊩ {φ = ψ} {χ} q
      (h , ιh≈incl) = Image.least (image [ ιₛ φ , ιₛ ψ ]) (proj₂ χ) {g = [ u , v ]}
                        (∘-distribˡ-[] ○ []-cong₂ fu fv)
  in ⊩⇒≤ {φ = φ ∨ₛ ψ} {χ} (mk⊩ h ιh≈incl)

-- A disjunction is forced when each disjunct is forced on one part of a
-- binary cover; this is where extensivity is used.
⊩-∨ : ∀ {a : Γ ⇒ X} {φ ψ} →
      a ⊩ φ ∨ₛ ψ ⇔ (Σ[ c ∈ BinaryCover Γ ]
                      (a ∘ BinaryCover.e₁ c ⊩ φ × a ∘ BinaryCover.e₂ c ⊩ ψ))
⊩-∨ {Γ = Γ} {a = a} {φ} {ψ} = mk⇔ forward
  (λ (c , l , r) → ⊩-local′ (BinaryCover.covers c) (⊩-[] (⊩-∨₁ {φ = φ} {ψ} l) (⊩-∨₂ {φ = φ} {ψ} r)))
  where
  module im = Image (image [ ιₛ φ , ιₛ ψ ])
  forward : a ⊩ φ ∨ₛ ψ → _
  forward (mk⊩ w fac) = record { e₁ = e₁ ; e₂ = e₂ ; covers = covers } , left , right
    where
    module pb = Pullback (pullback im.cover w)
    module L = Pullback (pullback₁ pb.p₁)
    module R = Pullback (pullback₂ pb.p₁)
    module cp = IsCoproduct (pullback-of-cp-is-cp pb.p₁)
    e₁ : L.P ⇒ Γ
    e₁ = pb.p₂ ∘ L.p₁
    e₂ : R.P ⇒ Γ
    e₂ = pb.p₂ ∘ R.p₁
    covers : RegularEpi [ e₁ , e₂ ]
    covers = RegularEpi-cancelʳ (RegularEpi-resp-≈
      (⟺ (cp.unique Equiv.refl Equiv.refl)
        ○ cp.unique (pullʳ cp.inject₁ ○ inject₁) (pullʳ cp.inject₂ ○ inject₂))
      (pullback-of-regularepi-is-regularepi im.cover im.cover-regular (pullback im.cover w)))
    -- a ∘ pb.p₂ factors through [ ιₛ φ , ιₛ ψ ] ∘ pb.p₁.
    split : a ∘ pb.p₂ ≈ [ ιₛ φ , ιₛ ψ ] ∘ pb.p₁
    split = begin
      a ∘ pb.p₂                          ≈˘⟨ fac ⟩∘⟨refl ⟩
      (_↣_.mor im.incl ∘ w) ∘ pb.p₂      ≈˘⟨ pullʳ pb.commute ○ sym-assoc ⟩
      (_↣_.mor im.incl ∘ im.cover) ∘ pb.p₁ ≈⟨ im.factors ⟩∘⟨refl ⟩
      [ ιₛ φ , ιₛ ψ ] ∘ pb.p₁            ∎
    left : a ∘ e₁ ⊩ φ
    left = mk⊩ L.p₂ (begin
      ιₛ φ ∘ L.p₂                   ≈˘⟨ pullˡ inject₁ ⟩
      [ ιₛ φ , ιₛ ψ ] ∘ i₁ ∘ L.p₂   ≈˘⟨ refl⟩∘⟨ L.commute ⟩
      [ ιₛ φ , ιₛ ψ ] ∘ pb.p₁ ∘ L.p₁ ≈˘⟨ extendʳ split ⟩
      a ∘ pb.p₂ ∘ L.p₁              ∎)
    right : a ∘ e₂ ⊩ ψ
    right = mk⊩ R.p₂ (begin
      ιₛ ψ ∘ R.p₂                   ≈˘⟨ pullˡ inject₂ ⟩
      [ ιₛ φ , ιₛ ψ ] ∘ i₂ ∘ R.p₂   ≈˘⟨ refl⟩∘⟨ R.commute ⟩
      [ ιₛ φ , ιₛ ψ ] ∘ pb.p₁ ∘ R.p₁ ≈˘⟨ extendʳ split ⟩
      a ∘ pb.p₂ ∘ R.p₁              ∎)

------------------------------------------------------------------------
-- Reindexing is functorial and monotone

^*-mono : ∀ (f : X ⇒ Y) {S T} → S ≤ₛ T → f ^* S ≤ₛ f ^* T
^*-mono f {S} {T} p = ⊩⇒≤ {φ = f ^* S} {f ^* T}
  (from (⊩-^* f {T}) (⊩-≤ {φ = S} {T} p (to (⊩-^* f {S}) (⊩-ι (f ^* S)))))

^*-id : ∀ {S : Sub X} → id ^* S ≅ₛ S
^*-id {S = S} = ⊩-ext {φ = id ^* S} {S} (mk⇔
  (λ h → ⊩-resp-≈ identityˡ (to (⊩-^* id {S}) h))
  (λ h → from (⊩-^* id {S}) (⊩-resp-≈ (⟺ identityˡ) h)))

^*-∘ : ∀ (f : X ⇒ Y) (g : Y ⇒ Z) {S} → (g ∘ f) ^* S ≅ₛ f ^* (g ^* S)
^*-∘ f g {S} = ⊩-ext {φ = (g ∘ f) ^* S} {f ^* (g ^* S)} (mk⇔
  (λ h → from (⊩-^* f {g ^* S}) (from (⊩-^* g {S}) (⊩-resp-≈ assoc (to (⊩-^* (g ∘ f) {S}) h))))
  (λ h → from (⊩-^* (g ∘ f) {S}) (⊩-resp-≈ sym-assoc (to (⊩-^* g {S}) (to (⊩-^* f {g ^* S}) h)))))

-- Reindexing respects equality of subobjects and of maps.
^*-cong : ∀ (f : X ⇒ Y) {S T} → S ≅ₛ T → f ^* S ≅ₛ f ^* T
^*-cong f {S} {T} eq = ⊩-ext {φ = f ^* S} {f ^* T} (mk⇔
  (λ h → from (⊩-^* f {T}) (⊩-≅ {φ = S} {T} eq (to (⊩-^* f {S}) h)))
  (λ h → from (⊩-^* f {S}) (⊩-≅ {φ = T} {S} (≅ₛ-sym {x = S} {T} eq) (to (⊩-^* f {T}) h))))

^*-resp-≈ : ∀ {f g : X ⇒ Y} {S} → f ≈ g → f ^* S ≅ₛ g ^* S
^*-resp-≈ {f = f} {g} {S} eq = ⊩-ext {φ = f ^* S} {g ^* S} (mk⇔
  (λ h → from (⊩-^* g {S}) (⊩-resp-≈ (eq ⟩∘⟨refl) (to (⊩-^* f {S}) h)))
  (λ h → from (⊩-^* f {S}) (⊩-resp-≈ (⟺ eq ⟩∘⟨refl) (to (⊩-^* g {S}) h))))

------------------------------------------------------------------------
-- Lattice structure (Elephant A1.4.2)

-- Anything is forced at an initial stage.
⊩-initial : ∀ {a : Γ ⇒ X} {φ} → IsInitial Γ → a ⊩ φ
⊩-initial init = mk⊩ (IsInitial.! init) (IsInitial.!-unique₂ init _ _)

private
  ∧-lower₁ : ∀ (φ ψ : Sub X) → φ ∧ₛ ψ ≤ₛ φ
  ∧-lower₁ φ ψ = ⊩⇒≤ {φ = φ ∧ₛ ψ} {φ} (proj₁ (to (⊩-∧ {φ = φ} {ψ}) (⊩-ι (φ ∧ₛ ψ))))

  ∧-lower₂ : ∀ (φ ψ : Sub X) → φ ∧ₛ ψ ≤ₛ ψ
  ∧-lower₂ φ ψ = ⊩⇒≤ {φ = φ ∧ₛ ψ} {ψ} (proj₂ (to (⊩-∧ {φ = φ} {ψ}) (⊩-ι (φ ∧ₛ ψ))))

  ∧-greatest : ∀ {φ ψ χ : Sub X} → χ ≤ₛ φ → χ ≤ₛ ψ → χ ≤ₛ φ ∧ₛ ψ
  ∧-greatest {φ = φ} {ψ} {χ} p q = ⊩⇒≤ {φ = χ} {φ ∧ₛ ψ}
    (from (⊩-∧ {φ = φ} {ψ}) (≤⇒⊩ {φ = χ} {φ} p , ≤⇒⊩ {φ = χ} {ψ} q))

  ∨-upper₁ : ∀ (φ ψ : Sub X) → φ ≤ₛ φ ∨ₛ ψ
  ∨-upper₁ φ ψ = ⊩⇒≤ {φ = φ} {φ ∨ₛ ψ} (⊩-∨₁ {φ = φ} {ψ} (⊩-ι φ))

  ∨-upper₂ : ∀ (φ ψ : Sub X) → ψ ≤ₛ φ ∨ₛ ψ
  ∨-upper₂ φ ψ = ⊩⇒≤ {φ = ψ} {φ ∨ₛ ψ} (⊩-∨₂ {φ = φ} {ψ} (⊩-ι ψ))

Sub-isBoundedLattice : IsBoundedLattice (_≅ₛ_ {X}) _≤ₛ_ _∨ₛ_ _∧ₛ_ ⊤ₛ ⊥ₛ
Sub-isBoundedLattice = record
  { isLattice = record
    { isPartialOrder = ≤ₛ-isPartialOrder
    ; supremum       = λ φ ψ → ∨-upper₁ φ ψ , ∨-upper₂ φ ψ , λ χ → ∨-least {φ = φ} {ψ} {χ}
    ; infimum        = λ φ ψ → ∧-lower₁ φ ψ , ∧-lower₂ φ ψ , λ χ → ∧-greatest {φ = φ} {ψ} {χ}
    }
  ; maximum = λ φ → ⊩⇒≤ {φ = φ} {⊤ₛ} ⊩-⊤
  ; minimum = λ φ → ⊩⇒≤ {φ = ⊥ₛ} {φ} (⊩-initial ⊥-is-initial)
  }

∧-distribˡ-∨ : ∀ (φ ψ χ : Sub X) → φ ∧ₛ (ψ ∨ₛ χ) ≅ₛ (φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)
∧-distribˡ-∨ φ ψ χ = ⊩-ext {φ = φ ∧ₛ (ψ ∨ₛ χ)} {(φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)} (mk⇔
  (λ h → let (aφ , aψχ) = to (⊩-∧ {φ = φ} {ψ ∨ₛ χ}) h
             (c , l , r) = to (⊩-∨ {φ = ψ} {χ}) aψχ
         in from (⊩-∨ {φ = φ ∧ₛ ψ} {φ ∧ₛ χ})
              ( c
              , from (⊩-∧ {φ = φ} {ψ}) (⊩-stable _ aφ , l)
              , from (⊩-∧ {φ = φ} {χ}) (⊩-stable _ aφ , r)))
  (λ h → let (c , l , r) = to (⊩-∨ {φ = φ ∧ₛ ψ} {φ ∧ₛ χ}) h
             (lφ , lψ) = to (⊩-∧ {φ = φ} {ψ}) l
             (rφ , rχ) = to (⊩-∧ {φ = φ} {χ}) r
         in from (⊩-∧ {φ = φ} {ψ ∨ₛ χ})
              ( ⊩-local′ (BinaryCover.covers c) (⊩-[] lφ rφ)
              , from (⊩-∨ {φ = ψ} {χ}) (c , lψ , rχ))))

Sub-isDistributiveLattice : IsDistributiveLattice (_≅ₛ_ {X}) _≤ₛ_ _∨ₛ_ _∧ₛ_
Sub-isDistributiveLattice = record
  { isLattice    = IsBoundedLattice.isLattice Sub-isBoundedLattice
  ; ∧-distribˡ-∨ = ∧-distribˡ-∨
  }

------------------------------------------------------------------------
-- Stability under reindexing (coherence)

^*-⊤ : ∀ (f : X ⇒ Y) → f ^* ⊤ₛ ≅ₛ ⊤ₛ
^*-⊤ f = ⊩-ext {φ = f ^* ⊤ₛ} {⊤ₛ} (mk⇔ (λ _ → ⊩-⊤) (λ _ → from (⊩-^* f {⊤ₛ}) ⊩-⊤))

^*-∧ : ∀ (f : X ⇒ Y) {S T} → f ^* (S ∧ₛ T) ≅ₛ f ^* S ∧ₛ f ^* T
^*-∧ f {S} {T} = ⊩-ext {φ = f ^* (S ∧ₛ T)} {f ^* S ∧ₛ f ^* T} λ {_} {a} → mk⇔
  (λ h → let (s , t) = to (⊩-∧ {φ = S} {T}) (to (⊩-^* {a = a} f {S ∧ₛ T}) h)
         in from (⊩-∧ {φ = f ^* S} {f ^* T}) (from (⊩-^* {a = a} f {S}) s , from (⊩-^* {a = a} f {T}) t))
  (λ h → let (s , t) = to (⊩-∧ {φ = f ^* S} {f ^* T}) h
         in from (⊩-^* {a = a} f {S ∧ₛ T})
              (from (⊩-∧ {φ = S} {T}) (to (⊩-^* {a = a} f {S}) s , to (⊩-^* {a = a} f {T}) t)))

^*-⊥ : ∀ (f : X ⇒ Y) → f ^* ⊥ₛ ≅ₛ ⊥ₛ
^*-⊥ {X} {Y} f = ⊩-ext {φ = f ^* ⊥ₛ {Y}} {⊥ₛ {X}} λ {_} {a} → mk⇔
  (λ h → from (⊩-⊥ {a = a}) (to (⊩-⊥ {a = f ∘ a}) (to (⊩-^* {a = a} f {⊥ₛ {Y}}) h)))
  (λ h → from (⊩-^* {a = a} f {⊥ₛ {Y}}) (from (⊩-⊥ {a = f ∘ a}) (to (⊩-⊥ {a = a}) h)))

^*-∨ : ∀ (f : X ⇒ Y) {S T} → f ^* (S ∨ₛ T) ≅ₛ f ^* S ∨ₛ f ^* T
^*-∨ f {S} {T} = ⊩-ext {φ = f ^* (S ∨ₛ T)} {f ^* S ∨ₛ f ^* T} (mk⇔
  (λ h → let (c , l , r) = to (⊩-∨ {φ = S} {T}) (to (⊩-^* f {S ∨ₛ T}) h)
         in from (⊩-∨ {φ = f ^* S} {f ^* T})
              (c , from (⊩-^* f {S}) (⊩-resp-≈ assoc l) , from (⊩-^* f {T}) (⊩-resp-≈ assoc r)))
  (λ h → let (c , l , r) = to (⊩-∨ {φ = f ^* S} {f ^* T}) h
         in from (⊩-^* f {S ∨ₛ T}) (from (⊩-∨ {φ = S} {T})
              (c , ⊩-resp-≈ sym-assoc (to (⊩-^* f {S}) l) , ⊩-resp-≈ sym-assoc (to (⊩-^* f {T}) r)))))

------------------------------------------------------------------------
-- ∃ (Elephant A1.3.3, A1.4.3)

-- ∃_f ⊣ f^*
∃⊣^* : ∀ (f : X ⇒ Y) {S T} → ∃ₛ f S ≤ₛ T ⇔ S ≤ₛ f ^* T
∃⊣^* f {S} {T} = mk⇔
  (λ p → ⊩⇒≤ {φ = S} {f ^* T}
           (from (⊩-^* f {T}) (⊩-≤ {φ = ∃ₛ f S} {T} p (⊩-∃-intro f {S} (⊩-ι S)))))
  (λ q → ∃-least f {S} {T} (to (⊩-^* f {T}) (≤⇒⊩ {φ = S} {f ^* T} q)))

-- ∃_f is monotone, a congruence, and functorial in f.
∃-mono : ∀ (f : X ⇒ Y) {S T} → S ≤ₛ T → ∃ₛ f S ≤ₛ ∃ₛ f T
∃-mono f {S} {T} p = ∃-least f {S} {∃ₛ f T} (⊩-∃-intro f {T} (≤⇒⊩ {φ = S} {T} p))

∃-cong : ∀ (f : X ⇒ Y) {S T} → S ≅ₛ T → ∃ₛ f S ≅ₛ ∃ₛ f T
∃-cong f {S} {T} eq = ≤ₛ-antisym (∃-mono f {S} {T} (≅ₛ⇒≤ₛ eq))
                                 (∃-mono f {T} {S} (≅ₛ⇒≤ₛ (≅ₛ-sym {x = S} {T} eq)))

∃-resp-≈ : ∀ {f g : X ⇒ Y} {S} → f ≈ g → ∃ₛ f S ≅ₛ ∃ₛ g S
∃-resp-≈ {f = f} {g} {S} eq = ≤ₛ-antisym
  (∃-least f {S} {∃ₛ g S} (⊩-resp-≈ (⟺ eq ⟩∘⟨refl) (⊩-∃-intro g {S} (⊩-ι S))))
  (∃-least g {S} {∃ₛ f S} (⊩-resp-≈ (eq ⟩∘⟨refl) (⊩-∃-intro f {S} (⊩-ι S))))

∃-id : ∀ {S : Sub X} → ∃ₛ id S ≅ₛ S
∃-id {S = S} = ≤ₛ-antisym
  (∃-least id {S} {S} (⊩-resp-≈ (⟺ identityˡ) (⊩-ι S)))
  (⊩⇒≤ {φ = S} {∃ₛ id S} (⊩-resp-≈ identityˡ (⊩-∃-intro id {S} (⊩-ι S))))

∃-∘ : ∀ (f : X ⇒ Y) (g : Y ⇒ Z) {S} → ∃ₛ (g ∘ f) S ≅ₛ ∃ₛ g (∃ₛ f S)
∃-∘ f g {S} = ≤ₛ-antisym
  (∃-least (g ∘ f) {S} {∃ₛ g (∃ₛ f S)}
    (⊩-resp-≈ sym-assoc (⊩-∃-intro g {∃ₛ f S} (⊩-∃-intro f {S} (⊩-ι S)))))
  (from (∃⊣^* g {∃ₛ f S} {T}) (from (∃⊣^* f {S} {g ^* T})
    (≤ₛ-trans {i = S} {(g ∘ f) ^* T} {f ^* (g ^* T)}
      (to (∃⊣^* (g ∘ f) {S} {T}) (≤ₛ-refl {x = T}))
      (≅ₛ⇒≤ₛ (^*-∘ f g {T})))))
  where
  T = ∃ₛ (g ∘ f) S

-- Frobenius reciprocity
∃-Frobenius : ∀ (f : X ⇒ Y) {S T} → ∃ₛ f (S ∧ₛ f ^* T) ≅ₛ ∃ₛ f S ∧ₛ T
∃-Frobenius f {S} {T} = ⊩-ext {φ = ∃ₛ f (S ∧ₛ f ^* T)} {∃ₛ f S ∧ₛ T} (mk⇔
  (λ h → let (c , b , eq , b⊩) = to (⊩-∃ f {S ∧ₛ f ^* T}) h
             (bS , bT) = to (⊩-∧ {φ = S} {f ^* T}) b⊩
         in from (⊩-∧ {φ = ∃ₛ f S} {T})
              ( from (⊩-∃ f {S}) (c , b , eq , bS)
              , ⊩-local c (⊩-resp-≈ eq (to (⊩-^* f {T}) bT))))
  (λ h → let (h∃ , hT) = to (⊩-∧ {φ = ∃ₛ f S} {T}) h
             (c , b , eq , bS) = to (⊩-∃ f {S}) h∃
         in from (⊩-∃ f {S ∧ₛ f ^* T})
              ( c , b , eq
              , from (⊩-∧ {φ = S} {f ^* T})
                  (bS , from (⊩-^* f {T}) (⊩-resp-≈ (⟺ eq) (⊩-stable (Cover.cover c) hT))))))

-- Beck–Chevalley: images are stable under pullback.
∃-Beck–Chevalley : ∀ {A B C} {f : A ⇒ B} {g : C ⇒ B} (p : Pullback f g) {S} →
                   g ^* ∃ₛ f S ≅ₛ ∃ₛ (Pullback.p₂ p) (Pullback.p₁ p ^* S)
∃-Beck–Chevalley {f = f} {g} p {S} =
  ⊩-ext {φ = g ^* ∃ₛ f S} {∃ₛ P.p₂ (P.p₁ ^* S)} (mk⇔
  (λ h → let (c , b , eq , bS) = to (⊩-∃ f {S}) (to (⊩-^* g {∃ₛ f S}) h)
             eq′ = eq ○ assoc
         in from (⊩-∃ P.p₂ {P.p₁ ^* S})
              ( c , P.universal eq′ , P.p₂∘universal≈h₂ {eq = eq′}
              , from (⊩-^* P.p₁ {S}) (⊩-resp-≈ (⟺ (P.p₁∘universal≈h₁ {eq = eq′})) bS)))
  (λ h → let (c , b , eq , bS) = to (⊩-∃ P.p₂ {P.p₁ ^* S}) h
         in from (⊩-^* g {∃ₛ f S}) (from (⊩-∃ f {S})
              ( c , P.p₁ ∘ b
              , (extendʳ P.commute ○ (refl⟩∘⟨ eq) ○ sym-assoc)
              , to (⊩-^* P.p₁ {S}) bS))))
  where module P = Pullback p
