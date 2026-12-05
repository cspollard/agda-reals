{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Image factorisation in a regular category (Johnstone, Elephant A1.3;
-- Borceux, Handbook of Categorical Algebra 2, §2.1).
--
-- Every f factors as a regular epi (a cover) followed by a mono, and the
-- mono is the least subobject that f factors through. The image is
-- built as the coequaliser of the kernel pair of f.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)

module Categories.Internal.Image {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _,_; _×_)

open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Diagram.Coequalizer 𝒞 using (Coequalizer; IsCoequalizer)
open import Categories.Diagram.Pullback 𝒞 using (Pullback)
open import Categories.Morphism 𝒞 using (_↣_; Mono; Epi; IsIso; Iso; _≅_)
open import Categories.Morphism.Extremal 𝒞 using (ExtremalEpi)
open import Categories.Morphism.Extremal.Properties 𝒞
  using (RegularEpi⇒ExtremalEpi; ExtremalEpi-∘; ExtremalEpi-∘₂; ExtremalEpi+Mono⇒IsIso)
open import Categories.Morphism.Properties 𝒞 using (Epi-∘)
open import Categories.Morphism.Reasoning 𝒞
open import Categories.Morphism.Regular 𝒞 using (RegularEpi; RegularEpi⇒Epi)

open Category 𝒞
open HomReasoning
open _↣_
open Regular regular
open FinitelyComplete finitely-complete using (pullback)

private
  variable
    A B C : Obj
    f g : A ⇒ B

------------------------------------------------------------------------
-- Image factorisations

record Image (f : A ⇒ B) : Set (o ⊔ ℓ ⊔ e) where
  field
    {Im}          : Obj
    cover         : A ⇒ Im
    incl          : Im ↣ B
    cover-regular : RegularEpi cover
    factors       : mor incl ∘ cover ≈ f
    -- The image is the least subobject that f factors through.
    least         : ∀ {C} (m : C ↣ B) {g : A ⇒ C} → mor m ∘ g ≈ f →
                    Σ[ h ∈ Im ⇒ C ] mor m ∘ h ≈ mor incl

-- The construction: q is the coequaliser of the kernel pair of f, and
-- m : Im ⇒ B the induced map. m is mono (Borceux 2, Prop. 2.1.4): the
-- kernel pair u₁, u₂ of m is covered, via two pullbacks of q, by the
-- kernel pair of f, on which q ∘ k₁ ≈ q ∘ k₂; so u₁ ≈ u₂.
module Construction (f : A ⇒ B) where
  private
    module K = Pullback (pullback f f)
    module Q = Coequalizer (coeq-of-kernelpairs f (pullback f f))

  q : A ⇒ Q.obj
  q = Q.arr

  q-regular : RegularEpi q
  q-regular = record { h = K.p₁ ; g = K.p₂ ; coequalizer = Q.isCoequalizer }

  q-epi : Epi q
  q-epi = RegularEpi⇒Epi q-regular

  m : Q.obj ⇒ B
  m = Q.coequalize K.commute

  m∘q : m ∘ q ≈ f
  m∘q = ⟺ Q.universal

  m-mono : Mono m
  m-mono a b ma≈mb = begin
    a          ≈˘⟨ L.p₁∘universal≈h₁ {eq = ma≈mb} ⟩
    u₁ ∘ w     ≈⟨ u₁≈u₂ ⟩∘⟨refl ⟩
    u₂ ∘ w     ≈⟨ L.p₂∘universal≈h₂ {eq = ma≈mb} ⟩
    b          ∎
    where
    module L = Pullback (pullback m m)
    u₁ u₂ : L.P ⇒ Q.obj
    u₁ = L.p₁
    u₂ = L.p₂
    w : _ ⇒ L.P
    w = L.universal ma≈mb
    module P = Pullback (pullback q u₁)
    module R = Pullback (pullback q (u₂ ∘ P.p₂))
    r : R.P ⇒ L.P
    r = P.p₂ ∘ R.p₂
    r-epi : Epi r
    r-epi = Epi-∘ (RegularEpi⇒Epi (pullback-of-regularepi-is-regularepi q q-regular (pullback q u₁)))
                  (RegularEpi⇒Epi (pullback-of-regularepi-is-regularepi q q-regular (pullback q (u₂ ∘ P.p₂))))
    in-kernel : f ∘ P.p₁ ∘ R.p₂ ≈ f ∘ R.p₁
    in-kernel = begin
      f ∘ P.p₁ ∘ R.p₂         ≈˘⟨ pullˡ m∘q ⟩
      m ∘ q ∘ P.p₁ ∘ R.p₂     ≈⟨ refl⟩∘⟨ pullˡ P.commute ⟩
      m ∘ (u₁ ∘ P.p₂) ∘ R.p₂  ≈⟨ refl⟩∘⟨ assoc ⟩
      m ∘ u₁ ∘ P.p₂ ∘ R.p₂    ≈⟨ extendʳ L.commute ⟩
      m ∘ u₂ ∘ P.p₂ ∘ R.p₂    ≈⟨ refl⟩∘⟨ sym-assoc ⟩
      m ∘ (u₂ ∘ P.p₂) ∘ R.p₂  ≈˘⟨ refl⟩∘⟨ R.commute ⟩
      m ∘ q ∘ R.p₁            ≈⟨ pullˡ m∘q ⟩
      f ∘ R.p₁                ∎
    h : R.P ⇒ K.P
    h = K.universal in-kernel
    u₁≈u₂ : u₁ ≈ u₂
    u₁≈u₂ = r-epi u₁ u₂ (begin
      u₁ ∘ P.p₂ ∘ R.p₂    ≈⟨ sym-assoc ⟩
      (u₁ ∘ P.p₂) ∘ R.p₂  ≈˘⟨ P.commute ⟩∘⟨refl ⟩
      (q ∘ P.p₁) ∘ R.p₂   ≈⟨ pullʳ (⟺ (K.p₁∘universal≈h₁ {eq = in-kernel})) ⟩
      q ∘ K.p₁ ∘ h        ≈⟨ extendʳ Q.equality ⟩
      q ∘ K.p₂ ∘ h        ≈⟨ refl⟩∘⟨ K.p₂∘universal≈h₂ {eq = in-kernel} ⟩
      q ∘ R.p₁            ≈⟨ R.commute ⟩
      (u₂ ∘ P.p₂) ∘ R.p₂  ≈⟨ assoc ⟩
      u₂ ∘ P.p₂ ∘ R.p₂    ∎)

  least : ∀ {C} (n : C ↣ B) {g : A ⇒ C} → mor n ∘ g ≈ f →
          Σ[ h ∈ Q.obj ⇒ C ] mor n ∘ h ≈ m
  least n {g} n∘g≈f = Q.coequalize g-eq , q-epi (mor n ∘ Q.coequalize g-eq) m (begin
      (mor n ∘ Q.coequalize g-eq) ∘ q  ≈˘⟨ pushʳ Q.universal ⟩
      mor n ∘ g                        ≈⟨ n∘g≈f ⟩
      f                                ≈˘⟨ m∘q ⟩
      m ∘ q                            ∎)
    where
    g-eq : g ∘ K.p₁ ≈ g ∘ K.p₂
    g-eq = mono n _ _ (begin
      mor n ∘ g ∘ K.p₁  ≈⟨ pullˡ n∘g≈f ⟩
      f ∘ K.p₁          ≈⟨ K.commute ⟩
      f ∘ K.p₂          ≈˘⟨ pullˡ n∘g≈f ⟩
      mor n ∘ g ∘ K.p₂  ∎)

-- Opaque, so that conversion never unfolds the construction; use the
-- fields of Image.
opaque
  image : (f : A ⇒ B) → Image f
  image f = record
    { cover         = q
    ; incl          = record { mor = m ; mono = m-mono }
    ; cover-regular = q-regular
    ; factors       = m∘q
    ; least         = least
    }
    where open Construction f

------------------------------------------------------------------------
-- Covers (regular epis) in a regular category (Elephant A1.3.4–5)

-- Precomposing an iso with a coequaliser gives a coequaliser.
private
  id-IsIso : IsIso (id {A})
  id-IsIso = record { inv = id ; iso = record { isoˡ = identity² ; isoʳ = identity² } }

  iso∘coequalizer : ∀ {C D E} {h g : C ⇒ A} {q : A ⇒ D} {i : D ⇒ E} {k : A ⇒ E} →
                    IsCoequalizer h g q → (iso : IsIso i) → k ≈ i ∘ q →
                    IsCoequalizer h g k
  iso∘coequalizer {h = h} {g} {q} {i} {k} coeq iso k≈iq = record
    { equality   = begin
        k ∘ h        ≈⟨ k≈iq ⟩∘⟨refl ⟩
        (i ∘ q) ∘ h  ≈⟨ pullʳ C.equality ⟩
        i ∘ q ∘ g    ≈˘⟨ pushˡ k≈iq ⟩
        k ∘ g        ∎
    ; coequalize = λ eq → C.coequalize eq ∘ I.inv
    ; universal  = λ {_} {x} {eq} → begin
        x                                ≈⟨ C.universal ⟩
        C.coequalize eq ∘ q              ≈˘⟨ cancelInner I.isoˡ ⟩
        (C.coequalize eq ∘ I.inv) ∘ i ∘ q ≈˘⟨ refl⟩∘⟨ k≈iq ⟩
        (C.coequalize eq ∘ I.inv) ∘ k    ∎
    ; unique     = λ {_} {x} {j} {eq} x≈jk → begin
        j                          ≈⟨ introʳ I.isoʳ ⟩
        j ∘ i ∘ I.inv              ≈⟨ pullˡ (C.unique (begin
                                        x            ≈⟨ x≈jk ⟩
                                        j ∘ k        ≈⟨ refl⟩∘⟨ k≈iq ⟩
                                        j ∘ i ∘ q    ≈⟨ sym-assoc ⟩
                                        (j ∘ i) ∘ q  ∎)) ⟩
        C.coequalize eq ∘ I.inv    ∎
    }
    where
    module C = IsCoequalizer coeq
    module I = IsIso iso

-- Covers respect ≈.
RegularEpi-resp-≈ : f ≈ g → RegularEpi f → RegularEpi g
RegularEpi-resp-≈ f≈g r = record
  { h = RegularEpi.h r ; g = RegularEpi.g r
  ; coequalizer = iso∘coequalizer (RegularEpi.coequalizer r) id-IsIso (⟺ f≈g ○ ⟺ identityˡ)
  }

-- Isomorphisms are covers.
IsIso⇒RegularEpi : IsIso f → RegularEpi f
IsIso⇒RegularEpi {f = f} iso = record
  { h = id ; g = id
  ; coequalizer = iso∘coequalizer id-coequalizer iso (⟺ identityʳ)
  }
  where
  id-coequalizer : IsCoequalizer (id {A}) id id
  id-coequalizer = record
    { equality   = Equiv.refl
    ; coequalize = λ {_} {h} _ → h
    ; universal  = ⟺ identityʳ
    ; unique     = λ eq → ⟺ (eq ○ identityʳ)
    }

-- In particular id is a cover.
id-RegularEpi : RegularEpi (id {A})
id-RegularEpi = IsIso⇒RegularEpi id-IsIso

-- Covers are left orthogonal to monos: a commuting square from a cover
-- to a mono has a (unique) diagonal filler.
cover-lift : ∀ {A B C D} {c : A ⇒ B} {m : C ⇒ D} {u : A ⇒ C} {v : B ⇒ D} →
             RegularEpi c → Mono m → m ∘ u ≈ v ∘ c →
             Σ[ d ∈ B ⇒ C ] (d ∘ c ≈ u × m ∘ d ≈ v)
cover-lift {c = c} {m} {u} {v} r m-mono sq =
  d , ⟺ C.universal , RegularEpi⇒Epi r (m ∘ d) v (begin
    (m ∘ d) ∘ c  ≈⟨ pullʳ (⟺ C.universal) ⟩
    m ∘ u        ≈⟨ sq ⟩
    v ∘ c        ∎)
  where
  module R = RegularEpi r
  module C = IsCoequalizer R.coequalizer
  u-eq : u ∘ R.h ≈ u ∘ R.g
  u-eq = m-mono _ _ (begin
    m ∘ u ∘ R.h  ≈⟨ extendʳ sq ⟩
    v ∘ c ∘ R.h  ≈⟨ refl⟩∘⟨ C.equality ⟩
    v ∘ c ∘ R.g  ≈˘⟨ extendʳ sq ⟩
    m ∘ u ∘ R.g  ∎)
  d : _ ⇒ _
  d = C.coequalize u-eq

-- In a regular category, extremal epis are regular: the image of an
-- extremal epi is all of its codomain.
ExtremalEpi⇒RegularEpi : ExtremalEpi f → RegularEpi f
ExtremalEpi⇒RegularEpi {f = f} ext = record
  { h = Construction.q-regular f .RegularEpi.h
  ; g = Construction.q-regular f .RegularEpi.g
  ; coequalizer = iso∘coequalizer (RegularEpi.coequalizer q-regular)
      (ExtremalEpi.extremal ext m-mono (⟺ m∘q)) (⟺ m∘q)
  }
  where open Construction f

-- Covers compose.
RegularEpi-∘ : RegularEpi f → RegularEpi g → RegularEpi (g ∘ f)
RegularEpi-∘ rf rg = ExtremalEpi⇒RegularEpi (ExtremalEpi-∘ (RegularEpi⇒ExtremalEpi rg) rf)

-- If g ∘ f is a cover, so is g.
RegularEpi-cancelʳ : RegularEpi (g ∘ f) → RegularEpi g
RegularEpi-cancelʳ r = ExtremalEpi⇒RegularEpi (ExtremalEpi-∘₂ (RegularEpi⇒ExtremalEpi r))

-- A cover that is also mono is an isomorphism.
RegularEpi∧Mono⇒Iso : RegularEpi f → Mono f → Σ[ i ∈ A ≅ B ] _≅_.from i ≈ f
RegularEpi∧Mono⇒Iso {f = f} r mono =
  record { from = f ; to = I.inv ; iso = I.iso } , Equiv.refl
  where module I = IsIso (ExtremalEpi+Mono⇒IsIso (RegularEpi⇒ExtremalEpi r) mono)
