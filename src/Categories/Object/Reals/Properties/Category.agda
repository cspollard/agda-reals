{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The category of real-number candidates, and the two reals as its
-- initial and terminal objects.
--
-- Objects of ℝ-Fields are Archimedean, Cauchy-complete ordered field
-- objects of 𝒞; morphisms are maps of ordered fields, equal when their
-- underlying arrows are. Maps into an Archimedean field are unique
-- (⇒-unique, given a rationals object), so the category is thin: a
-- preorder.
--
--   Cauchy reals   are initial  (cauchy-initial),
--   Dedekind reals are terminal (dedekind-terminal),
--
-- so each is unique up to unique isomorphism (agda-categories'
-- up-to-iso), and the comparison ℝᶜ ⇒ ℝᴰ is the unique arrow from the
-- initial to the terminal object (compare). Dedekind reals lie in the
-- category because Archimedean + Dedekind complete ⇒ Cauchy complete.
--
-- Conversely, given that each kind exists, any initial object is a
-- Cauchy reals object (initial⇒cauchy) and any terminal object a
-- Dedekind reals object (terminal⇒dedekind), by transport along the
-- isomorphism (Transport).
--
-- The comparison is monic in 𝒞 (compare-mono), as is every map of
-- ordered fields (hom-mono: tightness, and maps preserve #). Under
-- countable choice every Dedekind reals object is a Cauchy reals object
-- (dedekind⇒cauchyReals, via CountableChoice.choice⇒approximable), so
-- compare is an isomorphism (compare-iso).
--
-- Terminality of ℝᴰ holds among all Archimedean fields, and initiality
-- of ℝᶜ among the rationally Cauchy-complete ones (Uniqueness); the
-- category records the common setting.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Properties.Category
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)

import Categories.Object.Initial as Ini
import Categories.Object.Terminal as Ter
import Categories.Morphism as Mor

open import Categories.Object.OrderedField regular extensive
  using (cartesian; OrderedField; OrderedField⇒; CommutativeRing; id⇒ᴼ; _∘⇒ᴼ_; _≅ᴼ_)
open import Categories.Object.NumberObjects cartesian pnno
  using (IsRationals)
open import Categories.Object.Reals.Specification regular extensive pnno
  using (IsArchimedean; IsCauchyComplete; IsRationallyApproximable; IsDedekindComplete;
         CauchyReals; DedekindReals; cauchy⇒rationally)
open import Categories.Object.Reals.Properties.Uniqueness regular extensive pnno
  using (⇒-unique; toDedekind; fromCauchy; archimedean-dedekind⇒cauchy)
  renaming (isArchimedean to cauchy-archimedean)
open import Categories.Object.Reals.Properties.Transport regular extensive pnno
  using (approximable-transport; dedekind-transport)
open import Categories.Internal.Logic regular extensive using (⊩-resp-≈)
open import Categories.Internal.Sequence regular extensive pnno using (CountableChoice)
import Categories.Object.Reals.Properties.CountableChoice regular extensive pnno as CC
open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open Category 𝒞
open HomReasoning
open OrderedField⇒ using (arr)
open BinaryProducts (Cartesian.products cartesian) using (⟨⟩-cong₂)

------------------------------------------------------------------------
-- Maps of ordered fields are monic in 𝒞: if f x = f y, then x # y only
-- at initial stages (f preserves #, and # is irreflexive), so x = y by
-- tightness.

hom-mono : ∀ {F G : OrderedField} (f : OrderedField⇒ F G) → Mor.Mono 𝒞 (arr f)
hom-mono {F} {G} f x y eq = F.#-tight λ g p →
  G.#-irrefl (⊩-resp-≈ (⟨⟩-cong₂ Equiv.refl (sym-assoc ○ (⟺ eq ⟩∘⟨refl) ○ assoc))
                       (OrderedField⇒.preserves-# f p))
  where
  module F = OrderedField F
  module G = OrderedField G

------------------------------------------------------------------------
-- The category

-- An Archimedean, Cauchy-complete ordered field object.
record ℝ-Field : Set (o ⊔ ℓ ⊔ e) where
  field
    orderedField     : OrderedField
    isArchimedean    : IsArchimedean orderedField
    isCauchyComplete : IsCauchyComplete orderedField

open ℝ-Field

ℝ-Fields : Category (o ⊔ ℓ ⊔ e) (o ⊔ ℓ ⊔ e) e
ℝ-Fields = record
  { Obj       = ℝ-Field
  ; _⇒_       = λ F G → OrderedField⇒ (orderedField F) (orderedField G)
  ; _≈_       = λ f g → arr f ≈ arr g
  ; id        = id⇒ᴼ
  ; _∘_       = _∘⇒ᴼ_
  ; assoc     = assoc
  ; sym-assoc = sym-assoc
  ; identityˡ = identityˡ
  ; identityʳ = identityʳ
  ; identity² = identity²
  ; equiv     = record { refl = Equiv.refl ; sym = Equiv.sym ; trans = Equiv.trans }
  ; ∘-resp-≈  = ∘-resp-≈
  }

-- Arrows and their equality, named.
_⇒ᴿ_ : ℝ-Field → ℝ-Field → Set (o ⊔ ℓ ⊔ e)
_⇒ᴿ_ = Category._⇒_ ℝ-Fields


------------------------------------------------------------------------
-- The two reals

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  -- Thin: any two parallel arrows are equal (ℚ is dense in the target).
  thin : ∀ {F G : ℝ-Field} (f g : F ⇒ᴿ G) → arr f ≈ arr g
  thin {F} {G} f g = ⇒-unique isRationals (orderedField F) (orderedField G) (isArchimedean G) f g

  cauchyField : CauchyReals isRationals → ℝ-Field
  cauchyField R = record
    { orderedField     = CauchyReals.orderedField R
    ; isArchimedean    = cauchy-archimedean isRationals R
    ; isCauchyComplete = CauchyReals.isCauchyComplete R
    }

  dedekindField : DedekindReals isRationals → ℝ-Field
  dedekindField R = record
    { orderedField     = DedekindReals.orderedField R
    ; isArchimedean    = DedekindReals.isArchimedean R
    ; isCauchyComplete = archimedean-dedekind⇒cauchy isRationals (DedekindReals.orderedField R)
                           (DedekindReals.isArchimedean R) (DedekindReals.isDedekindComplete R)
    }

  -- the arrows out of ℝᶜ and into ℝᴰ
  fromCauchyᴿ : (R : CauchyReals isRationals) (F : ℝ-Field) → cauchyField R ⇒ᴿ F
  fromCauchyᴿ R F = fromCauchy isRationals R (orderedField F) (isArchimedean F)
                      (cauchy⇒rationally isRationals (orderedField F) (isCauchyComplete F))

  toDedekindᴿ : (R : DedekindReals isRationals) (F : ℝ-Field) → F ⇒ᴿ dedekindField R
  toDedekindᴿ R F = toDedekind isRationals R (orderedField F) (isArchimedean F)

  cauchy-initial : (R : CauchyReals isRationals) → Ini.IsInitial ℝ-Fields (cauchyField R)
  cauchy-initial R = record
    { !        = λ {F} → fromCauchyᴿ R F
    ; !-unique = λ {F} f → thin {cauchyField R} {F} (fromCauchyᴿ R F) f
    }

  dedekind-terminal : (R : DedekindReals isRationals) → Ter.IsTerminal ℝ-Fields (dedekindField R)
  dedekind-terminal R = record
    { !        = λ {F} → toDedekindᴿ R F
    ; !-unique = λ {F} f → thin {F} {dedekindField R} (toDedekindᴿ R F) f
    }

  -- Unique up to unique isomorphism
  cauchy-unique : (R S : CauchyReals isRationals) → Mor._≅_ ℝ-Fields (cauchyField R) (cauchyField S)
  cauchy-unique R S = Ini.up-to-iso ℝ-Fields (record { ⊥ = cauchyField R ; ⊥-is-initial = cauchy-initial R })
                                             (record { ⊥ = cauchyField S ; ⊥-is-initial = cauchy-initial S })

  dedekind-unique : (R S : DedekindReals isRationals) → Mor._≅_ ℝ-Fields (dedekindField R) (dedekindField S)
  dedekind-unique R S = Ter.up-to-iso ℝ-Fields (record { ⊤ = dedekindField R ; ⊤-is-terminal = dedekind-terminal R })
                                               (record { ⊤ = dedekindField S ; ⊤-is-terminal = dedekind-terminal S })

  -- The comparison: the unique arrow from the initial to the terminal object.
  compare : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
            cauchyField C ⇒ᴿ dedekindField D
  compare C D = Ini.IsInitial.! (cauchy-initial C) {dedekindField D}

  compare-unique : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
                   (f : cauchyField C ⇒ᴿ dedekindField D) →
                   arr (compare C D) ≈ arr f
  compare-unique C D = Ini.IsInitial.!-unique (cauchy-initial C) {dedekindField D}

  -- … which is also the arrow given by terminality of ℝᴰ.
  compare-terminal : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
                     arr (compare C D) ≈ arr (Ter.IsTerminal.! (dedekind-terminal D) {cauchyField C})
  compare-terminal C D = compare-unique C D (Ter.IsTerminal.! (dedekind-terminal D) {cauchyField C})

  ----------------------------------------------------------------------
  -- Conversely: initial and terminal objects are the two reals.
  --
  -- Given that Cauchy (resp. Dedekind) reals exist, any initial (resp.
  -- terminal) object of ℝ-Fields is isomorphic to them, and rational
  -- approximability (resp. Dedekind completeness) transports along the
  -- isomorphism (Transport). With cauchy-initial and dedekind-terminal,
  -- this characterises the two reals within ℝ-Fields.

  -- Two arrows back and forth in a thin category are inverse.
  thin-iso : ∀ {F G : ℝ-Field} → F ⇒ᴿ G → G ⇒ᴿ F → orderedField F ≅ᴼ orderedField G
  thin-iso {F} {G} f g = record
    { from = f
    ; to   = g
    ; isoˡ = thin {F} {F} (g ∘⇒ᴼ f) id⇒ᴼ
    ; isoʳ = thin {G} {G} (f ∘⇒ᴼ g) id⇒ᴼ
    }

  initial⇒approximable : (R : CauchyReals isRationals) (I : ℝ-Field) → Ini.IsInitial ℝ-Fields I →
                         IsRationallyApproximable isRationals (orderedField I)
  initial⇒approximable R I ini =
    approximable-transport (thin-iso {cauchyField R} {I} (fromCauchyᴿ R I) (Ini.IsInitial.! ini {cauchyField R}))
      isRationals (CauchyReals.isRationallyApproximable R)

  initial⇒cauchy : (R : CauchyReals isRationals) (I : ℝ-Field) → Ini.IsInitial ℝ-Fields I →
                   CauchyReals isRationals
  initial⇒cauchy R I ini = record
    { orderedField             = orderedField I
    ; isCauchyComplete         = isCauchyComplete I
    ; isRationallyApproximable = initial⇒approximable R I ini
    }

  terminal⇒dedekindComplete : (D : DedekindReals isRationals) (T : ℝ-Field) → Ter.IsTerminal ℝ-Fields T →
                              IsDedekindComplete isRationals (orderedField T)
  terminal⇒dedekindComplete D T ter =
    dedekind-transport (thin-iso {dedekindField D} {T} (Ter.IsTerminal.! ter {dedekindField D}) (toDedekindᴿ D T))
      isRationals (DedekindReals.isDedekindComplete D)

  terminal⇒dedekind : (D : DedekindReals isRationals) (T : ℝ-Field) → Ter.IsTerminal ℝ-Fields T →
                      DedekindReals isRationals
  terminal⇒dedekind D T ter = record
    { orderedField       = orderedField T
    ; isArchimedean      = isArchimedean T
    ; isDedekindComplete = terminal⇒dedekindComplete D T ter
    }

  ----------------------------------------------------------------------
  -- The comparison is monic, and an isomorphism under countable choice.

  compare-mono : (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
                 Mor.Mono 𝒞 (arr (compare C D))
  compare-mono C D = hom-mono (compare C D)

  -- Countable choice makes a Dedekind reals object rationally
  -- approximable, hence a Cauchy reals object.
  dedekind⇒cauchyReals : CountableChoice → DedekindReals isRationals → CauchyReals isRationals
  dedekind⇒cauchyReals cc D = record
    { orderedField             = DedekindReals.orderedField D
    ; isCauchyComplete         = isCauchyComplete (dedekindField D)
    ; isRationallyApproximable = CC.choice⇒approximable isRationals (DedekindReals.orderedField D)
                                   cc (DedekindReals.isArchimedean D)
    }

  -- Then ℝᴰ is initial too, and the arrow back makes compare an iso.
  compare-iso : CountableChoice → (C : CauchyReals isRationals) (D : DedekindReals isRationals) →
                Mor.IsIso ℝ-Fields {cauchyField C} {dedekindField D} (compare C D)
  compare-iso cc C D = record
    { inv = back
    ; iso = record
      { isoˡ = thin {cauchyField C} {cauchyField C} (back ∘⇒ᴼ compare C D) id⇒ᴼ
      ; isoʳ = thin {dedekindField D} {dedekindField D} (compare C D ∘⇒ᴼ back) id⇒ᴼ
      }
    }
    where
    back : dedekindField D ⇒ᴿ cauchyField C
    back = fromCauchyᴿ (dedekind⇒cauchyReals cc D) (cauchyField C)
