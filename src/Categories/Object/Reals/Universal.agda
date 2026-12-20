{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Reals objects by universal property.
--
-- Headline characterisations of RationallyCauchyReals, CauchyReals,
-- and DedekindReals using universal properties in the categories of
-- Archimedean (and rationally / fully Cauchy-complete) ordered field
-- objects of 𝒞:
--
--   Arch-Fields   Archimedean ordered field objects in 𝒞
--   ℝℚ-Fields     Archimedean, rationally Cauchy-complete ordered fields
--   ℝ-Fields      Archimedean, Cauchy-complete ordered field objects
--                 (imported from Properties.Category)
--
--   RationallyCauchyRealsᵁ  an ℝℚ-Field that is initial in ℝℚ-Fields
--   CauchyRealsᵁ            an ℝ-Field that is initial in ℝ-Fields
--   DedekindRealsᵁ          an Arch-Field that is terminal in Arch-Fields
--
-- All three categories are thin (Uniqueness.⇒-unique only requires the
-- target to be Archimedean).
--
-- Universe caveat:
--   Inside a fixed category 𝒞 : Category o ℓ e there is NO universe
--   jump: Arch-Field, ℝℚ-Field, ℝ-Field, their categories, CauchyReals,
--   RationallyCauchyReals, DedekindReals, Ini.IsInitial, and
--   Ter.IsTerminal all live at Set (o ⊔ ℓ ⊔ e), because cuts are
--   subobjects Sub (Γ ×ᶜ ℚ) in the ambient category rather than
--   external predicates in a higher universe.
--
--   The universe jump occurs only in the external model Setoids 0ℓ 0ℓ:
--   cuts are predicates ℚ → Set₀, which live in Set₁, so ℝᴰ is not an
--   object of Setoids 0ℓ 0ℓ (only of Setoids (suc 0ℓ) _ or a category
--   with PowerObject ℚ such as a topos). On the stdlib side,
--   Data.Real.Specification keeps the predicate form at Set (a ⊔ suc ℓ₃).
--
-- Existence-free converses live in:
--   Categories.Object.Reals.Universal.FromConstruction
--   Categories.Object.Reals.Universal.Subfield
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Object.Reals.Universal
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where

open import Level using (_⊔_)

import Categories.Object.Initial as Ini
import Categories.Object.Terminal as Ter

open import Categories.Object.OrderedField regular extensive
  using (cartesian; OrderedField; OrderedField⇒; CommutativeRing; id⇒ᴼ; _∘⇒ᴼ_; _≅ᴼ_)
open import Categories.Object.NumberObjects cartesian pnno
  using (IsRationals)
open import Categories.Object.Reals.Specification regular extensive pnno
  using (IsArchimedean; IsCauchyComplete; IsRationallyApproximable; IsRationallyCauchyComplete;
         IsDedekindComplete; CauchyReals; DedekindReals; cauchy⇒rationally)
open import Categories.Object.Reals.Properties.Uniqueness regular extensive pnno
  using (⇒-unique; toDedekind; approximable⇒archimedean; archimedean-dedekind⇒cauchy)
open import Categories.Object.Reals.Properties.Transport regular extensive pnno
  using (approximable-transport; dedekind-transport)
import Categories.Object.Reals.Properties.Cauchy regular extensive pnno as PC
open import Categories.Object.Reals.Properties.Category regular extensive pnno
  using (ℝ-Field; ℝ-Fields; cauchyField; dedekindField; cauchy-initial;
         initial⇒cauchy; terminal⇒dedekind)

open Category 𝒞
open OrderedField⇒ using (arr)

------------------------------------------------------------------------
-- The category of Archimedean ordered field objects

record Arch-Field : Set (o ⊔ ℓ ⊔ e) where
  field
    orderedField  : OrderedField
    isArchimedean : IsArchimedean orderedField

Arch-Fields : Category (o ⊔ ℓ ⊔ e) (o ⊔ ℓ ⊔ e) e
Arch-Fields = record
  { Obj       = Arch-Field
  ; _⇒_       = λ F G → OrderedField⇒ (Arch-Field.orderedField F) (Arch-Field.orderedField G)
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

-- Forget Cauchy completeness: every ℝ-Field is an Arch-Field.
toArchField : ℝ-Field → Arch-Field
toArchField F = record
  { orderedField  = ℝ-Field.orderedField F
  ; isArchimedean = ℝ-Field.isArchimedean F
  }

------------------------------------------------------------------------
-- Universal-property bundles and headline equivalences

module _ {ℚ : CommutativeRing} (isRationals : IsRationals ℚ) where

  -- Arch-Fields is thin (density of ℚ in the target).
  arch-thin : ∀ {F G : Arch-Field} (f g : Category._⇒_ Arch-Fields F G) → arr f ≈ arr g
  arch-thin {F} {G} f g =
    ⇒-unique isRationals (Arch-Field.orderedField F) (Arch-Field.orderedField G)
             (Arch-Field.isArchimedean G) f g

  arch-thin-iso : ∀ {F G : Arch-Field} →
                  Category._⇒_ Arch-Fields F G →
                  Category._⇒_ Arch-Fields G F →
                  Arch-Field.orderedField F ≅ᴼ Arch-Field.orderedField G
  arch-thin-iso {F} {G} f g = record
    { from = f
    ; to   = g
    ; isoˡ = arch-thin {F} {F} (g ∘⇒ᴼ f) id⇒ᴼ
    ; isoʳ = arch-thin {G} {G} (f ∘⇒ᴼ g) id⇒ᴼ
    }

  ----------------------------------------------------------------------
  -- The choice-free rational Cauchy-complete layer

  record ℝℚ-Field : Set (o ⊔ ℓ ⊔ e) where
    field
      orderedField               : OrderedField
      isArchimedean              : IsArchimedean orderedField
      isRationallyCauchyComplete : IsRationallyCauchyComplete isRationals orderedField

  ℝℚ-Fields : Category (o ⊔ ℓ ⊔ e) (o ⊔ ℓ ⊔ e) e
  ℝℚ-Fields = record
    { Obj       = ℝℚ-Field
    ; _⇒_       = λ F G → OrderedField⇒ (ℝℚ-Field.orderedField F) (ℝℚ-Field.orderedField G)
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

  toℝℚ-Field : ℝ-Field → ℝℚ-Field
  toℝℚ-Field F = record
    { orderedField               = ℝ-Field.orderedField F
    ; isArchimedean              = ℝ-Field.isArchimedean F
    ; isRationallyCauchyComplete = cauchy⇒rationally isRationals (ℝ-Field.orderedField F)
                                     (ℝ-Field.isCauchyComplete F)
    }

  ℝℚ-thin : ∀ {F G : ℝℚ-Field} (f g : Category._⇒_ ℝℚ-Fields F G) → arr f ≈ arr g
  ℝℚ-thin {F} {G} f g =
    ⇒-unique isRationals (ℝℚ-Field.orderedField F) (ℝℚ-Field.orderedField G)
             (ℝℚ-Field.isArchimedean G) f g

  ℝℚ-thin-iso : ∀ {F G : ℝℚ-Field} →
                Category._⇒_ ℝℚ-Fields F G →
                Category._⇒_ ℝℚ-Fields G F →
                ℝℚ-Field.orderedField F ≅ᴼ ℝℚ-Field.orderedField G
  ℝℚ-thin-iso {F} {G} f g = record
    { from = f
    ; to   = g
    ; isoˡ = ℝℚ-thin {F} {F} (g ∘⇒ᴼ f) id⇒ᴼ
    ; isoʳ = ℝℚ-thin {G} {G} (f ∘⇒ᴼ g) id⇒ᴼ
    }

  -- Predicate bundle for rationally Cauchy-complete reals (no CountableChoice needed).
  record RationallyCauchyReals : Set (o ⊔ ℓ ⊔ e) where
    field
      orderedField               : OrderedField
      isRationallyCauchyComplete : IsRationallyCauchyComplete isRationals orderedField
      isRationallyApproximable   : IsRationallyApproximable isRationals orderedField

    isArchimedean : IsArchimedean orderedField
    isArchimedean = approximable⇒archimedean isRationals orderedField isRationallyApproximable

    open OrderedField orderedField public

  rationallyCauchyField : RationallyCauchyReals → ℝℚ-Field
  rationallyCauchyField R = record
    { orderedField               = RationallyCauchyReals.orderedField R
    ; isArchimedean              = RationallyCauchyReals.isArchimedean R
    ; isRationallyCauchyComplete = RationallyCauchyReals.isRationallyCauchyComplete R
    }

  -- Universal-property bundle: initial among Archimedean rationally Cauchy-complete fields.
  record RationallyCauchyRealsᵁ : Set (o ⊔ ℓ ⊔ e) where
    field
      fieldℚ    : ℝℚ-Field
      isInitial : Ini.IsInitial ℝℚ-Fields fieldℚ

    open ℝℚ-Field fieldℚ public

  rationallyCauchy⇒universal : RationallyCauchyReals → RationallyCauchyRealsᵁ
  rationallyCauchy⇒universal R = record
    { fieldℚ    = rationallyCauchyField R
    ; isInitial = record
      { !        = λ {F} → PC.fromCauchy isRationals
                             (RationallyCauchyReals.orderedField R)
                             (RationallyCauchyReals.isArchimedean R)
                             (RationallyCauchyReals.isRationallyApproximable R)
                             (ℝℚ-Field.orderedField F)
                             (ℝℚ-Field.isArchimedean F)
                             (ℝℚ-Field.isRationallyCauchyComplete F)
      ; !-unique = λ {F} f → ℝℚ-thin {rationallyCauchyField R} {F}
                               (PC.fromCauchy isRationals
                                 (RationallyCauchyReals.orderedField R)
                                 (RationallyCauchyReals.isArchimedean R)
                                 (RationallyCauchyReals.isRationallyApproximable R)
                                 (ℝℚ-Field.orderedField F)
                                 (ℝℚ-Field.isArchimedean F)
                                 (ℝℚ-Field.isRationallyCauchyComplete F))
                               f
      }
    }

  universal⇒rationallyCauchy-with : RationallyCauchyReals → RationallyCauchyRealsᵁ →
                                    RationallyCauchyReals
  universal⇒rationallyCauchy-with R U = record
    { orderedField               = RationallyCauchyRealsᵁ.orderedField U
    ; isRationallyCauchyComplete = RationallyCauchyRealsᵁ.isRationallyCauchyComplete U
    ; isRationallyApproximable   = approximable-transport
                                     (ℝℚ-thin-iso {rationallyCauchyField R} {RationallyCauchyRealsᵁ.fieldℚ U}
                                       (PC.fromCauchy isRationals
                                         (RationallyCauchyReals.orderedField R)
                                         (RationallyCauchyReals.isArchimedean R)
                                         (RationallyCauchyReals.isRationallyApproximable R)
                                         (RationallyCauchyRealsᵁ.orderedField U)
                                         (RationallyCauchyRealsᵁ.isArchimedean U)
                                         (RationallyCauchyRealsᵁ.isRationallyCauchyComplete U))
                                       (Ini.IsInitial.! (RationallyCauchyRealsᵁ.isInitial U)
                                         {rationallyCauchyField R}))
                                     isRationals
                                     (RationallyCauchyReals.isRationallyApproximable R)
    }

  ----------------------------------------------------------------------
  -- Universal-property definitions

  -- Cauchy reals: initial among Archimedean Cauchy-complete ordered fields.
  record CauchyRealsᵁ : Set (o ⊔ ℓ ⊔ e) where
    field
      fieldℝ    : ℝ-Field
      isInitial : Ini.IsInitial ℝ-Fields fieldℝ

    open ℝ-Field fieldℝ public

  -- Dedekind reals: terminal among Archimedean ordered fields.
  record DedekindRealsᵁ : Set (o ⊔ ℓ ⊔ e) where
    field
      fieldᴬ     : Arch-Field
      isTerminal : Ter.IsTerminal Arch-Fields fieldᴬ

    open Arch-Field fieldᴬ public

  ----------------------------------------------------------------------
  -- Predicate bundle ⇒ universal property (no extra structure on 𝒞)

  cauchy⇒universal : CauchyReals isRationals → CauchyRealsᵁ
  cauchy⇒universal R = record
    { fieldℝ    = cauchyField isRationals R
    ; isInitial = cauchy-initial isRationals R
    }

  dedekindArchField : DedekindReals isRationals → Arch-Field
  dedekindArchField D = record
    { orderedField  = DedekindReals.orderedField D
    ; isArchimedean = DedekindReals.isArchimedean D
    }

  dedekind⇒universal : DedekindReals isRationals → DedekindRealsᵁ
  dedekind⇒universal D = record
    { fieldᴬ     = dedekindArchField D
    ; isTerminal = record
      { !        = λ {F} → toDedekind isRationals D (Arch-Field.orderedField F) (Arch-Field.isArchimedean F)
      ; !-unique = λ {F} f → arch-thin {F} {dedekindArchField D}
                               (toDedekind isRationals D (Arch-Field.orderedField F) (Arch-Field.isArchimedean F)) f
      }
    }

  -- Terminality in Arch-Fields implies terminality in ℝ-Fields
  -- (whenever the terminal object is Cauchy complete, e.g. from dedekindField).
  dedekindᵁ⇒terminalℝ : (D : DedekindRealsᵁ) →
                        (cc : IsCauchyComplete (DedekindRealsᵁ.orderedField D)) →
                        Ter.IsTerminal ℝ-Fields (record
                          { orderedField     = DedekindRealsᵁ.orderedField D
                          ; isArchimedean    = DedekindRealsᵁ.isArchimedean D
                          ; isCauchyComplete = cc
                          })
  dedekindᵁ⇒terminalℝ D cc = record
    { !        = λ {F} → Ter.IsTerminal.! (DedekindRealsᵁ.isTerminal D) {toArchField F}
    ; !-unique = λ {F} f → Ter.IsTerminal.!-unique (DedekindRealsᵁ.isTerminal D) {toArchField F} f
    }

  ----------------------------------------------------------------------
  -- Universal property ⇒ predicate bundle (existence-assisted forms)
  --
  -- Given an existing witness of the predicate bundle, transport along
  -- the unique isomorphism recovers the predicate bundle immediately.

  universal⇒cauchy-with : CauchyReals isRationals → CauchyRealsᵁ → CauchyReals isRationals
  universal⇒cauchy-with R U =
    initial⇒cauchy isRationals R (CauchyRealsᵁ.fieldℝ U) (CauchyRealsᵁ.isInitial U)

  universal⇒dedekindℝ-with : DedekindReals isRationals →
                             (T : ℝ-Field) → Ter.IsTerminal ℝ-Fields T →
                             DedekindReals isRationals
  universal⇒dedekindℝ-with = terminal⇒dedekind isRationals

  universal⇒dedekind-with : DedekindReals isRationals → DedekindRealsᵁ → DedekindReals isRationals
  universal⇒dedekind-with D U = record
    { orderedField       = DedekindRealsᵁ.orderedField U
    ; isArchimedean      = DedekindRealsᵁ.isArchimedean U
    ; isDedekindComplete = dedekind-transport
                             (arch-thin-iso {dedekindArchField D} {DedekindRealsᵁ.fieldᴬ U}
                               (Ter.IsTerminal.! (DedekindRealsᵁ.isTerminal U) {dedekindArchField D})
                               (toDedekind isRationals D (DedekindRealsᵁ.orderedField U)
                                           (DedekindRealsᵁ.isArchimedean U)))
                             isRationals
                             (DedekindReals.isDedekindComplete D)
    }
