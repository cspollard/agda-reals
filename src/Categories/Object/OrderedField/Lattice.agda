{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Binary maxima, minima and absolute values in an ordered field object
-- (Troelstra–van Dalen, Constructivism in Mathematics 5.4; Bishop–
-- Bridges, Constructive Analysis ch. 2; HoTT book Def. 11.2.7 and
-- §11.3.3).
--
-- A Heyting field need not have maxima, so they are structure, given by
-- a universal property (extrinsically): a morphism max : F × F ⇒ F is a
-- maximum when, at every stage,
--
--   max x y < z  ⇔  x < z ∧ y < z
--   z < max x y  ⇔  z < x ∨ z < y          (∨ on a binary cover)
--
-- It is unique when it exists (max-unique). The Dedekind reals have one
-- (Reals.Properties.MaxDedekind: the cut L_x ∪ L_y, U_x ∩ U_y), and so
-- do the Cauchy reals (Reals.Properties.MaxCauchy: a limit of maxima of
-- rational approximations).
--
-- Derived: min x y = − max (− x) (− y), with the dual property;
-- |x| = max x (− x), with |x| < ε ⇔ −ε < x < ε, the triangle
-- inequality, and the distance |x − y|.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
import Categories.Object.OrderedField as OF

module Categories.Object.OrderedField.Lattice
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (F : OF.OrderedField regular extensive) where

open import Level using (_⊔_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
import Algebra.Properties.Ring as RingProperties

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian)
open import Categories.Object.OrderedField.Properties regular extensive
  using (≤-resp-≈; +-monoʳ-≤; +-mono-≤; neg-<; neg-<⁻; neg-≤; neg-≤⁻; neg-pos; pos-neg)
open import Categories.Morphism.Reasoning 𝒞 using (pullʳ; pullˡ)
import Reals.RingSolver as RingSolver

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; π₁; π₂; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; η; _⁂_; ⁂∘⟨⟩) renaming (_×_ to _×ᶜ_)
open BinaryCover using (e₁; e₂)
open OF.OrderedField F

private
  variable
    Γ Δ : Obj

  module H (Γ : Obj) = CommutativeRingᴬ (homRing Γ)
  module HP (Γ : Obj) = RingProperties (CommutativeRingᴬ.ring (homRing Γ))
  module RS (Γ : Obj) = RingSolver (homRing Γ)

  -- Reassociating a restriction of a restriction.
  <-assoc : ∀ {D E} {a b : Γ ⇒ Carrier} {g : D ⇒ Γ} {h : E ⇒ D} →
            (a ∘ g) ∘ h < (b ∘ g) ∘ h → a ∘ g ∘ h < b ∘ g ∘ h
  <-assoc = <-resp-≈ assoc assoc

------------------------------------------------------------------------
-- Disjunctions of strict inequalities, on a binary cover

-- a < b ∨ c < d
_<_∨_<_ : (a b c d : Γ ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
_<_∨_<_ {Γ} a b c d = Σ[ k ∈ BinaryCover Γ ] (a ∘ e₁ k < b ∘ e₁ k × c ∘ e₂ k < d ∘ e₂ k)

infix 4 _<_∨_<_

------------------------------------------------------------------------
-- The universal property

record IsMax (max : Carrier ×ᶜ Carrier ⇒ Carrier) : Set (o ⊔ ℓ ⊔ e) where
  field
    max-< : ∀ {Γ} {x y z : Γ ⇒ Carrier} → max ∘ ⟨ x , y ⟩ < z ⇔ (x < z × y < z)
    <-max : ∀ {Γ} {x y z : Γ ⇒ Carrier} → z < max ∘ ⟨ x , y ⟩ ⇔ (z < x ∨ z < y)

record IsMin (min : Carrier ×ᶜ Carrier ⇒ Carrier) : Set (o ⊔ ℓ ⊔ e) where
  field
    <-min : ∀ {Γ} {x y z : Γ ⇒ Carrier} → z < min ∘ ⟨ x , y ⟩ ⇔ (z < x × z < y)
    min-< : ∀ {Γ} {x y z : Γ ⇒ Carrier} → min ∘ ⟨ x , y ⟩ < z ⇔ (x < z ∨ y < z)

-- Maxima are unique.
private
  -- m ≤ m′ pointwise, for maxima m and m′.
  max-≤-max : ∀ {m m′} → IsMax m → IsMax m′ → ∀ {Γ} (x y : Γ ⇒ Carrier) → m ∘ ⟨ x , y ⟩ ≤ m′ ∘ ⟨ x , y ⟩
  max-≤-max {m} {m′} M M′ x y = mk≤ λ {Δ} g p →
    let (c , l , r) = to (IsMax.<-max M) (<-resp-≈ (pullʳ ⟨⟩∘) (pullʳ ⟨⟩∘) p)
    in initial-glue c (<-irrefl (proj₁ (to (IsMax.max-< M′) (<-resp-≈ (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ assoc assoc)) assoc l))))
                      (<-irrefl (proj₂ (to (IsMax.max-< M′) (<-resp-≈ (pullʳ ⟨⟩∘ ○ (refl⟩∘⟨ ⟨⟩-cong₂ assoc assoc)) assoc r))))

max-unique : ∀ {m m′} → IsMax m → IsMax m′ → m ≈ m′
max-unique {m} {m′} M M′ = begin
  m                     ≈⟨ η-id ⟨
  m ∘ ⟨ π₁ , π₂ ⟩       ≈⟨ ≤-antisym (max-≤-max M M′ π₁ π₂) (max-≤-max M′ M π₁ π₂) ⟩
  m′ ∘ ⟨ π₁ , π₂ ⟩      ≈⟨ η-id ⟩
  m′                    ∎
  where
  η-id : ∀ {X} {f : Carrier ×ᶜ Carrier ⇒ X} → f ∘ ⟨ π₁ , π₂ ⟩ ≈ f
  η-id = (refl⟩∘⟨ η) ○ identityʳ

------------------------------------------------------------------------
-- The upper half suffices: z < max x y ⇔ z < x ∨ z < y follows from
-- max-< by cotransitivity (z < x, or x < max; then z < y, or y < max,
-- and x, y < max forces max < max).

private
  -- a < b ∨ c < d as a subobject, at ⟨ ⟨ a , b ⟩ , ⟨ c , d ⟩ ⟩
  Orₛ : Sub ((Carrier ×ᶜ Carrier) ×ᶜ (Carrier ×ᶜ Carrier))
  Orₛ = π₁ ^* <ₛ ∨ₛ π₂ ^* <ₛ

  pt : (a b c d : Γ ⇒ Carrier) → Γ ⇒ (Carrier ×ᶜ Carrier) ×ᶜ (Carrier ×ᶜ Carrier)
  pt a b c d = ⟨ ⟨ a , b ⟩ , ⟨ c , d ⟩ ⟩

  pt-∘ : ∀ {a b c d : Γ ⇒ Carrier} (h : Δ ⇒ Γ) → pt a b c d ∘ h ≈ pt (a ∘ h) (b ∘ h) (c ∘ h) (d ∘ h)
  pt-∘ h = ⟨⟩∘ ○ ⟨⟩-cong₂ ⟨⟩∘ ⟨⟩∘

  or₁ : ∀ {a b c d : Γ ⇒ Carrier} → a < b → pt a b c d ⊩ Orₛ
  or₁ p = ⊩-∨₁ {φ = π₁ ^* <ₛ} {π₂ ^* <ₛ} (from (⊩-^* π₁ {<ₛ}) (⊩-resp-≈ {φ = <ₛ} (⟺ project₁) p))

  or₂ : ∀ {a b c d : Γ ⇒ Carrier} → c < d → pt a b c d ⊩ Orₛ
  or₂ p = ⊩-∨₂ {φ = π₁ ^* <ₛ} {π₂ ^* <ₛ} (from (⊩-^* π₂ {<ₛ}) (⊩-resp-≈ {φ = <ₛ} (⟺ project₂) p))

  or-out : ∀ {a b c d : Γ ⇒ Carrier} → pt a b c d ⊩ Orₛ → a < b ∨ c < d
  or-out {a = a} {b} {c} {d} m =
    let (k , l , r) = to (⊩-∨ {a = pt a b c d} {π₁ ^* <ₛ} {π₂ ^* <ₛ}) m
    in k , ⊩-resp-≈ {φ = <ₛ} (pullˡ project₁ ○ ⟨⟩∘) (to (⊩-^* π₁ {<ₛ}) l)
         , ⊩-resp-≈ {φ = <ₛ} (pullˡ project₂ ○ ⟨⟩∘) (to (⊩-^* π₂ {<ₛ}) r)

  glue-or : ∀ {a b c d : Γ ⇒ Carrier} (k : BinaryCover Γ) →
            pt (a ∘ e₁ k) (b ∘ e₁ k) (c ∘ e₁ k) (d ∘ e₁ k) ⊩ Orₛ →
            pt (a ∘ e₂ k) (b ∘ e₂ k) (c ∘ e₂ k) (d ∘ e₂ k) ⊩ Orₛ → pt a b c d ⊩ Orₛ
  glue-or k p q = ⊩-glue {φ = Orₛ} k (⊩-resp-≈ {φ = Orₛ} (⟺ (pt-∘ (e₁ k))) p)
                                     (⊩-resp-≈ {φ = Orₛ} (⟺ (pt-∘ (e₂ k))) q)

module _ {m : Carrier ×ᶜ Carrier ⇒ Carrier}
         (max-<′ : ∀ {Γ} {x y z : Γ ⇒ Carrier} → m ∘ ⟨ x , y ⟩ < z ⇔ (x < z × y < z)) where
  private
    -- x, y ≤ m x y, at every stage h
    eqm : ∀ {x y : Γ ⇒ Carrier} (h : Δ ⇒ Γ) {D} (g : D ⇒ Δ) →
          ((m ∘ ⟨ x , y ⟩) ∘ h) ∘ g ≈ m ∘ ⟨ (x ∘ h) ∘ g , (y ∘ h) ∘ g ⟩
    eqm h g = (pullʳ ⟨⟩∘ ⟩∘⟨refl) ○ pullʳ ⟨⟩∘

    belowˡ : ∀ {x y : Γ ⇒ Carrier} (h : Δ ⇒ Γ) → x ∘ h ≤ (m ∘ ⟨ x , y ⟩) ∘ h
    belowˡ h = mk≤ λ g p → <-irrefl (proj₁ (to max-<′ (<-resp-≈ (eqm h g) refl p)))

    belowʳ : ∀ {x y : Γ ⇒ Carrier} (h : Δ ⇒ Γ) → y ∘ h ≤ (m ∘ ⟨ x , y ⟩) ∘ h
    belowʳ h = mk≤ λ g p → <-irrefl (proj₂ (to max-<′ (<-resp-≈ (eqm h g) refl p)))

    fwd : ∀ {Γ} {x y z : Γ ⇒ Carrier} → z < m ∘ ⟨ x , y ⟩ → z < x ∨ z < y
    fwd {Γ} {x} {y} {z} p = or-out (go (<-cotrans p x))
      where
      M = m ∘ ⟨ x , y ⟩
      go : Σ[ b ∈ BinaryCover Γ ] (z ∘ e₁ b < x ∘ e₁ b × x ∘ e₂ b < M ∘ e₂ b) → pt z x z y ⊩ Orₛ
      go (b , l , r) = glue-or b (or₁ l) (go′ (<-cotrans (<-stable (e₂ b) p) (y ∘ e₂ b)))
        where
        B = e₂ b
        go′ : Σ[ b′ ∈ BinaryCover _ ] ((z ∘ B) ∘ e₁ b′ < (y ∘ B) ∘ e₁ b′ × (y ∘ B) ∘ e₂ b′ < (M ∘ B) ∘ e₂ b′) →
              pt (z ∘ B) (x ∘ B) (z ∘ B) (y ∘ B) ⊩ Orₛ
        go′ (b′ , l′ , r′) = glue-or b′ (or₂ l′) (⊩-initial (<-irrefl (<-resp-≈ eqM refl
          (from max-<′ (<-stable (e₂ b′) r , r′)))))
          where
          eqM : m ∘ ⟨ (x ∘ B) ∘ e₂ b′ , (y ∘ B) ∘ e₂ b′ ⟩ ≈ (M ∘ B) ∘ e₂ b′
          eqM = ⟺ ((pullʳ ⟨⟩∘ ⟩∘⟨refl) ○ pullʳ ⟨⟩∘)

    bwd : ∀ {Γ} {x y z : Γ ⇒ Carrier} → z < x ∨ z < y → z < m ∘ ⟨ x , y ⟩
    bwd {x = x} {y} {z} (k , l , r) = glue⟨⟩ {φ = <ₛ} k
      (<-≤-trans l (belowˡ (e₁ k))) (<-≤-trans r (belowʳ (e₂ k)))

  mkIsMax : IsMax m
  mkIsMax = record { max-< = max-<′ ; <-max = mk⇔ fwd bwd }

------------------------------------------------------------------------
-- The property at a single pair: m is a maximum of x and y. It is
-- unique, stable and local, so local maxima descend (MaxDedekind).

IsMaxOf : (x y m : Γ ⇒ Carrier) → Set (o ⊔ ℓ ⊔ e)
IsMaxOf {Γ} x y m = ∀ {Δ} (g : Δ ⇒ Γ) (z : Δ ⇒ Carrier) → m ∘ g < z ⇔ (x ∘ g < z × y ∘ g < z)

module _ {x y m : Γ ⇒ Carrier} where
  maxOf-resp : ∀ {x′ y′ m′} → x ≈ x′ → y ≈ y′ → m ≈ m′ → IsMaxOf x y m → IsMaxOf x′ y′ m′
  maxOf-resp ex ey em M g z = mk⇔
    (λ p → let (a , b) = to (M g z) (<-resp-≈ (⟺ em ⟩∘⟨refl) refl p)
           in <-resp-≈ (ex ⟩∘⟨refl) refl a , <-resp-≈ (ey ⟩∘⟨refl) refl b)
    (λ (a , b) → <-resp-≈ (em ⟩∘⟨refl) refl
       (from (M g z) (<-resp-≈ (⟺ ex ⟩∘⟨refl) refl a , <-resp-≈ (⟺ ey ⟩∘⟨refl) refl b)))

  maxOf-stable : IsMaxOf x y m → (h : Δ ⇒ Γ) → IsMaxOf (x ∘ h) (y ∘ h) (m ∘ h)
  maxOf-stable M h g z = mk⇔
    (λ p → let (a , b) = to (M (h ∘ g) z) (<-resp-≈ assoc refl p)
           in <-resp-≈ sym-assoc refl a , <-resp-≈ sym-assoc refl b)
    (λ (a , b) → <-resp-≈ sym-assoc refl (from (M (h ∘ g) z) (<-resp-≈ assoc refl a , <-resp-≈ assoc refl b)))

  maxOf-unique : ∀ {m′} → IsMaxOf x y m → IsMaxOf x y m′ → m ≈ m′
  maxOf-unique {m′} M M′ = ≤-antisym (le M M′) (le M′ M)
    where
    le : ∀ {a b} → IsMaxOf x y a → IsMaxOf x y b → a ≤ b
    le {a} {b} A B = mk≤ λ g p → <-irrefl (from (A g (a ∘ g)) (to (B g (a ∘ g)) p))

  maxOf-local : (c : Cover Γ) → IsMaxOf (x ∘ Cover.cover c) (y ∘ Cover.cover c) (m ∘ Cover.cover c) →
                IsMaxOf x y m
  maxOf-local c M {Δ} g z = go (pullback-cover c g)
    where
    C = Cover.cover c
    go : Σ[ d ∈ Cover Δ ] Σ[ k ∈ Cover.Γ′ d ⇒ Cover.Γ′ c ] g ∘ Cover.cover d ≈ C ∘ k →
         m ∘ g < z ⇔ (x ∘ g < z × y ∘ g < z)
    go (d , k , sq) = mk⇔
      (λ p → let (a , b) = to (M k (z ∘ D)) (<-resp-≈ (⟺ (eq m)) refl (<-stable D p))
             in loc (<-resp-≈ (eq x) refl a) , loc (<-resp-≈ (eq y) refl b))
      (λ (a , b) → loc (<-resp-≈ (eq m) refl
         (from (M k (z ∘ D)) (<-resp-≈ (⟺ (eq x)) refl (<-stable D a) , <-resp-≈ (⟺ (eq y)) refl (<-stable D b)))))
      where
      D = Cover.cover d
      eq : (f : Γ ⇒ Carrier) → (f ∘ C) ∘ k ≈ (f ∘ g) ∘ D
      eq f = assoc ○ (refl⟩∘⟨ ⟺ sq) ○ sym-assoc
      loc : ∀ {a : Δ ⇒ Carrier} → a ∘ D < z ∘ D → a < z
      loc = ⊩-local⟨⟩ {φ = <ₛ} d

-- (outside the module above: it takes no x, y, m)
maxOf⇒IsMax : ∀ {mx : Carrier ×ᶜ Carrier ⇒ Carrier} → IsMaxOf π₁ π₂ mx → IsMax mx
maxOf⇒IsMax M = mkIsMax λ {_} {x} {y} {z} → mk⇔
  (λ p → let (a , b) = to (M ⟨ x , y ⟩ z) p in <-resp-≈ project₁ refl a , <-resp-≈ project₂ refl b)
  (λ (a , b) → from (M ⟨ x , y ⟩ z) (<-resp-≈ (⟺ project₁) refl a , <-resp-≈ (⟺ project₂) refl b))

-- F has binary maxima.
record Max : Set (o ⊔ ℓ ⊔ e) where
  field
    maxᶜ  : Carrier ×ᶜ Carrier ⇒ Carrier
    isMax : IsMax maxᶜ

  open IsMax isMax public

  max : Γ ⇒ Carrier → Γ ⇒ Carrier → Γ ⇒ Carrier
  max x y = maxᶜ ∘ ⟨ x , y ⟩

------------------------------------------------------------------------
-- Consequences

module Lattice (M : Max) where
  open Max M public

  max-∘ : ∀ (x y : Γ ⇒ Carrier) (g : Δ ⇒ Γ) → max x y ∘ g ≈ max (x ∘ g) (y ∘ g)
  max-∘ x y g = pullʳ ⟨⟩∘

  max-cong : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≈ x′ → y ≈ y′ → max x y ≈ max x′ y′
  max-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

  ≤-maxˡ : ∀ (x y : Γ ⇒ Carrier) → x ≤ max x y
  ≤-maxˡ x y = mk≤ λ g p → <-irrefl (proj₁ (to max-< (<-resp-≈ (max-∘ x y g) refl p)))

  ≤-maxʳ : ∀ (x y : Γ ⇒ Carrier) → y ≤ max x y
  ≤-maxʳ x y = mk≤ λ g p → <-irrefl (proj₂ (to max-< (<-resp-≈ (max-∘ x y g) refl p)))

  -- max is the join for ≤.
  max-≤ : ∀ {x y z : Γ ⇒ Carrier} → max x y ≤ z ⇔ (x ≤ z × y ≤ z)
  max-≤ {x = x} {y} {z} = mk⇔
    (λ p → ≤-trans (≤-maxˡ x y) p , ≤-trans (≤-maxʳ x y) p)
    (λ (mk≤ f , mk≤ h) → mk≤ λ g p →
      let (c , l , r) = to <-max (<-resp-≈ refl (max-∘ x y g) p)
      in initial-glue c (f (g ∘ e₁ c) (<-assoc l)) (h (g ∘ e₂ c) (<-assoc r)))

  max-comm : ∀ (x y : Γ ⇒ Carrier) → max x y ≈ max y x
  max-comm x y = ≤-antisym (from max-≤ (≤-maxʳ y x , ≤-maxˡ y x))
                           (from max-≤ (≤-maxʳ x y , ≤-maxˡ x y))

  max-assoc : ∀ (x y z : Γ ⇒ Carrier) → max (max x y) z ≈ max x (max y z)
  max-assoc x y z = ≤-antisym
    (from max-≤ (from max-≤ (≤-maxˡ x (max y z) , ≤-trans (≤-maxˡ y z) (≤-maxʳ x (max y z)))
                , ≤-trans (≤-maxʳ y z) (≤-maxʳ x (max y z))))
    (from max-≤ (≤-trans (≤-maxˡ x y) (≤-maxˡ (max x y) z)
                , from max-≤ (≤-trans (≤-maxʳ x y) (≤-maxˡ (max x y) z) , ≤-maxʳ (max x y) z)))

  max-idem : ∀ (x : Γ ⇒ Carrier) → max x x ≈ x
  max-idem x = ≤-antisym (from max-≤ (≤-refl , ≤-refl)) (≤-maxˡ x x)

  max-left : ∀ {x y : Γ ⇒ Carrier} → y ≤ x → max x y ≈ x
  max-left {x = x} p = ≤-antisym (from max-≤ (≤-refl , p)) (≤-maxˡ x _)

  max-right : ∀ {x y : Γ ⇒ Carrier} → x ≤ y → max x y ≈ y
  max-right {y = y} p = ≤-antisym (from max-≤ (p , ≤-refl)) (≤-maxʳ _ y)

  max-mono-≤ : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≤ x′ → y ≤ y′ → max x y ≤ max x′ y′
  max-mono-≤ {x′ = x′} {y′ = y′} p q =
    from max-≤ (≤-trans p (≤-maxˡ x′ y′) , ≤-trans q (≤-maxʳ x′ y′))

  -- Translation commutes with max.
  max-+ : ∀ (x y z : Γ ⇒ Carrier) → max x y + z ≈ max (x + z) (y + z)
  max-+ {Γ} x y z = ≤-antisym
    (≤-resp-≈ F refl (cancel Mxz) (+-monoʳ-≤ F z (from max-≤
      (≤-resp-≈ F (uncancel x) refl (+-monoʳ-≤ F (- z) (≤-maxˡ (x + z) (y + z)))
      , ≤-resp-≈ F (uncancel y) refl (+-monoʳ-≤ F (- z) (≤-maxʳ (x + z) (y + z)))))))
    (from max-≤ (+-monoʳ-≤ F z (≤-maxˡ x y) , +-monoʳ-≤ F z (≤-maxʳ x y)))
    where
    open RS Γ
    Mxz : Γ ⇒ Carrier
    Mxz = max (x + z) (y + z)
    cancel : ∀ u → (u - z) + z ≈ u
    cancel u = solve 2 (λ u z → (u :- z) :+ z := u) refl u z
    uncancel : ∀ u → (u + z) - z ≈ u
    uncancel u = solve 2 (λ u z → (u :+ z) :- z := u) refl u z

  ----------------------------------------------------------------------
  -- Minima

  minᶜ : Carrier ×ᶜ Carrier ⇒ Carrier
  minᶜ = neg ∘ maxᶜ ∘ (neg ⁂ neg)

  min : Γ ⇒ Carrier → Γ ⇒ Carrier → Γ ⇒ Carrier
  min x y = minᶜ ∘ ⟨ x , y ⟩

  min-def : ∀ (x y : Γ ⇒ Carrier) → min x y ≈ - max (- x) (- y)
  min-def x y = pullʳ (pullʳ ⁂∘⟨⟩)

  min-∘ : ∀ (x y : Γ ⇒ Carrier) (g : Δ ⇒ Γ) → min x y ∘ g ≈ min (x ∘ g) (y ∘ g)
  min-∘ x y g = pullʳ ⟨⟩∘

  min-cong : ∀ {x x′ y y′ : Γ ⇒ Carrier} → x ≈ x′ → y ≈ y′ → min x y ≈ min x′ y′
  min-cong p q = refl⟩∘⟨ ⟨⟩-cong₂ p q

  private
    -- a < − b ⇔ b < − a, and − a < b ⇔ − b < a
    flipʳ : ∀ {a b : Γ ⇒ Carrier} → a < - b → b < - a
    flipʳ {Γ} p = <-resp-≈ (HP.-‿involutive Γ _) refl (neg-< F p)

    flipˡ : ∀ {a b : Γ ⇒ Carrier} → - a < b → - b < a
    flipˡ {Γ} p = <-resp-≈ refl (HP.-‿involutive Γ _) (neg-< F p)

    <-min⇒ : ∀ {x y z : Γ ⇒ Carrier} → z < min x y → z < x × z < y
    <-min⇒ {x = x} {y} {z} p =
      let (a , b) = to (max-< {x = - x} {y = - y} {z = - z}) (flipʳ (<-resp-≈ refl (min-def x y) p))
      in neg-<⁻ F a , neg-<⁻ F b

    <-min⇐ : ∀ {x y z : Γ ⇒ Carrier} → z < x → z < y → z < min x y
    <-min⇐ {x = x} {y} {z} a b =
      <-resp-≈ refl (⟺ (min-def x y))
        (flipʳ (from (max-< {x = - x} {y = - y} {z = - z}) (neg-< F a , neg-< F b)))

    min-<⇒ : ∀ {x y z : Γ ⇒ Carrier} → min x y < z → x < z ∨ y < z
    min-<⇒ {x = x} {y} {z} p =
      let (c , l , r) = to (<-max {x = - x} {y = - y} {z = - z}) (flipˡ (<-resp-≈ (min-def x y) refl p))
      in c , neg-<⁻ F (<-resp-≈ (∘-- z _) (∘-- x _) l)
           , neg-<⁻ F (<-resp-≈ (∘-- z _) (∘-- y _) r)

    min-<⇐ : ∀ {x y z : Γ ⇒ Carrier} → x < z ∨ y < z → min x y < z
    min-<⇐ {x = x} {y} {z} (c , l , r) =
      <-resp-≈ (⟺ (min-def x y)) refl (flipˡ (from (<-max {x = - x} {y = - y} {z = - z})
        (c , <-resp-≈ (⟺ (∘-- z _)) (⟺ (∘-- x _)) (neg-< F l)
           , <-resp-≈ (⟺ (∘-- z _)) (⟺ (∘-- y _)) (neg-< F r))))

  isMin : IsMin minᶜ
  isMin = record
    { <-min = mk⇔ <-min⇒ (λ (a , b) → <-min⇐ a b)
    ; min-< = mk⇔ min-<⇒ min-<⇐
    }

  min-≤ˡ : ∀ (x y : Γ ⇒ Carrier) → min x y ≤ x
  min-≤ˡ x y = mk≤ λ g p → <-irrefl (proj₁ (to (IsMin.<-min isMin) (<-resp-≈ refl (min-∘ x y g) p)))

  min-≤ʳ : ∀ (x y : Γ ⇒ Carrier) → min x y ≤ y
  min-≤ʳ x y = mk≤ λ g p → <-irrefl (proj₂ (to (IsMin.<-min isMin) (<-resp-≈ refl (min-∘ x y g) p)))

  ≤-min : ∀ {x y z : Γ ⇒ Carrier} → z ≤ min x y ⇔ (z ≤ x × z ≤ y)
  ≤-min {x = x} {y} {z} = mk⇔
    (λ p → ≤-trans p (min-≤ˡ x y) , ≤-trans p (min-≤ʳ x y))
    (λ (mk≤ f , mk≤ h) → mk≤ λ g p →
      let (c , l , r) = to (IsMin.min-< isMin) (<-resp-≈ (pullʳ ⟨⟩∘) refl p)
      in initial-glue c (f (g ∘ e₁ c) (<-assoc l)) (h (g ∘ e₂ c) (<-assoc r)))

  min-left : ∀ {x y : Γ ⇒ Carrier} → x ≤ y → min x y ≈ x
  min-left {x = x} {y} p = ≤-antisym (min-≤ˡ x y) (from ≤-min (≤-refl , p))

  min-right : ∀ {x y : Γ ⇒ Carrier} → y ≤ x → min x y ≈ y
  min-right {x = x} {y} p = ≤-antisym (min-≤ʳ x y) (from ≤-min (p , ≤-refl))

  ----------------------------------------------------------------------
  -- Absolute value and distance

  ∣_∣ : Γ ⇒ Carrier → Γ ⇒ Carrier
  ∣ x ∣ = max x (- x)

  ∣∣-∘ : ∀ (x : Γ ⇒ Carrier) (g : Δ ⇒ Γ) → ∣ x ∣ ∘ g ≈ ∣ x ∘ g ∣
  ∣∣-∘ x g = max-∘ x (- x) g ○ max-cong refl (∘-- x g)

  ∣∣-cong : ∀ {x y : Γ ⇒ Carrier} → x ≈ y → ∣ x ∣ ≈ ∣ y ∣
  ∣∣-cong {Γ} p = max-cong p (H.-‿cong Γ p)

  ∣∣-< : ∀ {x ε : Γ ⇒ Carrier} → ∣ x ∣ < ε ⇔ (x < ε × - x < ε)
  ∣∣-< = max-<

  ∣∣-≤ : ∀ {x ε : Γ ⇒ Carrier} → ∣ x ∣ ≤ ε ⇔ (x ≤ ε × - x ≤ ε)
  ∣∣-≤ = max-≤

  ≤-∣∣ : ∀ (x : Γ ⇒ Carrier) → x ≤ ∣ x ∣
  ≤-∣∣ x = ≤-maxˡ x (- x)

  -≤-∣∣ : ∀ (x : Γ ⇒ Carrier) → - x ≤ ∣ x ∣
  -≤-∣∣ x = ≤-maxʳ x (- x)

  ∣∣-nonneg : ∀ (x : Γ ⇒ Carrier) → 0# ≤ ∣ x ∣
  ∣∣-nonneg x = mk≤ λ g p →
    let (a , b) = to ∣∣-< (<-resp-≈ (∣∣-∘ x g) refl p)
    in <-asym (neg-pos F (<-resp-≈ refl (∘-0 g) a)) (<-resp-≈ refl (∘-0 g) b)

  ∣-∣ : ∀ (x : Γ ⇒ Carrier) → ∣ - x ∣ ≈ ∣ x ∣
  ∣-∣ {Γ} x = max-cong refl (HP.-‿involutive Γ x) ○ max-comm (- x) x

  ∣0∣ : ∣ 0# {Γ} ∣ ≈ 0#
  ∣0∣ {Γ} = max-cong refl (HP.-0#≈0# Γ) ○ max-idem 0#

  triangle : ∀ (x y : Γ ⇒ Carrier) → ∣ x + y ∣ ≤ ∣ x ∣ + ∣ y ∣
  triangle {Γ} x y = from ∣∣-≤
    ( +-mono-≤ F (≤-∣∣ x) (≤-∣∣ y)
    , ≤-resp-≈ F (solve 2 (λ x y → :- x :+ :- y := :- (x :+ y)) refl x y) refl
        (+-mono-≤ F (-≤-∣∣ x) (-≤-∣∣ y)) )
    where open RS Γ

  -- |x| is positive exactly when x is apart from 0.
  ∣∣-pos : ∀ {x : Γ ⇒ Carrier} → 0# < ∣ x ∣ ⇔ x # 0#
  ∣∣-pos {Γ} {x} = mk⇔
    (λ p → let (c , l , r) = to <-max p
           in glue⟨⟩ {φ = #ₛ} c (#-inr l)
                (⊩-resp-≈ (⟨⟩-cong₂ refl (⟺ (∘-0 _)))
                  (#-inl (pos-neg F (<-resp-≈ (∘-0 _) (∘-- x _) r)))))
    (λ p → let (c , l , r) = to #⇔ p
           in glue⟨⟩ {φ = <ₛ} c
                (<-resp-≈ (⟺ (∘-0 _)) (⟺ (∣∣-∘ x _))
                  (<-≤-trans (neg-pos F (<-resp-≈ refl (∘-0 _) l)) (-≤-∣∣ _)))
                (<-resp-≈ refl (⟺ (∣∣-∘ x _)) (<-≤-trans r (≤-∣∣ _))))

  -- The distance |x − y|.
  dist : Γ ⇒ Carrier → Γ ⇒ Carrier → Γ ⇒ Carrier
  dist x y = ∣ x - y ∣

  dist-sym : ∀ (x y : Γ ⇒ Carrier) → dist x y ≈ dist y x
  dist-sym {Γ} x y = ∣∣-cong (solve 2 (λ x y → x :- y := :- (y :- x)) refl x y) ○ ∣-∣ (y - x)
    where open RS Γ

  dist-triangle : ∀ (x y z : Γ ⇒ Carrier) → dist x z ≤ dist x y + dist y z
  dist-triangle {Γ} x y z =
    ≤-resp-≈ F (∣∣-cong (solve 3 (λ x y z → (x :- y) :+ (y :- z) := x :- z) refl x y z)) refl
      (triangle (x - y) (y - z))
    where open RS Γ

  dist-0 : ∀ {x y : Γ ⇒ Carrier} → dist x y ≤ 0# → x ≈ y
  dist-0 {Γ} {x} {y} p =
    let (a , b) = to ∣∣-≤ p
    in ≤-antisym (≤-resp-≈ F (solve 2 (λ x y → (x :- y) :+ y := x) refl x y) (H.+-identityˡ Γ y)
                   (+-monoʳ-≤ F y a))
                 (≤-resp-≈ F (solve 2 (λ x y → :- (x :- y) :+ x := y) refl x y) (H.+-identityˡ Γ x)
                   (+-monoʳ-≤ F x b))
    where open RS Γ
