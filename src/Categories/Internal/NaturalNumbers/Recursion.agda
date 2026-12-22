{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Recursion on a parametrised natural numbers object (agda-categories'
-- ParametrizedNNO), read at generalised elements.
--
-- The PNNO gives iteration with a parameter, A × N ⇒ X from A ⇒ X and
-- X ⇒ X. From it we derive recursion whose step also sees the parameter
-- (rec) and primitive recursion whose step also sees n (primrec), and
-- their equations at stage Γ (Johnstone, Elephant A2.5; Lambek–Scott
-- I.9). In a cartesian category this is all the induction there is:
-- equations are proved by `rec-unique`. With equalisers, `N-ind` gives
-- induction for equations with a step hypothesis.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)

module Categories.Internal.NaturalNumbers.Recursion
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞)
  (pnno : ParametrizedNNO 𝒞 cartesian) where

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Diagram.Equalizer 𝒞 using (Equalizer)

open import Categories.Morphism.Reasoning 𝒞 using (pullˡ; pullʳ; elimʳ; introʳ)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (_×_; ⟨_,_⟩; π₁; π₂; _⁂_; project₁; project₂; ⟨⟩∘; ⟨⟩-cong₂; ⁂∘⟨⟩; π₁∘⁂; g-η)
  renaming (η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)
open ParametrizedNNO pnno public using (N; z; s)
open ParametrizedNNO pnno using (universal; commute₁; commute₂) renaming (unique to nno-unique)

private
  variable
    A X Γ Δ : Obj

------------------------------------------------------------------------
-- Generalised elements

zero : Γ ⇒ N
zero = z ∘ !

suc : Γ ⇒ N → Γ ⇒ N
suc n = s ∘ n

∘-zero : ∀ (g : Δ ⇒ Γ) → zero ∘ g ≈ zero
∘-zero g = pullʳ (⟺ (!-unique (! ∘ g)))

∘-suc : ∀ (n : Γ ⇒ N) (g : Δ ⇒ Γ) → suc n ∘ g ≈ suc (n ∘ g)
∘-suc n g = assoc

private
  zero-sec : ∀ (a : Γ ⇒ A) → ⟨ a , zero ⟩ ≈ ⟨ id , zero ⟩ ∘ a
  zero-sec a = ⟺ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (∘-zero a))

  suc-sec : ∀ (a : Γ ⇒ A) (n : Γ ⇒ N) → ⟨ a , suc n ⟩ ≈ (id ⁂ s) ∘ ⟨ a , n ⟩
  suc-sec a n = ⟺ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ refl)

  id⁂s : (id ⁂ s) ≈ ⟨ π₁ , suc (π₂ {A = A}) ⟩
  id⁂s = introʳ ⟨⟩-η ○ ⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityˡ refl

------------------------------------------------------------------------
-- Recursion with the parameter in the step:
--   rec f g (a , 0)     = f a
--   rec f g (a , n + 1) = g (a , rec f g (a , n))

rec : (A ⇒ X) → (A × X ⇒ X) → A × N ⇒ X
rec f g = π₂ ∘ universal ⟨ id , f ⟩ ⟨ π₁ , g ⟩

rec-zero : ∀ {f : A ⇒ X} {g : A × X ⇒ X} (a : Γ ⇒ A) →
           rec f g ∘ ⟨ a , zero ⟩ ≈ f ∘ a
rec-zero {f = f} {g} a = begin
  (π₂ ∘ U) ∘ ⟨ a , zero ⟩          ≈⟨ refl⟩∘⟨ zero-sec a ⟩
  (π₂ ∘ U) ∘ ⟨ id , zero ⟩ ∘ a     ≈⟨ pullʳ (pullˡ (⟺ commute₁)) ⟩
  π₂ ∘ ⟨ id , f ⟩ ∘ a              ≈⟨ pullˡ project₂ ⟩
  f ∘ a                            ∎
  where U = universal ⟨ id , f ⟩ ⟨ π₁ , g ⟩

rec-suc : ∀ {f : A ⇒ X} {g : A × X ⇒ X} (a : Γ ⇒ A) (n : Γ ⇒ N) →
          rec f g ∘ ⟨ a , suc n ⟩ ≈ g ∘ ⟨ a , rec f g ∘ ⟨ a , n ⟩ ⟩
rec-suc {f = f} {g} a n = begin
  (π₂ ∘ U) ∘ ⟨ a , suc n ⟩               ≈⟨ refl⟩∘⟨ suc-sec a n ⟩
  (π₂ ∘ U) ∘ (id ⁂ s) ∘ ⟨ a , n ⟩        ≈⟨ pullʳ (pullˡ (⟺ commute₂)) ⟩
  π₂ ∘ (⟨ π₁ , g ⟩ ∘ U) ∘ ⟨ a , n ⟩      ≈⟨ refl⟩∘⟨ assoc ⟩
  π₂ ∘ ⟨ π₁ , g ⟩ ∘ U ∘ ⟨ a , n ⟩        ≈⟨ pullˡ project₂ ⟩
  g ∘ U ∘ ⟨ a , n ⟩                      ≈⟨ refl⟩∘⟨ U-elt ⟩
  g ∘ ⟨ a , (π₂ ∘ U) ∘ ⟨ a , n ⟩ ⟩       ∎
  where
  U = universal ⟨ id , f ⟩ ⟨ π₁ , g ⟩
  -- π₁ ∘ U and π₁ are both universal id id.
  π₁U : π₁ ∘ U ≈ π₁
  π₁U = nno-unique (⟺ (pullʳ (⟺ commute₁) ○ project₁))
                   (identityˡ ○ ⟺ (pullʳ (⟺ commute₂) ○ pullˡ project₁))
      ○ ⟺ (nno-unique (⟺ project₁) (identityˡ ○ ⟺ (π₁∘⁂ ○ identityˡ)))
  U-elt : U ∘ ⟨ a , n ⟩ ≈ ⟨ a , (π₂ ∘ U) ∘ ⟨ a , n ⟩ ⟩
  U-elt = ⟺ g-η ○ ⟨⟩-cong₂ (pullˡ π₁U ○ project₁) sym-assoc

-- Anything satisfying the two equations is rec f g.
rec-unique : ∀ {f : A ⇒ X} {g : A × X ⇒ X} {u : A × N ⇒ X} →
             (∀ {Γ} (a : Γ ⇒ A) → u ∘ ⟨ a , zero ⟩ ≈ f ∘ a) →
             (∀ {Γ} (a : Γ ⇒ A) (n : Γ ⇒ N) → u ∘ ⟨ a , suc n ⟩ ≈ g ∘ ⟨ a , u ∘ ⟨ a , n ⟩ ⟩) →
             u ≈ rec f g
rec-unique {f = f} {g} {u} hz hs = begin
  u                  ≈⟨ ⟺ project₂ ⟩
  π₂ ∘ ⟨ π₁ , u ⟩    ≈⟨ refl⟩∘⟨ nno-unique base step ⟩
  π₂ ∘ universal ⟨ id , f ⟩ ⟨ π₁ , g ⟩ ∎
  where
  base : ⟨ id , f ⟩ ≈ ⟨ π₁ , u ⟩ ∘ ⟨ id , zero ⟩
  base = ⟺ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (hz id ○ identityʳ))
  step : ⟨ π₁ , g ⟩ ∘ ⟨ π₁ , u ⟩ ≈ ⟨ π₁ , u ⟩ ∘ (id ⁂ s)
  step = ⟨⟩∘ ○ ⟨⟩-cong₂ project₁ refl
       ○ ⟺ (⟨⟩∘ ○ ⟨⟩-cong₂ (π₁∘⁂ ○ identityˡ)
                            ((refl⟩∘⟨ id⁂s) ○ hs π₁ π₂ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl (elimʳ ⟨⟩-η))))

------------------------------------------------------------------------
-- Primitive recursion: the step also sees n.
--   primrec f g (a , 0)     = f a
--   primrec f g (a , n + 1) = g (a , (n , primrec f g (a , n)))

primrec : (A ⇒ X) → (A × (N × X) ⇒ X) → A × N ⇒ X
primrec f g = π₂ ∘ rec ⟨ zero , f ⟩ ⟨ s ∘ π₁ ∘ π₂ , g ⟩

primrec-zero : ∀ {f : A ⇒ X} {g : A × (N × X) ⇒ X} (a : Γ ⇒ A) →
               primrec f g ∘ ⟨ a , zero ⟩ ≈ f ∘ a
primrec-zero {f = f} {g} a =
  pullʳ (rec-zero {f = ⟨ zero , f ⟩} {⟨ s ∘ π₁ ∘ π₂ , g ⟩} a) ○ pullˡ project₂

primrec-suc : ∀ {f : A ⇒ X} {g : A × (N × X) ⇒ X} (a : Γ ⇒ A) (n : Γ ⇒ N) →
              primrec f g ∘ ⟨ a , suc n ⟩ ≈ g ∘ ⟨ a , ⟨ n , primrec f g ∘ ⟨ a , n ⟩ ⟩ ⟩
primrec-suc {A = A} {X = X} {f = f} {g} a n =
  pullʳ (rec-suc {f = f′} {g′} a n) ○ pullˡ project₂ ○ (refl⟩∘⟨ ⟨⟩-cong₂ refl R-elt)
  where
  f′ : A ⇒ N × X
  f′ = ⟨ zero , f ⟩
  g′ : A × (N × X) ⇒ N × X
  g′ = ⟨ s ∘ π₁ ∘ π₂ , g ⟩
  R = rec f′ g′
  -- π₁ ∘ R and π₂ are both rec zero (s ∘ π₂).
  π₁R : π₁ ∘ R ≈ π₂
  π₁R = rec-unique {f = zero} {s ∘ π₂}
          (λ b → pullʳ (rec-zero {f = f′} {g′} b) ○ pullˡ project₁)
          (λ b m → pullʳ (rec-suc {f = f′} {g′} b m) ○ pullˡ project₁
                 ○ assoc ○ (refl⟩∘⟨ (assoc ○ (refl⟩∘⟨ project₂)))
                 ○ ⟺ (assoc ○ (refl⟩∘⟨ (project₂ ○ assoc))))
      ○ ⟺ (rec-unique {f = zero} {s ∘ π₂}
             (λ b → project₂ ○ ⟺ (∘-zero b))
             (λ b m → project₂ ○ ⟺ (assoc ○ (refl⟩∘⟨ (project₂ ○ project₂)))))
  R-elt : R ∘ ⟨ a , n ⟩ ≈ ⟨ n , (π₂ ∘ R) ∘ ⟨ a , n ⟩ ⟩
  R-elt = ⟺ g-η ○ ⟨⟩-cong₂ (pullˡ π₁R ○ project₂) sym-assoc

------------------------------------------------------------------------
-- Induction for equations, given equalisers: the equaliser of u and v
-- contains the zero section and is closed under the successor, so it
-- is all of A × N.

module Induction (equalizer : ∀ {A B} (f g : A ⇒ B) → Equalizer f g) where

  N-ind : ∀ {u v : A × N ⇒ X} →
          (∀ {Γ} (a : Γ ⇒ A) → u ∘ ⟨ a , zero ⟩ ≈ v ∘ ⟨ a , zero ⟩) →
          (∀ {Γ} (a : Γ ⇒ A) (n : Γ ⇒ N) →
             u ∘ ⟨ a , n ⟩ ≈ v ∘ ⟨ a , n ⟩ → u ∘ ⟨ a , suc n ⟩ ≈ v ∘ ⟨ a , suc n ⟩) →
          u ≈ v
  N-ind {A = A} {u = u} {v} hz hs = begin
    u               ≈⟨ introʳ eh ⟩
    u ∘ ι ∘ h       ≈⟨ pullˡ E.equality ⟩
    (v ∘ ι) ∘ h     ≈⟨ assoc ○ elimʳ eh ⟩
    v               ∎
    where
    module E = Equalizer (equalizer u v)
    ι = E.arr
    base : A ⇒ E.obj
    base = E.equalize (hz id)
    step : E.obj ⇒ E.obj
    step = E.equalize {h = (id ⁂ s) ∘ ι}
      ( (refl⟩∘⟨ step-elt) ○ hs (π₁ ∘ ι) (π₂ ∘ ι) ((refl⟩∘⟨ g-η) ○ E.equality ○ (refl⟩∘⟨ ⟺ g-η))
      ○ (refl⟩∘⟨ ⟺ step-elt))
      where
      step-elt : (id ⁂ s) ∘ ι ≈ ⟨ π₁ ∘ ι , suc (π₂ ∘ ι) ⟩
      step-elt = (id⁂s ⟩∘⟨refl) ○ ⟨⟩∘ ○ ⟨⟩-cong₂ refl assoc
    h = universal base step
    -- ι ∘ h and id are both universal ⟨ id , zero ⟩ (id ⁂ s).
    eh : ι ∘ h ≈ id
    eh = nno-unique (E.universal ○ (refl⟩∘⟨ commute₁) ○ sym-assoc)
                    (sym-assoc ○ (E.universal ⟩∘⟨refl) ○ assoc ○ (refl⟩∘⟨ commute₂) ○ sym-assoc)
       ○ ⟺ (nno-unique (⟺ identityˡ) (identityʳ ○ ⟺ identityˡ))
