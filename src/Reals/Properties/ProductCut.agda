{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The product of two cuts is inhabited, rounded and disjoint (M7).
-- Locatedness, and the assembled IsCut, are in Properties.ProductLocated.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Reals.Properties.ProductCut
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔; module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Reals.Specification regular extensive pnno as S
import Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
open import Reals.Properties.Product regular extensive pnno isRationals
  using (Box; box; Below; Above; MulLₛ; MulUₛ; module Lower; module Upper)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩∘; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open BinaryCover using (e₁; e₂)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  Qf = Ordered.orderedField isRationals
  Qᶜ = ℚ.Carrier

open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (lb₂; ub₂; below₄; above₄; interior-lo; interior-hi)

private
  variable
    Δ : Obj

------------------------------------------------------------------------
-- A common point strictly inside two intervals with ends in a cut

module _ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) where

  common : ∀ {D} (h : D ⇒ Γ) {a b a′ b′ : D ⇒ Qᶜ} →
           ⟨ h , a ⟩ ⊩ L → ⟨ h , b ⟩ ⊩ U → ⟨ h , a′ ⟩ ⊩ L → ⟨ h , b′ ⟩ ⊩ U →
           (∀ {E} (k : E ⇒ D) (s : E ⇒ Qᶜ) →
              a ∘ k ℚo.< s → s ℚo.< b ∘ k → a′ ∘ k ℚo.< s → s ℚo.< b′ ∘ k → IsInitial E) →
           IsInitial D
  common {D} h {a} {b} {a′} {b′} la ub la′ ub′ κ = go₁ (to (roundedL ic h a) la)
    where
    go₁ : Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (a ∘ cover c ℚo.< r × ⟨ h ∘ cover c , r ⟩ ⊩ L) → IsInitial D
    go₁ (c₁ , r , a<r , lr) =
      initial-local c₁ (go₂ (to (roundedL ic (h ∘ C₁) (a′ ∘ C₁)) (Cuts.⊩-later {φ = L} C₁ la′)))
      where
      C₁ : Γ′ c₁ ⇒ D
      C₁ = cover c₁
      go₂ : Σ[ c ∈ Cover (Γ′ c₁) ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ]
              ((a′ ∘ C₁) ∘ cover c ℚo.< r × ⟨ (h ∘ C₁) ∘ cover c , r ⟩ ⊩ L) → IsInitial (Γ′ c₁)
      go₂ (c₂ , r′ , a′<r′ , lr′) =
        initial-local c₂ (go₃ (ℚo.<-cotrans (ℚo.<-stable C₂ a<r) ((a′ ∘ C₁) ∘ C₂)))
        where
        C₂ : Γ′ c₂ ⇒ Γ′ c₁
        C₂ = cover c₂
        E₂ = Γ′ c₂
        α : ∀ {X Y} (x : D ⇒ Y) (e : X ⇒ E₂) → ((x ∘ C₁) ∘ C₂) ∘ e ≈ x ∘ (C₁ ∘ (C₂ ∘ e))
        α x e = assoc ○ assoc
        atU : ∀ {X} (e : X ⇒ E₂) {y : D ⇒ Qᶜ} → ⟨ h , y ⟩ ⊩ U →
              ⟨ ((h ∘ C₁) ∘ C₂) ∘ e , y ∘ (C₁ ∘ (C₂ ∘ e)) ⟩ ⊩ U
        atU e u = ⊩-resp-≈ {φ = U} (⟨⟩-cong₂ (⟺ (α h e)) refl) (Cuts.⊩-later {φ = U} (C₁ ∘ (C₂ ∘ e)) u)
        rs : ∀ {X} (e : X ⇒ E₂) {x : D ⇒ Qᶜ} {y} → ((x ∘ C₁) ∘ C₂) ∘ e ℚo.< y → x ∘ (C₁ ∘ (C₂ ∘ e)) ℚo.< y
        rs e {x} = ℚo.<-resp-≈ (α x e) refl
        go₃ : Σ[ bc ∈ BinaryCover E₂ ]
                (((a ∘ C₁) ∘ C₂) ∘ e₁ bc ℚo.< ((a′ ∘ C₁) ∘ C₂) ∘ e₁ bc ×
                 ((a′ ∘ C₁) ∘ C₂) ∘ e₂ bc ℚo.< (r ∘ C₂) ∘ e₂ bc) → IsInitial E₂
        go₃ (bc , aa′ , a′r) = initial-glue bc
          (κ (C₁ ∘ (C₂ ∘ E₁)) (r′ ∘ E₁)
             (rs E₁ (ℚo.<-trans aa′ (ℚo.<-stable E₁ a′<r′)))
             (Cuts.L<U ic _ lr′₁ (atU E₁ ub))
             (rs E₁ (ℚo.<-stable E₁ a′<r′))
             (Cuts.L<U ic _ lr′₁ (atU E₁ ub′)))
          (κ (C₁ ∘ (C₂ ∘ E₂′)) ((r ∘ C₂) ∘ E₂′)
             (rs E₂′ (ℚo.<-stable E₂′ (ℚo.<-stable C₂ a<r)))
             (Cuts.L<U ic _ lr₂ (atU E₂′ ub))
             (rs E₂′ a′r)
             (Cuts.L<U ic _ lr₂ (atU E₂′ ub′)))
          where
          E₁ : BinaryCover.Γ₁ bc ⇒ E₂
          E₁ = e₁ bc
          E₂′ : BinaryCover.Γ₂ bc ⇒ E₂
          E₂′ = e₂ bc
          lr′₁ : ⟨ ((h ∘ C₁) ∘ C₂) ∘ E₁ , r′ ∘ E₁ ⟩ ⊩ L
          lr′₁ = Cuts.⊩-later {φ = L} E₁ lr′
          lr₂ : ⟨ ((h ∘ C₁) ∘ C₂) ∘ E₂′ , (r ∘ C₂) ∘ E₂′ ⟩ ⊩ L
          lr₂ = Cuts.⊩-later {φ = L} E₂′ (Cuts.⊩-later {φ = L} C₂ lr)

------------------------------------------------------------------------
-- Inhabited, rounded, disjoint

module _ {Γ} {L₁ U₁ L₂ U₂ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) where

  private
    module Lo = Lower L₁ U₁ L₂ U₂
    module Up = Upper L₁ U₁ L₂ U₂
    Bx : ∀ {D} → D ⇒ Γ → Set _
    Bx = Box L₁ U₁ L₂ U₂

  -- Boxes and their corners at later stages
  Box-later : ∀ {D E} {g : D ⇒ Γ} (k : E ⇒ D) → Bx g → Bx (g ∘ k)
  Box-later k (box a b c d a∈ b∈ c∈ d∈) =
    box (a ∘ k) (b ∘ k) (c ∘ k) (d ∘ k)
      (Cuts.⊩-later {φ = L₁} k a∈) (Cuts.⊩-later {φ = U₁} k b∈)
      (Cuts.⊩-later {φ = L₂} k c∈) (Cuts.⊩-later {φ = U₂} k d∈)

  Box-resp : ∀ {D} {g g′ : D ⇒ Γ} → g ≈ g′ → Bx g → Bx g′
  Box-resp eq (box a b c d a∈ b∈ c∈ d∈) =
    box a b c d
      (⊩-resp-≈ {φ = L₁} (⟨⟩-cong₂ eq refl) a∈) (⊩-resp-≈ {φ = U₁} (⟨⟩-cong₂ eq refl) b∈)
      (⊩-resp-≈ {φ = L₂} (⟨⟩-cong₂ eq refl) c∈) (⊩-resp-≈ {φ = U₂} (⟨⟩-cong₂ eq refl) d∈)

  private
    st : ∀ {D E} (k : E ⇒ D) {x y z : D ⇒ Qᶜ} → x ℚo.< y ℚ.· z → x ∘ k ℚo.< (y ∘ k) ℚ.· (z ∘ k)
    st k {x} {y} {z} p = ℚo.<-resp-≈ refl (ℚ.∘-· y z k) (ℚo.<-stable k p)
    st′ : ∀ {D E} (k : E ⇒ D) {x y z : D ⇒ Qᶜ} → y ℚ.· z ℚo.< x → (y ∘ k) ℚ.· (z ∘ k) ℚo.< x ∘ k
    st′ k {x} {y} {z} p = ℚo.<-resp-≈ (ℚ.∘-· y z k) refl (ℚo.<-stable k p)

  Below-later : ∀ {D E} {g : D ⇒ Γ} (k : E ⇒ D) {q : D ⇒ Qᶜ} (B : Bx g) →
                Below q B → Below (q ∘ k) (Box-later k B)
  Below-later k B ((p₁ , p₂) , (p₃ , p₄)) = (st k p₁ , st k p₂) , (st k p₃ , st k p₄)

  Above-later : ∀ {D E} {g : D ⇒ Γ} (k : E ⇒ D) {q : D ⇒ Qᶜ} (B : Bx g) →
                Above q B → Above (q ∘ k) (Box-later k B)
  Above-later k B ((p₁ , p₂) , (p₃ , p₄)) = (st′ k p₁ , st′ k p₂) , (st′ k p₃ , st′ k p₄)

  -- Some box, locally
  box-at : ∀ {D} (g : D ⇒ Γ) → Σ[ c ∈ Cover D ] Bx (g ∘ cover c)
  box-at {D} g = go₁ (Cuts.inhabited-at (inhabitedL ic₁) g)
    where
    go₁ : Σ[ d ∈ Cover D ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ g ∘ cover d , q ⟩ ⊩ L₁ → Σ[ c ∈ Cover D ] Bx (g ∘ cover c)
    go₁ (d₁ , a , a∈) = go₂ (Cuts.inhabited-at (inhabitedU ic₁) (g ∘ C₁))
      where
      C₁ = cover d₁
      go₂ : Σ[ d ∈ Cover (Γ′ d₁) ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ (g ∘ C₁) ∘ cover d , q ⟩ ⊩ U₁ →
            Σ[ c ∈ Cover D ] Bx (g ∘ cover c)
      go₂ (d₂ , b , b∈) = go₃ (Cuts.inhabited-at (inhabitedL ic₂) ((g ∘ C₁) ∘ C₂))
        where
        C₂ = cover d₂
        go₃ : Σ[ d ∈ Cover (Γ′ d₂) ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ ((g ∘ C₁) ∘ C₂) ∘ cover d , q ⟩ ⊩ L₂ →
              Σ[ c ∈ Cover D ] Bx (g ∘ cover c)
        go₃ (d₃ , c , c∈) = go₄ (Cuts.inhabited-at (inhabitedU ic₂) (((g ∘ C₁) ∘ C₂) ∘ C₃))
          where
          C₃ = cover d₃
          go₄ : Σ[ d ∈ Cover (Γ′ d₃) ] Σ[ q ∈ Γ′ d ⇒ Qᶜ ] ⟨ (((g ∘ C₁) ∘ C₂) ∘ C₃) ∘ cover d , q ⟩ ⊩ U₂ →
                Σ[ c ∈ Cover D ] Bx (g ∘ cover c)
          go₄ (d₄ , dd , d∈) =
              d₁ ⊙ (d₂ ⊙ (d₃ ⊙ d₄))
            , Box-resp (assoc ○ assoc ○ assoc)
                (box (((a ∘ C₂) ∘ C₃) ∘ C₄) ((b ∘ C₃) ∘ C₄) (c ∘ C₄) dd
                  (Cuts.⊩-later {φ = L₁} C₄ (Cuts.⊩-later {φ = L₁} C₃ (Cuts.⊩-later {φ = L₁} C₂ a∈)))
                  (Cuts.⊩-later {φ = U₁} C₄ (Cuts.⊩-later {φ = U₁} C₃ b∈))
                  (Cuts.⊩-later {φ = L₂} C₄ c∈)
                  d∈)
            where
            C₄ = cover d₄

  -- Four lower (upper) bounds
  private
    lb₄ : ∀ {D} (p₁ p₂ p₃ p₄ : D ⇒ Qᶜ) →
          Σ[ q ∈ D ⇒ Qᶜ ] ((q ℚo.< p₁ × q ℚo.< p₂) × (q ℚo.< p₃ × q ℚo.< p₄))
    lb₄ {D} p₁ p₂ p₃ p₄ = go (lb₂ p₁ p₂) (lb₂ p₃ p₄)
      where
      go : Σ[ m ∈ D ⇒ Qᶜ ] (m ℚo.< p₁ × m ℚo.< p₂) → Σ[ m ∈ D ⇒ Qᶜ ] (m ℚo.< p₃ × m ℚo.< p₄) →
           Σ[ q ∈ D ⇒ Qᶜ ] ((q ℚo.< p₁ × q ℚo.< p₂) × (q ℚo.< p₃ × q ℚo.< p₄))
      go (m , m₁ , m₂) (n , n₃ , n₄) = go′ (lb₂ m n)
        where
        go′ : Σ[ q ∈ D ⇒ Qᶜ ] (q ℚo.< m × q ℚo.< n) →
              Σ[ q ∈ D ⇒ Qᶜ ] ((q ℚo.< p₁ × q ℚo.< p₂) × (q ℚo.< p₃ × q ℚo.< p₄))
        go′ (q , qm , qn) = q , (ℚo.<-trans qm m₁ , ℚo.<-trans qm m₂) , (ℚo.<-trans qn n₃ , ℚo.<-trans qn n₄)

    ub₄ : ∀ {D} (p₁ p₂ p₃ p₄ : D ⇒ Qᶜ) →
          Σ[ q ∈ D ⇒ Qᶜ ] ((p₁ ℚo.< q × p₂ ℚo.< q) × (p₃ ℚo.< q × p₄ ℚo.< q))
    ub₄ {D} p₁ p₂ p₃ p₄ = go (ub₂ p₁ p₂) (ub₂ p₃ p₄)
      where
      go : Σ[ m ∈ D ⇒ Qᶜ ] (p₁ ℚo.< m × p₂ ℚo.< m) → Σ[ m ∈ D ⇒ Qᶜ ] (p₃ ℚo.< m × p₄ ℚo.< m) →
           Σ[ q ∈ D ⇒ Qᶜ ] ((p₁ ℚo.< q × p₂ ℚo.< q) × (p₃ ℚo.< q × p₄ ℚo.< q))
      go (m , m₁ , m₂) (n , n₃ , n₄) = go′ (ub₂ m n)
        where
        go′ : Σ[ q ∈ D ⇒ Qᶜ ] (m ℚo.< q × n ℚo.< q) →
              Σ[ q ∈ D ⇒ Qᶜ ] ((p₁ ℚo.< q × p₂ ℚo.< q) × (p₃ ℚo.< q × p₄ ℚo.< q))
        go′ (q , mq , nq) = q , (ℚo.<-trans m₁ mq , ℚo.<-trans m₂ mq) , (ℚo.<-trans n₃ nq , ℚo.<-trans n₄ nq)

  inhabited-× : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂
  inhabited-× = go (box-at id)
    where
    go : Σ[ c ∈ Cover Γ ] Bx (id ∘ cover c) →
         Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂
    go (c , B@(box a b cc d _ _ _ _)) = go′ (lb₄ (a ℚ.· cc) (a ℚ.· d) (b ℚ.· cc) (b ℚ.· d))
      where
      go′ : Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ((q ℚo.< a ℚ.· cc × q ℚo.< a ℚ.· d) × (q ℚo.< b ℚ.· cc × q ℚo.< b ℚ.· d)) →
            Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂
      go′ (q , cs) = c , q , ⊩-resp-≈ {φ = MulLₛ L₁ U₁ L₂ U₂} (⟨⟩-cong₂ identityˡ refl)
                               (Lo.Mul-intro (id ∘ cover c) q B cs)

  inhabited-×U : Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂
  inhabited-×U = go (box-at id)
    where
    go : Σ[ c ∈ Cover Γ ] Bx (id ∘ cover c) →
         Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂
    go (c , B@(box a b cc d _ _ _ _)) = go′ (ub₄ (a ℚ.· cc) (a ℚ.· d) (b ℚ.· cc) (b ℚ.· d))
      where
      go′ : Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ((a ℚ.· cc ℚo.< q × a ℚ.· d ℚo.< q) × (b ℚ.· cc ℚo.< q × b ℚ.· d ℚo.< q)) →
            Σ[ c ∈ Cover Γ ] Σ[ q ∈ Γ′ c ⇒ Qᶜ ] ⟨ cover c , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂
      go′ (q , cs) = c , q , ⊩-resp-≈ {φ = MulUₛ L₁ U₁ L₂ U₂} (⟨⟩-cong₂ identityˡ refl)
                               (Up.Mul-intro (id ∘ cover c) q B cs)

  -- Rounded
  private
    re : ∀ {D} {g : D ⇒ Γ} {q : D ⇒ Qᶜ} (c : Cover D) (c′ : Cover (Γ′ c)) →
         ⟨ (g ∘ cover c) ∘ cover c′ , (q ∘ cover c) ∘ cover c′ ⟩ ≈ ⟨ g , q ⟩ ∘ cover (c ⊙ c′)
    re c c′ = ⟨⟩-cong₂ assoc assoc ○ ⟺ ⟨⟩∘

  roundedL-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂ ⇔
               (Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂))
  roundedL-× {D} g q = mk⇔ (λ m → there (Lo.Mul-elim g q m)) back
    where
    there : Σ[ c ∈ Cover D ] Σ[ B ∈ Bx (g ∘ cover c) ] Below (q ∘ cover c) B →
            Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂)
    there (c , B , ((p₁ , p₂) , (p₃ , p₄))) = go (below₄ p₁ p₂ p₃ p₄)
      where
      go : Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × Below r B) →
           Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂)
      go (r , qr , cs) = c , r , qr , Lo.Mul-intro (g ∘ cover c) r B cs
    back : (Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (q ∘ cover c ℚo.< r × ⟨ g ∘ cover c , r ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂)) →
           ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂
    back (c , r , qr , m) = go (Lo.Mul-elim (g ∘ cover c) r m)
      where
      go : Σ[ c′ ∈ Cover (Γ′ c) ] Σ[ B ∈ Bx ((g ∘ cover c) ∘ cover c′) ] Below (r ∘ cover c′) B →
           ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂
      go (c′ , B , ((p₁ , p₂) , (p₃ , p₄))) =
        ⊩-local {a = ⟨ g , q ⟩} {φ = MulLₛ L₁ U₁ L₂ U₂} (c ⊙ c′)
          (⊩-resp-≈ {φ = MulLₛ L₁ U₁ L₂ U₂} (re c c′)
            (Lo.Mul-intro ((g ∘ cover c) ∘ cover c′) ((q ∘ cover c) ∘ cover c′) B
              ((t p₁ , t p₂) , (t p₃ , t p₄))))
        where
        t : ∀ {y} → r ∘ cover c′ ℚo.< y → (q ∘ cover c) ∘ cover c′ ℚo.< y
        t = ℚo.<-trans (ℚo.<-stable (cover c′) qr)

  roundedU-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂ ⇔
               (Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂))
  roundedU-× {D} g q = mk⇔ (λ m → there (Up.Mul-elim g q m)) back
    where
    there : Σ[ c ∈ Cover D ] Σ[ B ∈ Bx (g ∘ cover c) ] Above (q ∘ cover c) B →
            Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂)
    there (c , B , ((p₁ , p₂) , (p₃ , p₄))) = go (above₄ p₁ p₂ p₃ p₄)
      where
      go : Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (Above r B × r ℚo.< q ∘ cover c) →
           Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂)
      go (r , cs , rq) = c , r , rq , Up.Mul-intro (g ∘ cover c) r B cs
    back : (Σ[ c ∈ Cover D ] Σ[ r ∈ Γ′ c ⇒ Qᶜ ] (r ℚo.< q ∘ cover c × ⟨ g ∘ cover c , r ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂)) →
           ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂
    back (c , r , rq , m) = go (Up.Mul-elim (g ∘ cover c) r m)
      where
      go : Σ[ c′ ∈ Cover (Γ′ c) ] Σ[ B ∈ Bx ((g ∘ cover c) ∘ cover c′) ] Above (r ∘ cover c′) B →
           ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂
      go (c′ , B , ((p₁ , p₂) , (p₃ , p₄))) =
        ⊩-local {a = ⟨ g , q ⟩} {φ = MulUₛ L₁ U₁ L₂ U₂} (c ⊙ c′)
          (⊩-resp-≈ {φ = MulUₛ L₁ U₁ L₂ U₂} (re c c′)
            (Up.Mul-intro ((g ∘ cover c) ∘ cover c′) ((q ∘ cover c) ∘ cover c′) B
              ((t p₁ , t p₂) , (t p₃ , t p₄))))
        where
        t : ∀ {y} → y ℚo.< r ∘ cover c′ → y ℚo.< (q ∘ cover c) ∘ cover c′
        t p = ℚo.<-trans p (ℚo.<-stable (cover c′) rq)

  -- Disjoint: two boxes, one with q below its corners and one with q
  -- above, share an interior point (s , t), where q < st < q.
  clash : ∀ {D} {h : D ⇒ Γ} {q : D ⇒ Qᶜ} (B B′ : Bx h) → Below q B → Above q B′ → IsInitial D
  clash {D} {h} {q} B@(box a b c d a∈ b∈ c∈ d∈) B′@(box a′ b′ c′ d′ a′∈ b′∈ c′∈ d′∈) lo hi =
    common ic₁ h a∈ b∈ a′∈ b′∈ κ₁
    where
    κ₁ : ∀ {E} (k : E ⇒ D) (s : E ⇒ Qᶜ) →
         a ∘ k ℚo.< s → s ℚo.< b ∘ k → a′ ∘ k ℚo.< s → s ℚo.< b′ ∘ k → IsInitial E
    κ₁ k s as sb a′s sb′ =
      common ic₂ (h ∘ k) (Cuts.⊩-later {φ = L₂} k c∈) (Cuts.⊩-later {φ = U₂} k d∈)
                         (Cuts.⊩-later {φ = L₂} k c′∈) (Cuts.⊩-later {φ = U₂} k d′∈) κ₂
      where
      κ₂ : ∀ {F} (k′ : F ⇒ _) (t : F ⇒ Qᶜ) →
           (c ∘ k) ∘ k′ ℚo.< t → t ℚo.< (d ∘ k) ∘ k′ → (c′ ∘ k) ∘ k′ ℚo.< t → t ℚo.< (d′ ∘ k) ∘ k′ →
           IsInitial F
      κ₂ k′ t ct td c′t td′ = ℚo.<-asym
        (interior-lo (S as) (S sb) ct td p₁ p₂ p₃ p₄)
        (interior-hi (S a′s) (S sb′) c′t td′ p′₁ p′₂ p′₃ p′₄)
        where
        S : ∀ {x y} → x ℚo.< y → x ∘ k′ ℚo.< y ∘ k′
        S = ℚo.<-stable k′
        lo₂ = Below-later k′ (Box-later k B) (Below-later k B lo)
        hi₂ = Above-later k′ (Box-later k B′) (Above-later k B′ hi)
        p₁ = lo₂ .Data.Product.Base.proj₁ .Data.Product.Base.proj₁
        p₂ = lo₂ .Data.Product.Base.proj₁ .Data.Product.Base.proj₂
        p₃ = lo₂ .Data.Product.Base.proj₂ .Data.Product.Base.proj₁
        p₄ = lo₂ .Data.Product.Base.proj₂ .Data.Product.Base.proj₂
        p′₁ = hi₂ .Data.Product.Base.proj₁ .Data.Product.Base.proj₁
        p′₂ = hi₂ .Data.Product.Base.proj₁ .Data.Product.Base.proj₂
        p′₃ = hi₂ .Data.Product.Base.proj₂ .Data.Product.Base.proj₁
        p′₄ = hi₂ .Data.Product.Base.proj₂ .Data.Product.Base.proj₂

  disjoint-× : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
               ⟨ g , q ⟩ ⊩ MulLₛ L₁ U₁ L₂ U₂ → ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ L₂ U₂ → IsInitial D
  disjoint-× {D} g q l u = go (Lo.Mul-elim g q l)
    where
    go : Σ[ c ∈ Cover D ] Σ[ B ∈ Bx (g ∘ cover c) ] Below (q ∘ cover c) B → IsInitial D
    go (c , B , lo) = initial-local c (go′ (Up.Mul-elim (g ∘ cover c) (q ∘ cover c)
                        (Cuts.⊩-later {φ = MulUₛ L₁ U₁ L₂ U₂} (cover c) u)))
      where
      go′ : Σ[ c′ ∈ Cover (Γ′ c) ] Σ[ B′ ∈ Bx ((g ∘ cover c) ∘ cover c′) ] Above ((q ∘ cover c) ∘ cover c′) B′ →
            IsInitial (Γ′ c)
      go′ (c′ , B′ , hi) = initial-local c′
        (clash (Box-later (cover c′) B) B′ (Below-later (cover c′) B lo) hi)
