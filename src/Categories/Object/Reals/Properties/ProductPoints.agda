{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Towards associativity of the product of cuts (M7): Pt h q a₁ a₂ a₃
-- says that a relation between q and s, t, u holds for all s ∈ L₁,
-- t ∈ L₂, u ∈ L₃ above the given lower ends, at all later stages.
-- lowPt unfolds q ∈ L((xy)z) into such a statement for q < (st)u.
-- (Split from Properties.ProductAssoc to keep each module under 1 min.)
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductPoints
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  {ℚ : OF.CommutativeRing regular extensive}
  (isRationals : NO.IsRationals (OF.cartesian regular extensive) pnno ℚ)
  where

open import Data.Product.Base using (Σ-syntax; _×_; _,_)
open import Function.Bundles using (module Equivalence)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)

open import Categories.Internal.Logic regular extensive
open OF regular extensive using (cartesian; module CommutativeRing; module IsOrderedField)
import Categories.Object.Rationals.Ordered regular extensive pnno as Ordered
import Categories.Object.Reals.Specification regular extensive pnno as S
import Categories.Object.Reals.Properties.Cuts regular extensive pnno isRationals as Cuts
import Data.Real.Algebra.Solver.Ring as RingSolver
open import Categories.Object.Reals.Properties.Product regular extensive pnno isRationals
  using (Box; box; Below; Above; MulLₛ; MulUₛ; module Lower; module Upper)
open import Categories.Object.Reals.Properties.ProductDistrib regular extensive pnno isRationals using (module Inner)
open import Categories.Object.Initial 𝒞 using (IsInitial)
open import Level using (_⊔_)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian)
  using (⟨_,_⟩; ⟨⟩-cong₂) renaming (_×_ to _×ᶜ_)
open Cover using (Γ′; cover)
open S.IsCut

private
  module ℚ = CommutativeRing ℚ
  module ℚo = IsOrderedField (Ordered.isOrderedField isRationals)
  module QH (Γ : Obj) = CommutativeRingᴬ (ℚ.homRing Γ)
  module RS (Γ : Obj) = RingSolver (ℚ.homRing Γ)
  Qf = Ordered.orderedField isRationals
  Qᶜ = ℚ.Carrier


open import Categories.Object.OrderedField.Bounds regular extensive Qf
  using (interior-lo; interior-hi)

later : ∀ {Γ} (φ : Sub (Γ ×ᶜ Qᶜ)) {D E} {g : D ⇒ Γ} {q : D ⇒ Qᶜ} (k : E ⇒ D) →
        ⟨ g , q ⟩ ⊩ φ → ⟨ g ∘ k , q ∘ k ⟩ ⊩ φ
later φ k m = ⊩-later {φ = φ} k m

mv : ∀ {D E} (k : E ⇒ D) {x y : D ⇒ Qᶜ} → x ℚo.< y → x ∘ k ℚo.< y ∘ k
mv k p = ℚo.<-stable k p

mvL : ∀ {D E} (k : E ⇒ D) {x y z : D ⇒ Qᶜ} → x ℚo.< y ℚ.· z → x ∘ k ℚo.< (y ∘ k) ℚ.· (z ∘ k)
mvL k {x} {y} {z} p = ℚo.<-resp-≈ refl (ℚ.∘-· y z k) (ℚo.<-stable k p)

mvH : ∀ {D E} (k : E ⇒ D) {x y z : D ⇒ Qᶜ} → y ℚ.· z ℚo.< x → (y ∘ k) ℚ.· (z ∘ k) ℚo.< x ∘ k
mvH k {x} {y} {z} p = ℚo.<-resp-≈ (ℚ.∘-· y z k) refl (ℚo.<-stable k p)

-- an element of L above two given ones, locally, towards a contradiction
above : ∀ {Γ} {L U : Sub (Γ ×ᶜ Qᶜ)} (ic : S.IsCut isRationals L U) {D} (h : D ⇒ Γ) {a a′ : D ⇒ Qᶜ} →
        ⟨ h , a ⟩ ⊩ L → ⟨ h , a′ ⟩ ⊩ L →
        (∀ {E} (k : E ⇒ D) (A : E ⇒ Qᶜ) → ⟨ h ∘ k , A ⟩ ⊩ L → a ∘ k ℚo.< A → a′ ∘ k ℚo.< A → IsInitial E) →
        IsInitial D
above ic {D} h la la′ κ = to ⊩-⊥ (Inner.aboveL ic {χ = ⊥ₛ} {w = id {D}} h la la′
  (λ k A m p p′ → from ⊩-⊥ (κ k A m p p′)))

module Points {Γ} {L₁ U₁ L₂ U₂ L₃ U₃ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) (ic₃ : S.IsCut isRationals L₃ U₃) where

  private
    P₁₂ P₁₂′ P₂₃ P₂₃′ : Sub (Γ ×ᶜ Qᶜ)
    P₁₂ = MulLₛ L₁ U₁ L₂ U₂
    P₁₂′ = MulUₛ L₁ U₁ L₂ U₂
    P₂₃ = MulLₛ L₂ U₂ L₃ U₃
    P₂₃′ = MulUₛ L₂ U₂ L₃ U₃

  -- R s t u q for all s ∈ L₁, t ∈ L₂, u ∈ L₃ above given lower ends, at all later stages
  module PtM (R : ∀ {F} → F ⇒ Qᶜ → F ⇒ Qᶜ → F ⇒ Qᶜ → F ⇒ Qᶜ → Set (ℓ ⊔ e))
             (R-resp : ∀ {F} {s t u q q′ : F ⇒ Qᶜ} → q ≈ q′ → R s t u q → R s t u q′) where

    Pt : ∀ {D} (h : D ⇒ Γ) (q a₁ a₂ a₃ : D ⇒ Qᶜ) → Set (o ⊔ ℓ ⊔ e)
    Pt {D} h q a₁ a₂ a₃ = ∀ {F} (k : F ⇒ D) (s t u : F ⇒ Qᶜ) →
      ⟨ h ∘ k , s ⟩ ⊩ L₁ → ⟨ h ∘ k , t ⟩ ⊩ L₂ → ⟨ h ∘ k , u ⟩ ⊩ L₃ →
      a₁ ∘ k ℚo.< s → a₂ ∘ k ℚo.< t → a₃ ∘ k ℚo.< u → R s t u (q ∘ k)

    Pt-later : ∀ {D E} {h : D ⇒ Γ} {q a₁ a₂ a₃ : D ⇒ Qᶜ} (k : E ⇒ D) →
               Pt h q a₁ a₂ a₃ → Pt (h ∘ k) (q ∘ k) (a₁ ∘ k) (a₂ ∘ k) (a₃ ∘ k)
    Pt-later k p k′ s t u m₁ m₂ m₃ l₁ l₂ l₃ =
      R-resp sym-assoc (p (k ∘ k′) s t u (rh {φ = L₁} m₁) (rh {φ = L₂} m₂) (rh {φ = L₃} m₃) (ra l₁) (ra l₂) (ra l₃))
      where
      rh : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {w} → ⟨ (_ ∘ k) ∘ k′ , w ⟩ ⊩ φ → ⟨ _ ∘ (k ∘ k′) , w ⟩ ⊩ φ
      rh {φ} = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ assoc refl)
      ra : ∀ {x : _ ⇒ Qᶜ} {w} → (x ∘ k) ∘ k′ ℚo.< w → x ∘ (k ∘ k′) ℚo.< w
      ra = ℚo.<-resp-≈ assoc refl

    Pt-now : ∀ {D} {h : D ⇒ Γ} {q a₁ a₂ a₃ : D ⇒ Qᶜ} → Pt h q a₁ a₂ a₃ →
             ∀ {s t u} → ⟨ h , s ⟩ ⊩ L₁ → ⟨ h , t ⟩ ⊩ L₂ → ⟨ h , u ⟩ ⊩ L₃ →
             a₁ ℚo.< s → a₂ ℚo.< t → a₃ ℚo.< u → R s t u q
    Pt-now p {s} {t} {u} m₁ m₂ m₃ l₁ l₂ l₃ =
      R-resp identityʳ (p id s t u (rh {φ = L₁} m₁) (rh {φ = L₂} m₂) (rh {φ = L₃} m₃) (ra l₁) (ra l₂) (ra l₃))
      where
      rh : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {w} → ⟨ _ , w ⟩ ⊩ φ → ⟨ _ ∘ id , w ⟩ ⊩ φ
      rh {φ} = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ identityʳ) refl)
      ra : ∀ {x w : _ ⇒ Qᶜ} → x ℚo.< w → x ∘ id ℚo.< w
      ra = ℚo.<-resp-≈ (⟺ identityʳ) refl

    Pt-resp : ∀ {D} {h h′ : D ⇒ Γ} {q q′ a₁ a₂ a₃ : D ⇒ Qᶜ} → h ≈ h′ → q ≈ q′ →
              Pt h q a₁ a₂ a₃ → Pt h′ q′ a₁ a₂ a₃
    Pt-resp eh eq p k s t u m₁ m₂ m₃ l₁ l₂ l₃ =
      R-resp (eq ⟩∘⟨refl) (p k s t u (rh {φ = L₁} m₁) (rh {φ = L₂} m₂) (rh {φ = L₃} m₃) l₁ l₂ l₃)
      where
      rh : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {w} → ⟨ _ ∘ k , w ⟩ ⊩ φ → ⟨ _ ∘ k , w ⟩ ⊩ φ
      rh {φ} = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (⟺ eh ⟩∘⟨refl) refl)

  module LoP = PtM (λ s t u q → q ℚo.< (s ℚ.· t) ℚ.· u) (λ eq → ℚo.<-resp-≈ eq refl)
  module HiP = PtM (λ s t u q → s ℚ.· (t ℚ.· u) ℚo.< q) (λ eq → ℚo.<-resp-≈ refl eq)

  -- unfolding q ∈ L((xy)z)
  lowPt : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ MulLₛ P₁₂ P₁₂′ L₃ U₃ →
          (∀ {E} (k : E ⇒ D) (a₁ a₂ a₃ : E ⇒ Qᶜ) →
             ⟨ g ∘ k , a₁ ⟩ ⊩ L₁ → ⟨ g ∘ k , a₂ ⟩ ⊩ L₂ → ⟨ g ∘ k , a₃ ⟩ ⊩ L₃ →
             LoP.Pt (g ∘ k) (q ∘ k) a₁ a₂ a₃ → IsInitial E) →
          IsInitial D
  lowPt {D} g q m κ = go₀ (Lower.Mul-elim P₁₂ P₁₂′ L₃ U₃ g q m)
    where
    go₀ : Σ[ c ∈ Cover D ] Σ[ B ∈ Box P₁₂ P₁₂′ L₃ U₃ (g ∘ cover c) ] Below (q ∘ cover c) B → IsInitial D
    go₀ (c₀ , box A B c d A∈ B∈ c∈ d∈ , ((qAc , qAd) , (qBc , qBd))) =
      initial-local c₀ (go₁ (Lower.Mul-elim L₁ U₁ L₂ U₂ (g ∘ C₀) A A∈))
      where
      C₀ = cover c₀
      go₁ : Σ[ c ∈ Cover (Γ′ c₀) ] Σ[ P ∈ Box L₁ U₁ L₂ U₂ ((g ∘ C₀) ∘ cover c) ] Below (A ∘ cover c) P →
            IsInitial (Γ′ c₀)
      go₁ (c₁ , box a b m n a∈ b∈ m∈ n∈ , ((Aam , Aan) , (Abm , Abn))) =
        initial-local c₁ (go₂ (Upper.Mul-elim L₁ U₁ L₂ U₂ ((g ∘ C₀) ∘ C₁) (B ∘ C₁) (later P₁₂′ C₁ B∈)))
        where
        C₁ = cover c₁
        go₂ : Σ[ c ∈ Cover (Γ′ c₁) ] Σ[ P ∈ Box L₁ U₁ L₂ U₂ (((g ∘ C₀) ∘ C₁) ∘ cover c) ]
                Above ((B ∘ C₁) ∘ cover c) P → IsInitial (Γ′ c₁)
        go₂ (c₂ , box a′ b′ m′ n′ a′∈ b′∈ m′∈ n′∈ , ((amB , anB) , (bmB , bnB))) =
          initial-local c₂ (above ic₁ H (later L₁ C₂ a∈) a′∈ κ₁)
          where
          C₂ = cover c₂
          H = ((g ∘ C₀) ∘ C₁) ∘ C₂
          κ₁ : ∀ {E} (k₁ : E ⇒ Γ′ c₂) (x : E ⇒ Qᶜ) → ⟨ H ∘ k₁ , x ⟩ ⊩ L₁ →
               (a ∘ C₂) ∘ k₁ ℚo.< x → a′ ∘ k₁ ℚo.< x → IsInitial E
          κ₁ {E} k₁ x x∈ ax a′x = above ic₂ (H ∘ k₁) (later L₂ k₁ (later L₂ C₂ m∈)) (later L₂ k₁ m′∈) κ₂
            where
            κ₂ : ∀ {E′} (k₂ : E′ ⇒ E) (y : E′ ⇒ Qᶜ) → ⟨ (H ∘ k₁) ∘ k₂ , y ⟩ ⊩ L₂ →
                 ((m ∘ C₂) ∘ k₁) ∘ k₂ ℚo.< y → (m′ ∘ k₁) ∘ k₂ ℚo.< y → IsInitial E′
            κ₂ {E′} k₂ y y∈ my m′y =
              κ K (x ∘ k₂) y c* (rs {φ = L₁} (later L₁ k₂ x∈)) (rs {φ = L₂} y∈) (rs {φ = L₃} c*∈)
                (LoP.Pt-resp (re g) (re q) pt)
              where
              K = C₀ ∘ (C₁ ∘ (C₂ ∘ (k₁ ∘ k₂)))
              H′ = (H ∘ k₁) ∘ k₂
              re : ∀ {Y} (z : D ⇒ Y) → ((((z ∘ C₀) ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂ ≈ z ∘ K
              re z = assoc ○ assoc ○ assoc ○ assoc
              rs : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {w} → ⟨ H′ , w ⟩ ⊩ φ → ⟨ g ∘ K , w ⟩ ⊩ φ
              rs {φ} = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (re g) refl)
              c* = (((c ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂
              c*∈ : ⟨ H′ , c* ⟩ ⊩ L₃
              c*∈ = later L₃ k₂ (later L₃ k₁ (later L₃ C₂ (later L₃ C₁ c∈)))
              pt : LoP.Pt H′ (((((q ∘ C₀) ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂) (x ∘ k₂) y c*
              pt {F} k₃ s t u s∈ t∈ u∈ xs yt cu =
                interior-lo A<st st<B cu ud (L5 qAc) (L5 qAd) (L5 qBc) (L5 qBd)
                where
                L4 : ∀ {x y z : Γ′ c₁ ⇒ Qᶜ} → x ℚo.< y ℚ.· z →
                     (((x ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃ ℚo.< ((((y ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃) ℚ.· ((((z ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃)
                L4 p = mvL k₃ (mvL k₂ (mvL k₁ (mvL C₂ p)))
                L5 : ∀ {x y z : Γ′ c₀ ⇒ Qᶜ} → x ℚo.< y ℚ.· z →
                     ((((x ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃
                       ℚo.< (((((y ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃) ℚ.· (((((z ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃)
                L5 p = L4 (mvL C₁ p)
                H3 : ∀ {x y z : Γ′ c₂ ⇒ Qᶜ} → y ℚ.· z ℚo.< x →
                     (((y ∘ k₁) ∘ k₂) ∘ k₃) ℚ.· (((z ∘ k₁) ∘ k₂) ∘ k₃) ℚo.< ((x ∘ k₁) ∘ k₂) ∘ k₃
                H3 p = mvH k₃ (mvH k₂ (mvH k₁ p))
                G = H′ ∘ k₃
                as = ℚo.<-trans (mv k₃ (mv k₂ ax)) xs
                a′s = ℚo.<-trans (mv k₃ (mv k₂ a′x)) xs
                sb = Cuts.L<U ic₁ G s∈ (later U₁ k₃ (later U₁ k₂ (later U₁ k₁ (later U₁ C₂ b∈))))
                sb′ = Cuts.L<U ic₁ G s∈ (later U₁ k₃ (later U₁ k₂ (later U₁ k₁ b′∈)))
                mt = ℚo.<-trans (mv k₃ my) yt
                m′t = ℚo.<-trans (mv k₃ m′y) yt
                tn = Cuts.L<U ic₂ G t∈ (later U₂ k₃ (later U₂ k₂ (later U₂ k₁ (later U₂ C₂ n∈))))
                tn′ = Cuts.L<U ic₂ G t∈ (later U₂ k₃ (later U₂ k₂ (later U₂ k₁ n′∈)))
                ud = Cuts.L<U ic₃ G u∈ (later U₃ k₃ (later U₃ k₂ (later U₃ k₁ (later U₃ C₂ (later U₃ C₁ d∈)))))
                A<st = interior-lo as sb mt tn (L4 Aam) (L4 Aan) (L4 Abm) (L4 Abn)
                st<B = interior-hi a′s sb′ m′t tn′ (H3 amB) (H3 anB) (H3 bmB) (H3 bnB)

