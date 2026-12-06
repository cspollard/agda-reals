{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Associativity of the product of cuts (M7), as cross-disjointness:
-- no q lies both in L((xy)z) and in U(x(yz)). Unfolding both gives
-- boxes for x, y, z; points s ∈ L x, t ∈ L y, u ∈ L z above all their
-- lower ends lie inside every box, so q < (st)u = s(tu) < q.
-- Properties.CutIncl turns this into equality of the cuts.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)
open import Categories.Category.Complete.Finitely using (FinitelyComplete)
open import Categories.Object.NaturalNumbers.Parametrized using (ParametrizedNNO)
import Categories.Object.OrderedField as OF
import Categories.Object.NumberObjects as NO

module Categories.Object.Reals.Properties.ProductAssoc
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
open import Categories.Object.Reals.Properties.ProductPoints regular extensive pnno isRationals
  using (later; mv; mvL; mvH; above; module Points)
open import Categories.Object.Initial 𝒞 using (IsInitial)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open Equivalence using (to)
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

module _ {Γ} {L₁ U₁ L₂ U₂ L₃ U₃ : Sub (Γ ×ᶜ Qᶜ)}
  (ic₁ : S.IsCut isRationals L₁ U₁) (ic₂ : S.IsCut isRationals L₂ U₂) (ic₃ : S.IsCut isRationals L₃ U₃) where

  open Points ic₁ ic₂ ic₃ using (module LoP; module HiP; lowPt)

  private
    P₁₂ P₁₂′ P₂₃ P₂₃′ : Sub (Γ ×ᶜ Qᶜ)
    P₁₂ = MulLₛ L₁ U₁ L₂ U₂
    P₁₂′ = MulUₛ L₁ U₁ L₂ U₂
    P₂₃ = MulLₛ L₂ U₂ L₃ U₃
    P₂₃′ = MulUₛ L₂ U₂ L₃ U₃

  -- unfolding q ∈ U(x(yz))
  highPt : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) → ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ P₂₃ P₂₃′ →
           (∀ {E} (k : E ⇒ D) (a₁ a₂ a₃ : E ⇒ Qᶜ) →
              ⟨ g ∘ k , a₁ ⟩ ⊩ L₁ → ⟨ g ∘ k , a₂ ⟩ ⊩ L₂ → ⟨ g ∘ k , a₃ ⟩ ⊩ L₃ →
              HiP.Pt (g ∘ k) (q ∘ k) a₁ a₂ a₃ → IsInitial E) →
           IsInitial D
  highPt {D} g q m κ = go₀ (Upper.Mul-elim L₁ U₁ P₂₃ P₂₃′ g q m)
    where
    go₀ : Σ[ c ∈ Cover D ] Σ[ B ∈ Box L₁ U₁ P₂₃ P₂₃′ (g ∘ cover c) ] Above (q ∘ cover c) B → IsInitial D
    go₀ (c₀ , box a b A B a∈ b∈ A∈ B∈ , ((aAq , aBq) , (bAq , bBq))) =
      initial-local c₀ (go₁ (Lower.Mul-elim L₂ U₂ L₃ U₃ (g ∘ C₀) A A∈))
      where
      C₀ = cover c₀
      go₁ : Σ[ c ∈ Cover (Γ′ c₀) ] Σ[ P ∈ Box L₂ U₂ L₃ U₃ ((g ∘ C₀) ∘ cover c) ] Below (A ∘ cover c) P →
            IsInitial (Γ′ c₀)
      go₁ (c₁ , box m n c d m∈ n∈ c∈ d∈ , ((Amc , Amd) , (Anc , And))) =
        initial-local c₁ (go₂ (Upper.Mul-elim L₂ U₂ L₃ U₃ ((g ∘ C₀) ∘ C₁) (B ∘ C₁) (later P₂₃′ C₁ B∈)))
        where
        C₁ = cover c₁
        go₂ : Σ[ c ∈ Cover (Γ′ c₁) ] Σ[ P ∈ Box L₂ U₂ L₃ U₃ (((g ∘ C₀) ∘ C₁) ∘ cover c) ]
                Above ((B ∘ C₁) ∘ cover c) P → IsInitial (Γ′ c₁)
        go₂ (c₂ , box m′ n′ c′ d′ m′∈ n′∈ c′∈ d′∈ , ((mcB , mdB) , (ncB , ndB))) =
          initial-local c₂ (above ic₂ H (later L₂ C₂ m∈) m′∈ κ₁)
          where
          C₂ = cover c₂
          H = ((g ∘ C₀) ∘ C₁) ∘ C₂
          κ₁ : ∀ {E} (k₁ : E ⇒ Γ′ c₂) (y : E ⇒ Qᶜ) → ⟨ H ∘ k₁ , y ⟩ ⊩ L₂ →
               (m ∘ C₂) ∘ k₁ ℚo.< y → m′ ∘ k₁ ℚo.< y → IsInitial E
          κ₁ {E} k₁ y y∈ my m′y = above ic₃ (H ∘ k₁) (later L₃ k₁ (later L₃ C₂ c∈)) (later L₃ k₁ c′∈) κ₂
            where
            κ₂ : ∀ {E′} (k₂ : E′ ⇒ E) (z : E′ ⇒ Qᶜ) → ⟨ (H ∘ k₁) ∘ k₂ , z ⟩ ⊩ L₃ →
                 ((c ∘ C₂) ∘ k₁) ∘ k₂ ℚo.< z → (c′ ∘ k₁) ∘ k₂ ℚo.< z → IsInitial E′
            κ₂ {E′} k₂ z z∈ cz c′z =
              κ K a* (y ∘ k₂) z (rs {φ = L₁} a*∈) (rs {φ = L₂} (later L₂ k₂ y∈)) (rs {φ = L₃} z∈)
                (HiP.Pt-resp (re g) (re q) pt)
              where
              K : E′ ⇒ D
              K = C₀ ∘ (C₁ ∘ (C₂ ∘ (k₁ ∘ k₂)))
              H′ : E′ ⇒ Γ
              H′ = (H ∘ k₁) ∘ k₂
              re : ∀ {Y} (w : D ⇒ Y) → ((((w ∘ C₀) ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂ ≈ w ∘ K
              re w = assoc ○ assoc ○ assoc ○ assoc
              rs : ∀ {φ : Sub (Γ ×ᶜ Qᶜ)} {w} → ⟨ H′ , w ⟩ ⊩ φ → ⟨ g ∘ K , w ⟩ ⊩ φ
              rs {φ} = ⊩-resp-≈ {φ = φ} (⟨⟩-cong₂ (re g) refl)
              a* : E′ ⇒ Qᶜ
              a* = (((a ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂
              a*∈ : ⟨ H′ , a* ⟩ ⊩ L₁
              a*∈ = later L₁ k₂ (later L₁ k₁ (later L₁ C₂ (later L₁ C₁ a∈)))
              pt : HiP.Pt H′ (((((q ∘ C₀) ∘ C₁) ∘ C₂) ∘ k₁) ∘ k₂) a* (y ∘ k₂) z
              pt {F} k₃ s t u s∈ t∈ u∈ as yt zu =
                interior-hi as sb A<tu tu<B (H5 aAq) (H5 aBq) (H5 bAq) (H5 bBq)
                where
                M4 : ∀ {Y} → Γ′ c₁ ⇒ Y → F ⇒ Y
                M4 w = (((w ∘ C₂) ∘ k₁) ∘ k₂) ∘ k₃
                M5 : ∀ {Y} → Γ′ c₀ ⇒ Y → F ⇒ Y
                M5 w = M4 (w ∘ C₁)
                M3 : ∀ {Y} → Γ′ c₂ ⇒ Y → F ⇒ Y
                M3 w = ((w ∘ k₁) ∘ k₂) ∘ k₃
                L4 : ∀ {x y z : Γ′ c₁ ⇒ Qᶜ} → x ℚo.< y ℚ.· z → M4 x ℚo.< M4 y ℚ.· M4 z
                L4 p = mvL k₃ (mvL k₂ (mvL k₁ (mvL C₂ p)))
                H5 : ∀ {x y z : Γ′ c₀ ⇒ Qᶜ} → y ℚ.· z ℚo.< x → M5 y ℚ.· M5 z ℚo.< M5 x
                H5 p = mvH k₃ (mvH k₂ (mvH k₁ (mvH C₂ (mvH C₁ p))))
                H3 : ∀ {x y z : Γ′ c₂ ⇒ Qᶜ} → y ℚ.· z ℚo.< x → M3 y ℚ.· M3 z ℚo.< M3 x
                H3 p = mvH k₃ (mvH k₂ (mvH k₁ p))
                G : F ⇒ Γ
                G = H′ ∘ k₃
                sb : s ℚo.< M5 b
                sb = Cuts.L<U ic₁ G s∈ (later U₁ k₃ (later U₁ k₂ (later U₁ k₁ (later U₁ C₂ (later U₁ C₁ b∈)))))
                mt : M4 m ℚo.< t
                mt = ℚo.<-trans (mv k₃ (mv k₂ my)) yt
                m′t : M3 m′ ℚo.< t
                m′t = ℚo.<-trans (mv k₃ (mv k₂ m′y)) yt
                tn : t ℚo.< M4 n
                tn = Cuts.L<U ic₂ G t∈ (later U₂ k₃ (later U₂ k₂ (later U₂ k₁ (later U₂ C₂ n∈))))
                tn′ : t ℚo.< M3 n′
                tn′ = Cuts.L<U ic₂ G t∈ (later U₂ k₃ (later U₂ k₂ (later U₂ k₁ n′∈)))
                cu : M4 c ℚo.< u
                cu = ℚo.<-trans (mv k₃ cz) zu
                c′u : M3 c′ ℚo.< u
                c′u = ℚo.<-trans (mv k₃ c′z) zu
                ud : u ℚo.< M4 d
                ud = Cuts.L<U ic₃ G u∈ (later U₃ k₃ (later U₃ k₂ (later U₃ k₁ (later U₃ C₂ d∈))))
                ud′ : u ℚo.< M3 d′
                ud′ = Cuts.L<U ic₃ G u∈ (later U₃ k₃ (later U₃ k₂ (later U₃ k₁ d′∈)))
                A<tu : M5 A ℚo.< t ℚ.· u
                A<tu = interior-lo mt tn cu ud (L4 Amc) (L4 Amd) (L4 Anc) (L4 And)
                tu<B : t ℚ.· u ℚo.< M5 B
                tu<B = interior-hi m′t tn′ c′u ud′ (H3 mcB) (H3 mdB) (H3 ncB) (H3 ndB)

  -- points s, t, u above both sets of lower ends give q < (st)u = s(tu) < q
  private
    meet : ∀ {D} (h : D ⇒ Γ) (q : D ⇒ Qᶜ) {a₁ a₂ a₃ b₁ b₂ b₃ : D ⇒ Qᶜ} →
           ⟨ h , a₁ ⟩ ⊩ L₁ → ⟨ h , a₂ ⟩ ⊩ L₂ → ⟨ h , a₃ ⟩ ⊩ L₃ →
           ⟨ h , b₁ ⟩ ⊩ L₁ → ⟨ h , b₂ ⟩ ⊩ L₂ → ⟨ h , b₃ ⟩ ⊩ L₃ →
           LoP.Pt h q a₁ a₂ a₃ → HiP.Pt h q b₁ b₂ b₃ → IsInitial D
    meet {D} h q m₁ m₂ m₃ n₁ n₂ n₃ lp hp = above ic₁ h m₁ n₁ κ₁
      where
      κ₁ : ∀ {E} (k : E ⇒ D) (s : E ⇒ Qᶜ) → ⟨ h ∘ k , s ⟩ ⊩ L₁ → _ → _ → IsInitial E
      κ₁ {E} k s s∈ as bs = above ic₂ (h ∘ k) (later L₂ k m₂) (later L₂ k n₂) κ₂
        where
        κ₂ : ∀ {E′} (k′ : E′ ⇒ E) (t : E′ ⇒ Qᶜ) → ⟨ (h ∘ k) ∘ k′ , t ⟩ ⊩ L₂ → _ → _ → IsInitial E′
        κ₂ {E′} k′ t t∈ at bt =
          above ic₃ ((h ∘ k) ∘ k′) (later L₃ k′ (later L₃ k m₃)) (later L₃ k′ (later L₃ k n₃)) κ₃
          where
          κ₃ : ∀ {F} (k″ : F ⇒ E′) (u : F ⇒ Qᶜ) → ⟨ ((h ∘ k) ∘ k′) ∘ k″ , u ⟩ ⊩ L₃ → _ → _ → IsInitial F
          κ₃ {F} k″ u u∈ au bu = ℚo.<-asym lo (ℚo.<-resp-≈ (QH.sym F (QH.*-assoc F S T u)) refl hi)
            where
            S T : F ⇒ Qᶜ
            S = (s ∘ k′) ∘ k″
            T = t ∘ k″
            S∈ : ⟨ ((h ∘ k) ∘ k′) ∘ k″ , S ⟩ ⊩ L₁
            S∈ = later L₁ k″ (later L₁ k′ s∈)
            T∈ : ⟨ ((h ∘ k) ∘ k′) ∘ k″ , T ⟩ ⊩ L₂
            T∈ = later L₂ k″ t∈
            lo : ((q ∘ k) ∘ k′) ∘ k″ ℚo.< (S ℚ.· T) ℚ.· u
            lo = LoP.Pt-now (LoP.Pt-later k″ (LoP.Pt-later k′ (LoP.Pt-later k lp))) S∈ T∈ u∈
                   (mv k″ (mv k′ as)) (mv k″ at) au
            hi : S ℚ.· (T ℚ.· u) ℚo.< ((q ∘ k) ∘ k′) ∘ k″
            hi = HiP.Pt-now (HiP.Pt-later k″ (HiP.Pt-later k′ (HiP.Pt-later k hp))) S∈ T∈ u∈
                   (mv k″ (mv k′ bs)) (mv k″ bt) bu

  clash : ∀ {D} (g : D ⇒ Γ) (q : D ⇒ Qᶜ) →
          ⟨ g , q ⟩ ⊩ MulLₛ P₁₂ P₁₂′ L₃ U₃ → ⟨ g , q ⟩ ⊩ MulUₛ L₁ U₁ P₂₃ P₂₃′ → IsInitial D
  clash g q l u = lowPt g q l κ
    where
    κ : ∀ {E} (k : E ⇒ _) (a₁ a₂ a₃ : E ⇒ Qᶜ) → ⟨ g ∘ k , a₁ ⟩ ⊩ L₁ → ⟨ g ∘ k , a₂ ⟩ ⊩ L₂ → ⟨ g ∘ k , a₃ ⟩ ⊩ L₃ →
        LoP.Pt (g ∘ k) (q ∘ k) a₁ a₂ a₃ → IsInitial E
    κ k a₁ a₂ a₃ m₁ m₂ m₃ lp = highPt (g ∘ k) (q ∘ k) (later (MulUₛ L₁ U₁ P₂₃ P₂₃′) k u)
      (λ k′ b₁ b₂ b₃ n₁ n₂ n₃ hp →
        meet ((g ∘ k) ∘ k′) ((q ∘ k) ∘ k′) (later L₁ k′ m₁) (later L₂ k′ m₂) (later L₃ k′ m₃)
             n₁ n₂ n₃ (LoP.Pt-later k′ lp) hp)
