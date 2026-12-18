{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- The rules of differentiation for uniform derivatives on [ l , u ]
-- (Data.Real.Abstract.Derivative.Base), each with an explicit modulus.
-- Bounds are explicit natural-number hypotheses, ∣ g x ∣ ≤ fromℕ K on
-- [ l , u ]: boundedness of a differentiable function is not proved here
-- (in an Archimedean field Data.Real.Abstract.Field.Modulus.bound-ℕ turns
-- any bound into such a K).
--
--   constants, identity, sum, negation, constant multiple (∣ c ∣ ≤ fromℕ K)
--   product   (f * g)′ = f′ * g + f * g′         bounds on f, g, f′, g′
--   quotient  h = f / g, given by  h * g ≈ f  and
--             h′ * (g * g) ≈ f′ * g - f * g′ ,    1/[1+ K ] ≤ ∣ g ∣, bounds
--             on h, h′, g′  (division by g is only by spec, so no proofs of
--             g x # 0 are needed to form h)
--   chain     (g ∘ f)′ = (g′ ∘ f) * f′           f maps [ l , u ] into [ c , d ]
------------------------------------------------------------------------

open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Derivative.Rules
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)

open IsOrderedHeytingField F
open import Data.Real.Abstract.Field.Properties F
open import Data.Real.Abstract.Archimedean F using (fromℕ)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 0<1/[1+])
open import Data.Real.Abstract.Field.Abs F L
open import Data.Real.Abstract.Field.Modulus F using (fromℕ-*)
open import Data.Real.Abstract.Derivative.Base F L
open import Data.Real.Abstract.Derivative.Small F L

private
  CR : CommutativeRing a ℓ
  CR = record { isCommutativeRing = isCommutativeRing }

open import Data.Real.Abstract.Solver.Ring CR

private
  -- cancel an element apart from 0 on the right
  cancel-ʳ : ∀ {c} → c # 0# → ∀ {s t} → (s * c) ≈ (t * c) → s ≈ t
  cancel-ʳ {c} q {s} {t} e =
    trans (sym (*-⁻¹-cancelʳ q s)) (trans (*-cong e refl) (*-⁻¹-cancelʳ q t))

  -- h′ * g = f′ - h * g′, from h′ * (g * g) = f′ * g - f * g′, h * g = f and g # 0
  quot-h′ : ∀ {gx hx fx P Q H} → gx # 0# → (H * (gx * gx)) ≈ ((P * gx) - (fx * Q)) →
            (hx * gx) ≈ fx → (H * gx) ≈ (P - (hx * Q))
  quot-h′ {gx} {hx} {fx} {P} {Q} {H} q h′spec e₂ = cancel-ʳ q chain
    where
    chain : ((H * gx) * gx) ≈ ((P - (hx * Q)) * gx)
    chain = trans (*-assoc H gx gx)
              (trans h′spec
                (trans (+-cong refl (-‿cong (*-cong (sym e₂) refl)))
                       (solve 4 (λ p g h q → p :* g :- (h :* g) :* q := (p :- h :* q) :* g) refl P gx hx Q)))

  -- the identity behind the quotient rule:
  --   g y * (h y - h x - h′ x d)  =  r_f - h x r_g - (g′ h′ d) d - r_g (h′ d)
  quot-eq : ∀ {fx fy gx gy hx hy P Q H} d → (hy * gy) ≈ fy → (hx * gx) ≈ fx →
            (H * gx) ≈ (P - (hx * Q)) →
            (gy * ((hy - hx) - (H * d))) ≈
            (((((fy - fx) - (P * d)) + ((- hx) * ((gy - gx) - (Q * d))))
              + (((- (Q * H)) * d) * d)) + ((- ((gy - gx) - (Q * d))) * (H * d)))
  quot-eq {fx} {fy} {gx} {gy} {hx} {hy} {P} {Q} {H} d e₁ e₂ e₃ =
    trans (solve 10 (λ fx fy gx gy hx hy P Q H d →
             gy :* ((hy :- hx) :- H :* d)
             := (((fy :- fx) :- P :* d) :+ (:- hx) :* ((gy :- gx) :- Q :* d)
                  :+ ((:- (Q :* H)) :* d) :* d) :+ (:- ((gy :- gx) :- Q :* d)) :* (H :* d)
                :+ ((((gy :* hy) :- fy) :- ((hx :* gx) :- fx)) :- ((gx :* H) :- (P :- hx :* Q)) :* d))
             refl fx fy gx gy hx hy P Q H d)
      (trans (+-cong refl zero-part) (+-identityʳ _))
    where
    z₁ : ((gy * hy) - fy) ≈ 0#
    z₁ = trans (+-cong (trans (*-comm gy hy) e₁) refl) (-‿inverseʳ fy)

    z₂ : ((hx * gx) - fx) ≈ 0#
    z₂ = trans (+-cong e₂ refl) (-‿inverseʳ fx)

    z₃ : ((gx * H) - (P - (hx * Q))) ≈ 0#
    z₃ = trans (+-cong (trans (*-comm gx H) e₃) refl) (-‿inverseʳ (P - (hx * Q)))

    zero-part : ((((gy * hy) - fy) - ((hx * gx) - fx)) - (((gx * H) - (P - (hx * Q))) * d)) ≈ 0#
    zero-part = trans (+-cong (+-cong z₁ (-‿cong z₂)) (-‿cong (*-cong z₃ refl)))
                      (solve 1 (λ d → (con (+ 0) :- con (+ 0)) :- con (+ 0) :* d := con (+ 0)) refl d)

module _ {l u : A} where

  derivative-resp-f′ : ∀ {f f′ g′ : A → A} → (∀ x → x ∈[ l , u ] → f′ x ≈ g′ x) →
                       IsDerivative l u f f′ → IsDerivative l u f g′
  derivative-resp-f′ {f} {f′} {g′} eq D = small⇒derivative
    (small-≈ (λ x y x∈ y∈ → +-cong refl (-‿cong (*-cong (eq x x∈) refl))) (derivative⇒small D))

  derivative-resp-f : ∀ {f g f′ : A → A} → (∀ x → x ∈[ l , u ] → f x ≈ g x) →
                      IsDerivative l u f f′ → IsDerivative l u g f′
  derivative-resp-f {f} {g} {f′} eq D = small⇒derivative
    (small-≈ (λ x y x∈ y∈ → +-cong (+-cong (eq y y∈) (-‿cong (eq x x∈))) refl) (derivative⇒small D))

  derivative-const : ∀ c → IsDerivative l u (λ _ → c) (λ _ → 0#)
  derivative-const c = small⇒derivative
    (small-≈ (λ x y _ _ → sym (solve 3 (λ c y x → (c :- c) :- con (+ 0) :* (y :- x) := con (+ 0)) refl c y x)) small-0)

  derivative-id : IsDerivative l u (λ x → x) (λ _ → 1#)
  derivative-id = small⇒derivative
    (small-≈ (λ x y _ _ → sym (solve 2 (λ y x → (y :- x) :- con (+ 1) :* (y :- x) := con (+ 0)) refl y x)) small-0)

  derivative-+ : ∀ {f f′ g g′ : A → A} → IsDerivative l u f f′ → IsDerivative l u g g′ →
                 IsDerivative l u (λ x → f x + g x) (λ x → f′ x + g′ x)
  derivative-+ {f} {f′} {g} {g′} Df Dg = small⇒derivative
    (small-≈ (λ x y _ _ →
       solve 8 (λ fy fx gy gx p q y x →
                  ((fy :- fx) :- p :* (y :- x)) :+ ((gy :- gx) :- q :* (y :- x))
                  := ((fy :+ gy) :- (fx :+ gx)) :- (p :+ q) :* (y :- x))
         refl (f y) (f x) (g y) (g x) (f′ x) (g′ x) y x)
       (small-+ (derivative⇒small Df) (derivative⇒small Dg)))

  derivative-neg : ∀ {f f′ : A → A} → IsDerivative l u f f′ →
                   IsDerivative l u (λ x → - f x) (λ x → - f′ x)
  derivative-neg {f} {f′} D = small⇒derivative
    (small-≈ (λ x y _ _ →
       solve 5 (λ fy fx p y x → :- ((fy :- fx) :- p :* (y :- x))
                  := (:- fy :- :- fx) :- (:- p) :* (y :- x))
         refl (f y) (f x) (f′ x) y x)
       (small-neg (derivative⇒small D)))

  derivative-const-* : ∀ {f f′ : A → A} c K → ∣ c ∣ ≤ fromℕ K → IsDerivative l u f f′ →
                       IsDerivative l u (λ x → c * f x) (λ x → c * f′ x)
  derivative-const-* {f} {f′} c K bc D = small⇒derivative
    (small-≈ (λ x y _ _ →
       solve 6 (λ c fy fx p y x → c :* ((fy :- fx) :- p :* (y :- x))
                  := (c :* fy :- c :* fx) :- (c :* p) :* (y :- x))
         refl c (f y) (f x) (f′ x) y x)
       (small-* {k = λ _ _ → c} K (λ _ _ _ _ → bc) (derivative⇒small D)))

  derivative-* : ∀ {f f′ g g′ : A → A} Kf Kg Kf′ Kg′ →
                 (∀ x → x ∈[ l , u ] → ∣ f x ∣ ≤ fromℕ Kf) →
                 (∀ x → x ∈[ l , u ] → ∣ g x ∣ ≤ fromℕ Kg) →
                 (∀ x → x ∈[ l , u ] → ∣ f′ x ∣ ≤ fromℕ Kf′) →
                 (∀ x → x ∈[ l , u ] → ∣ g′ x ∣ ≤ fromℕ Kg′) →
                 IsDerivative l u f f′ → IsDerivative l u g g′ →
                 IsDerivative l u (λ x → f x * g x) (λ x → (f′ x * g x) + (f x * g′ x))
  derivative-* {f} {f′} {g} {g′} Kf Kg Kf′ Kg′ bf bg bf′ bg′ Df Dg = small⇒derivative
    (small-≈ (λ x y _ _ →
       solve 8 (λ fy fx gy gx p q y x →
                  (fx :* ((gy :- gx) :- q :* (y :- x)) :+ gx :* ((fy :- fx) :- p :* (y :- x)))
                    :+ (fy :- fx) :* (gy :- gx)
                  := (fy :* gy :- fx :* gx) :- (p :* gx :+ fx :* q) :* (y :- x))
         refl (f y) (f x) (g y) (g x) (f′ x) (g′ x) y x)
       (small-+
         (small-+ (small-* {k = λ x _ → f x} Kf (λ x _ x∈ _ → bf x x∈) (derivative⇒small Dg))
                  (small-* {k = λ x _ → g x} Kg (λ x _ x∈ _ → bg x x∈) (derivative⇒small Df)))
         (small-lip (derivative⇒lip Kf′ Df bf′) (derivative⇒lip Kg′ Dg bg′))))

  derivative-/ : ∀ {f f′ g g′ h h′ : A → A} K Kh Kh′ Kg′ →
                 (∀ x → x ∈[ l , u ] → 1/[1+ K ] ≤ ∣ g x ∣) →
                 (∀ x → x ∈[ l , u ] → ∣ h x ∣ ≤ fromℕ Kh) →
                 (∀ x → x ∈[ l , u ] → ∣ h′ x ∣ ≤ fromℕ Kh′) →
                 (∀ x → x ∈[ l , u ] → ∣ g′ x ∣ ≤ fromℕ Kg′) →
                 (∀ x → x ∈[ l , u ] → (h x * g x) ≈ f x) →
                 (∀ x → x ∈[ l , u ] → (h′ x * (g x * g x)) ≈ ((f′ x * g x) - (f x * g′ x))) →
                 IsDerivative l u f f′ → IsDerivative l u g g′ →
                 IsDerivative l u h h′
  derivative-/ {f} {f′} {g} {g′} {h} {h′} K Kh Kh′ Kg′ lb bh bh′ bg′ hspec h′spec Df Dg =
    small⇒derivative (small-div {v = λ _ y → g y} K (λ x y x∈ y∈ → lb y y∈) eq S)
    where
    gx#0 : ∀ {x} → x ∈[ l , u ] → g x # 0#
    gx#0 {x} x∈ = 0<∣x∣⇒#0 (<-≤-trans {0#} {1/[1+ K ]} {∣ g x ∣} (0<1/[1+] K) (lb x x∈))

    h′g : ∀ {x} → x ∈[ l , u ] → (h′ x * g x) ≈ (f′ x - (h x * g′ x))
    h′g {x} x∈ = quot-h′ (gx#0 x∈) (h′spec x x∈) (hspec x x∈)

    -- bound for the coefficient of the lipschitz term (g′ h′)
    b₁ : ∀ {x} → x ∈[ l , u ] → ∣ - (g′ x * h′ x) ∣ ≤ fromℕ (Kg′ ℕ.* Kh′)
    b₁ {x} x∈ = ≤-trans {∣ - (g′ x * h′ x) ∣} {fromℕ Kg′ * fromℕ Kh′} {fromℕ (Kg′ ℕ.* Kh′)}
                (≤-respˡ-≈ (sym (∣-x∣≈∣x∣ (g′ x * h′ x))) (∣*∣≤ (bg′ x x∈) (bh′ x x∈)))
                (≤-reflexive (sym (fromℕ-* Kg′ Kh′)))

    S : IsSmall l u (λ x y → (((remainder f f′ x y + ((- h x) * remainder g g′ x y))
                                + (((- (g′ x * h′ x)) * (y - x)) * (y - x)))
                               + ((- remainder g g′ x y) * (h′ x * (y - x)))))
    S = small-+
          (small-+
            (small-+ (derivative⇒small Df)
                     (small-* {k = λ x _ → - h x} Kh
                        (λ x _ x∈ _ → ≤-respˡ-≈ (sym (∣-x∣≈∣x∣ (h x))) (bh x x∈))
                        (derivative⇒small Dg)))
            (small-lip (lip-* {l} {u} {Kg′ ℕ.* Kh′} {1} {k = λ x _ → - (g′ x * h′ x)} (λ x _ x∈ _ → b₁ x∈) (lip-id {l} {u})) (lip-id {l} {u})))
          (small-lip (small⇒lip (small-neg (derivative⇒small Dg)))
                     (lip-* {l} {u} {Kh′} {1} {k = λ x _ → h′ x} (λ x _ x∈ _ → bh′ x x∈) (lip-id {l} {u})))

    eq : ∀ x y → x ∈[ l , u ] → y ∈[ l , u ] →
         (g y * remainder h h′ x y) ≈
         ((((remainder f f′ x y + ((- h x) * remainder g g′ x y))
             + (((- (g′ x * h′ x)) * (y - x)) * (y - x)))
            + ((- remainder g g′ x y) * (h′ x * (y - x)))))
    eq x y x∈ y∈ = quot-eq (y - x) (hspec y y∈) (hspec x x∈) (h′g x∈)

-- Chain rule: f maps [ l , u ] into [ c , d ], g is differentiable on [ c , d ].
derivative-∘ : ∀ {l u c d : A} {f f′ g g′ : A → A} Kf′ Kg′ →
               (∀ x → x ∈[ l , u ] → f x ∈[ c , d ]) →
               (∀ x → x ∈[ l , u ] → ∣ f′ x ∣ ≤ fromℕ Kf′) →
               (∀ y → y ∈[ c , d ] → ∣ g′ y ∣ ≤ fromℕ Kg′) →
               IsDerivative l u f f′ → IsDerivative c d g g′ →
               IsDerivative l u (λ x → g (f x)) (λ x → g′ (f x) * f′ x)
derivative-∘ {l} {u} {c} {d} {f} {f′} {g} {g′} Kf′ Kg′ maps bf′ bg′ Df Dg = small⇒derivative
  (small-≈ (λ x y _ _ →
     solve 8 (λ gfy gfx gp p fy fx y x →
                gp :* ((fy :- fx) :- p :* (y :- x)) :+ ((gfy :- gfx) :- gp :* (fy :- fx))
                := (gfy :- gfx) :- (gp :* p) :* (y :- x))
       refl (g (f y)) (g (f x)) (g′ (f x)) (f′ x) (f y) (f x) y x)
     (small-+ (small-* {k = λ x _ → g′ (f x)} Kg′ (λ x _ x∈ _ → bg′ (f x) (maps x x∈)) (derivative⇒small Df))
              (small-∘ {s = remainder g g′} f {K = suc Kf′} maps (derivative⇒lip Kf′ Df bf′) (derivative⇒small Dg))))
