{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Thin wrappers connecting the generic equational-theory models for
-- MonoidT, GroupT, and CommRingT to the existing agda-categories and
-- repository records (IsMonoid, IsGroup, IsCommutativeRing,
-- CommutativeRing⇒, and stdlib CommutativeRing on hom-setoids).
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Cartesian using (Cartesian)

module Categories.Object.Algebra.Pilot.Wrappers
  {o ℓ e} {𝒞 : Category o ℓ e} (cartesian : Cartesian 𝒞) where

open import Level using (_⊔_)
open import Algebra.Bundles using () renaming (CommutativeRing to CommutativeRingᴬ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)

open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Cartesian.Monoidal using (module CartesianMonoidal)
open import Categories.Object.Terminal 𝒞 using (module Terminal)
open import Categories.Object.Monoid (CartesianMonoidal.monoidal cartesian) using (IsMonoid)
open import Categories.Object.Group cartesian using (IsGroup)
open import Categories.Object.CommutativeRing cartesian
  using (IsCommutativeRing; CommutativeRing; CommutativeRing⇒)
open import Categories.Morphism.Reasoning 𝒞

open import Categories.Object.Algebra.Pilot.Theory
open import Categories.Object.Algebra.Pilot.Examples
open import Categories.Object.Algebra.Pilot.Layered cartesian as L
  using (fromIsMonoid; fromIsGroup; fromIsCommutativeRing)

open Category 𝒞
open HomReasoning
open Equiv using (refl)
open BinaryProducts (Cartesian.products cartesian)
  using (_×_; ⟨_,_⟩; π₁; π₂; _⁂_; swap; project₁; project₂; ⟨⟩-cong₂; ⟨⟩∘; ⁂∘⟨⟩)
  renaming (η to ⟨⟩-η)
open Terminal (Cartesian.terminal cartesian) using (⊤; !; !-unique)

open InCartesian cartesian

private
  variable
    Γ X : Obj

  env0 : Fin 0 → Γ ⇒ X
  env0 ()

  env1 : Γ ⇒ X → Fin 1 → Γ ⇒ X
  env1 x zero = x

  env2 : Γ ⇒ X → Γ ⇒ X → Fin 2 → Γ ⇒ X
  env2 x y zero       = x
  env2 x y (suc zero) = y

  env3 : Γ ⇒ X → Γ ⇒ X → Γ ⇒ X → Fin 3 → Γ ⇒ X
  env3 x y z zero             = x
  env3 x y z (suc zero)       = y
  env3 x y z (suc (suc zero)) = z

  -- Unpacking arity-0, -1, -2 powers (X ^ 0 = ⊤, X ^ 1 = X × ⊤, X ^ 2 = X × (X × ⊤))
  from^0 : (⊤ ⇒ X) → X ^ 0 ⇒ X
  from^0 c = c

  to^0 : (X ^ 0 ⇒ X) → ⊤ ⇒ X
  to^0 c = c

  from^1 : (X ⇒ X) → X ^ 1 ⇒ X
  from^1 f = f ∘ π₁

  to^1 : (X ^ 1 ⇒ X) → X ⇒ X
  to^1 f = f ∘ ⟨ id , ! ⟩

  from^2 : (X × X ⇒ X) → X ^ 2 ⇒ X
  from^2 m = m ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩

  to^2 : (X ^ 2 ⇒ X) → X × X ⇒ X
  to^2 m = m ∘ ⟨ π₁ , ⟨ π₂ , ! ⟩ ⟩

  from^1-tuple : (f : X ⇒ X) (x : Γ ⇒ X) →
                 from^1 f ∘ tuple (env1 x) ≈ f ∘ x
  from^1-tuple f x = pullʳ project₁

  to^1-∘ : (f : X ^ 1 ⇒ X) (x : Γ ⇒ X) →
           to^1 f ∘ x ≈ f ∘ tuple (env1 x)
  to^1-∘ f x = pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (⟺ (!-unique (! ∘ x))))

  from^2-tuple : (m : X × X ⇒ X) (x y : Γ ⇒ X) →
                 from^2 m ∘ tuple (env2 x y) ≈ m ∘ ⟨ x , y ⟩
  from^2-tuple m x y =
    pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂ ○ project₁))

  to^2-∘ : (m : X ^ 2 ⇒ X) (x y : Γ ⇒ X) →
           to^2 m ∘ ⟨ x , y ⟩ ≈ m ∘ tuple (env2 x y)
  to^2-∘ m x y =
    pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (⟺ (!-unique _))))

  from^2-resp-⁂ : ∀ {Y} (f : X ⇒ Y) (m : X × X ⇒ X) (n : Y × Y ⇒ Y) →
                  f ∘ m ≈ n ∘ (f ⁂ f) →
                  f ∘ from^2 m ≈ from^2 n ∘ (f ^₁ 2)
  from^2-resp-⁂ f m n h =
    pullˡ h
    ○ pullʳ ⁂∘⟨⟩
    ○ ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (pullʳ project₂ ○ pullˡ project₁ ○ assoc)))

  to^2-resp-⁂ : ∀ {Y} (f : X ⇒ Y) (m : X ^ 2 ⇒ X) (n : Y ^ 2 ⇒ Y) →
                f ∘ m ≈ n ∘ (f ^₁ 2) →
                f ∘ to^2 m ≈ to^2 n ∘ (f ⁂ f)
  to^2-resp-⁂ f m n h =
    pullˡ h
    ○ pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl (⁂∘⟨⟩ ○ ⟨⟩-cong₂ refl (identityˡ ○ ⟺ (!-unique _))))
    ○ ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ project₁ (⟨⟩∘ ○ ⟨⟩-cong₂ project₂ (⟺ (!-unique _)))))

  from^1-resp : ∀ {Y} (f : X ⇒ Y) (g : X ⇒ X) (h : Y ⇒ Y) →
                f ∘ g ≈ h ∘ f →
                f ∘ from^1 g ≈ from^1 h ∘ (f ^₁ 1)
  from^1-resp f g h p =
    pullˡ p ○ assoc ○ (refl⟩∘⟨ ⟺ project₁) ○ sym-assoc

  to^1-resp : ∀ {Y} (f : X ⇒ Y) (g : X ^ 1 ⇒ X) (h : Y ^ 1 ⇒ Y) →
              f ∘ g ≈ h ∘ (f ^₁ 1) →
              f ∘ to^1 g ≈ to^1 h ∘ f
  to^1-resp f g h p =
    pullˡ p
    ○ pullʳ (⁂∘⟨⟩ ○ ⟨⟩-cong₂ identityʳ (identityˡ ○ ⟺ (!-unique _)))
    ○ ⟺ (pullʳ (⟨⟩∘ ○ ⟨⟩-cong₂ identityˡ (⟺ (!-unique _))))

------------------------------------------------------------------------
-- MonoidT ↔ IsMonoid

model⇒IsMonoid : (M : Model MonoidT) → IsMonoid (Carrier M)
model⇒IsMonoid M = L.IsMonoidₑ.toIsMonoid record
  { isSemigroupₑ = record
    { isMagmaₑ = record { μ = mul }
    ; assoc    = λ x y z →
        (refl⟩∘⟨ ⟨⟩-cong₂ (to^2-∘ _ x y) refl)
        ○ to^2-∘ _ _ z
        ○ laws M m-assoc (env3 x y z)
        ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ refl (to^2-∘ _ y z)) ○ to^2-∘ _ x _)
    }
  ; η         = interp M m-one
  ; identityˡ = λ x →
      to^2-∘ _ _ x ○ laws M m-identityˡ (env1 x)
  ; identityʳ = λ x →
      to^2-∘ _ x _ ○ laws M m-identityʳ (env1 x)
  }
  where
    mul = to^2 (interp M m-mul)

isMonoid⇒Model : ∀ {X} → IsMonoid X → Model MonoidT
isMonoid⇒Model {X} m = record
  { alg = record
    { Carrier = X
    ; interp  = λ where
        m-mul → from^2 M.μ
        m-one → M.η
    }
  ; laws = λ where
      m-assoc env →
        from^2-tuple M.μ _ _
        ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^2-tuple M.μ _ _) refl
        ○ M.assoc (env zero) (env (suc zero)) (env (suc (suc zero)))
        ○ ⟺ (from^2-tuple M.μ _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^2-tuple M.μ _ _))
      m-identityˡ env →
        from^2-tuple M.μ _ _ ○ M.identityˡ (env zero)
      m-identityʳ env →
        from^2-tuple M.μ _ _ ○ M.identityʳ (env zero)
  }
  where module M = L.IsMonoidₑ (fromIsMonoid m)

------------------------------------------------------------------------
-- GroupT ↔ IsGroup

model⇒IsGroup : (G : Model GroupT) → IsGroup (Carrier G)
model⇒IsGroup G = L.IsGroupₑ.toIsGroup record
  { isMonoidₑ = record
    { isSemigroupₑ = record
      { isMagmaₑ = record { μ = to^2 (interp G g-mul) }
      ; assoc    = λ x y z →
          (refl⟩∘⟨ ⟨⟩-cong₂ (to^2-∘ _ x y) refl)
          ○ to^2-∘ _ _ z
          ○ laws G g-assoc (env3 x y z)
          ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ refl (to^2-∘ _ y z)) ○ to^2-∘ _ x _)
      }
    ; η         = interp G g-one
    ; identityˡ = λ x → to^2-∘ _ _ x ○ laws G g-identityˡ (env1 x)
    ; identityʳ = λ x → to^2-∘ _ x _ ○ laws G g-identityʳ (env1 x)
    }
  ; ι        = to^1 (interp G g-inv)
  ; inverseˡ = λ x →
      (refl⟩∘⟨ ⟨⟩-cong₂ (to^1-∘ _ x) refl) ○ to^2-∘ _ _ x ○ laws G g-inverseˡ (env1 x)
  ; inverseʳ = λ x →
      (refl⟩∘⟨ ⟨⟩-cong₂ refl (to^1-∘ _ x)) ○ to^2-∘ _ x _ ○ laws G g-inverseʳ (env1 x)
  }

isGroup⇒Model : ∀ {X} → IsGroup X → Model GroupT
isGroup⇒Model {X} g = record
  { alg = record
    { Carrier = X
    ; interp  = λ where
        g-mul → from^2 G.μ
        g-one → G.η
        g-inv → from^1 G.ι
    }
  ; laws = λ where
      g-assoc env →
        from^2-tuple G.μ _ _
        ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^2-tuple G.μ _ _) refl
        ○ G.assoc (env zero) (env (suc zero)) (env (suc (suc zero)))
        ○ ⟺ (from^2-tuple G.μ _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^2-tuple G.μ _ _))
      g-identityˡ env → from^2-tuple G.μ _ _ ○ G.identityˡ (env zero)
      g-identityʳ env → from^2-tuple G.μ _ _ ○ G.identityʳ (env zero)
      g-inverseˡ  env →
        from^2-tuple G.μ _ _
        ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^1-tuple G.ι _) refl
        ○ G.inverseˡ (env zero)
      g-inverseʳ  env →
        from^2-tuple G.μ _ _
        ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^1-tuple G.ι _)
        ○ G.inverseʳ (env zero)
  }
  where module G = L.IsGroupₑ (fromIsGroup g)

------------------------------------------------------------------------
-- CommRingT ↔ IsCommutativeRing, homRing, and homomorphisms

model⇒IsCommutativeRingₑ : (R : Model CommRingT) → L.IsCommutativeRingₑ (Carrier R)
model⇒IsCommutativeRingₑ R = record
  { +-isAbelianGroup = record
    { isGroupₑ = record
      { isMonoidₑ = record
        { isSemigroupₑ = record
          { isMagmaₑ = record { μ = add }
          ; assoc    = λ x y z →
              (refl⟩∘⟨ ⟨⟩-cong₂ (to^2-∘ _ x y) refl)
              ○ to^2-∘ _ _ z
              ○ laws R r-+-assoc (env3 x y z)
              ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ refl (to^2-∘ _ y z)) ○ to^2-∘ _ x _)
          }
        ; η         = interp R r-zero
        ; identityˡ = λ x → to^2-∘ _ _ x ○ laws R r-+-identityˡ (env1 x)
        ; identityʳ = λ x → to^2-∘ _ x _ ○ laws R r-+-identityʳ (env1 x)
        }
      ; ι        = neg
      ; inverseˡ = λ x →
          (refl⟩∘⟨ ⟨⟩-cong₂ (to^1-∘ _ x) refl) ○ to^2-∘ _ _ x ○ laws R r-inverseˡ (env1 x)
      ; inverseʳ = λ x →
          (refl⟩∘⟨ ⟨⟩-cong₂ refl (to^1-∘ _ x)) ○ to^2-∘ _ x _ ○ laws R r-inverseʳ (env1 x)
      }
    ; comm = λ x y →
        to^2-∘ _ x y ○ laws R r-+-comm (env2 x y) ○ ⟺ (to^2-∘ _ y x)
    }
  ; ·-isCommutativeMonoid = record
    { isMonoidₑ = record
      { isSemigroupₑ = record
        { isMagmaₑ = record { μ = mul }
        ; assoc    = λ x y z →
            (refl⟩∘⟨ ⟨⟩-cong₂ (to^2-∘ _ x y) refl)
            ○ to^2-∘ _ _ z
            ○ laws R r-·-assoc (env3 x y z)
            ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ refl (to^2-∘ _ y z)) ○ to^2-∘ _ x _)
        }
      ; η         = interp R r-one
      ; identityˡ = λ x → to^2-∘ _ _ x ○ laws R r-·-identityˡ (env1 x)
      ; identityʳ = λ x → to^2-∘ _ x _ ○ laws R r-·-identityʳ (env1 x)
      }
    ; comm = λ x y →
        to^2-∘ _ x y ○ laws R r-·-comm (env2 x y) ○ ⟺ (to^2-∘ _ y x)
    }
  ; distribˡ = λ x y z →
      (refl⟩∘⟨ ⟨⟩-cong₂ refl (to^2-∘ _ y z))
      ○ to^2-∘ _ x _
      ○ laws R r-distribˡ (env3 x y z)
      ○ ⟺ ((refl⟩∘⟨ ⟨⟩-cong₂ (to^2-∘ _ x y) (to^2-∘ _ x z)) ○ to^2-∘ _ _ _)
  }
  where
    add = to^2 (interp R r-add)
    mul = to^2 (interp R r-mul)
    neg = to^1 (interp R r-neg)

model⇒IsCommutativeRing : (R : Model CommRingT) → IsCommutativeRing (Carrier R)
model⇒IsCommutativeRing R = L.IsCommutativeRingₑ.toIsCommutativeRing (model⇒IsCommutativeRingₑ R)

homRing : (R : Model CommRingT) → (Γ : Obj) → CommutativeRingᴬ ℓ e
homRing R Γ = L.IsCommutativeRingₑ.homRing (model⇒IsCommutativeRingₑ R) Γ

isCommutativeRing⇒Model : ∀ {X} → IsCommutativeRing X → Model CommRingT
isCommutativeRing⇒Model {X} r = record
  { alg = record
    { Carrier = X
    ; interp  = λ where
        r-add  → from^2 R.add
        r-zero → R.zero
        r-neg  → from^1 R.neg
        r-mul  → from^2 R.mul
        r-one  → R.one
    }
  ; laws = λ where
      r-+-assoc env →
        from^2-tuple R.add _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^2-tuple R.add _ _) refl
        ○ R.+-assoc (env zero) (env (suc zero)) (env (suc (suc zero)))
        ○ ⟺ (from^2-tuple R.add _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^2-tuple R.add _ _))
      r-+-identityˡ env → from^2-tuple R.add _ _ ○ R.+-identityˡ (env zero)
      r-+-identityʳ env → from^2-tuple R.add _ _ ○ R.+-identityʳ (env zero)
      r-inverseˡ env →
        from^2-tuple R.add _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^1-tuple R.neg _) refl
        ○ R.-‿inverseˡ (env zero)
      r-inverseʳ env →
        from^2-tuple R.add _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^1-tuple R.neg _)
        ○ R.-‿inverseʳ (env zero)
      r-+-comm env →
        from^2-tuple R.add _ _ ○ R.+-comm (env zero) (env (suc zero)) ○ ⟺ (from^2-tuple R.add _ _)
      r-·-assoc env →
        from^2-tuple R.mul _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^2-tuple R.mul _ _) refl
        ○ R.·-assoc (env zero) (env (suc zero)) (env (suc (suc zero)))
        ○ ⟺ (from^2-tuple R.mul _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^2-tuple R.mul _ _))
      r-·-identityˡ env → from^2-tuple R.mul _ _ ○ R.·-identityˡ (env zero)
      r-·-identityʳ env → from^2-tuple R.mul _ _ ○ R.·-identityʳ (env zero)
      r-·-comm env →
        from^2-tuple R.mul _ _ ○ R.·-comm (env zero) (env (suc zero)) ○ ⟺ (from^2-tuple R.mul _ _)
      r-distribˡ env →
        from^2-tuple R.mul _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ refl (from^2-tuple R.add _ _)
        ○ R.distribˡ (env zero) (env (suc zero)) (env (suc (suc zero)))
        ○ ⟺ (from^2-tuple R.add _ _ ○ refl⟩∘⟨ ⟨⟩-cong₂ (from^2-tuple R.mul _ _) (from^2-tuple R.mul _ _))
  }
  where module R = L.IsCommutativeRingₑ (fromIsCommutativeRing r)

model⇒RingHom : ∀ {R S : Model CommRingT} → Model⇒ R S →
                 CommutativeRing⇒ (record { isCommutativeRing = model⇒IsCommutativeRing R })
                                  (record { isCommutativeRing = model⇒IsCommutativeRing S })
model⇒RingHom f = record
  { arr           = arr f
  ; preserves-add = to^2-resp-⁂ (arr f) _ _ (preserves f r-add)
  ; preserves-mul = to^2-resp-⁂ (arr f) _ _ (preserves f r-mul)
  ; preserves-0   = preserves f r-zero ○ identityʳ
  ; preserves-1   = preserves f r-one ○ identityʳ
  }

ringHom⇒Model⇒ : ∀ {R S : CommutativeRing} → CommutativeRing⇒ R S →
                 Model⇒ (isCommutativeRing⇒Model (CommutativeRing.isCommutativeRing R))
                        (isCommutativeRing⇒Model (CommutativeRing.isCommutativeRing S))
ringHom⇒Model⇒ {R} {S} f = record
  { arr       = F.arr
  ; preserves = λ where
      r-add  → from^2-resp-⁂ F.arr R.add S.add F.preserves-add
      r-zero → F.preserves-0 ○ ⟺ identityʳ
      r-neg  → from^1-resp F.arr R.neg S.neg F.preserves-neg
      r-mul  → from^2-resp-⁂ F.arr R.mul S.mul F.preserves-mul
      r-one  → F.preserves-1 ○ ⟺ identityʳ
  }
  where
    module R = CommutativeRing R
    module S = CommutativeRing S
    module F = CommutativeRing⇒ f
