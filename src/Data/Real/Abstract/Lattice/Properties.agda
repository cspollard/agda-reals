{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Properties of pseudo-ordered lattices: join and meet are least upper
-- and greatest lower bounds for _≤_, the semilattice laws, absorption
-- and distributivity (Bridges–Vîță, §2.1), so that every pseudo-ordered
-- lattice is a stdlib distributive lattice for _≈_.
--
--   x≤y⇒x⊔y≈y, y≤x⇒x⊔y≈x, x≤y⇒x⊓y≈x, y≤x⇒x⊓y≈y
--             a join (meet) of comparable elements is the larger
--             (smaller) one
--   ⊔-mono-≤, ⊓-mono-≤   monotone in both arguments
--   ⊔-unique  an upper bound of x and y below every strict upper bound
--             of both is x ⊔ y (joins are unique)
------------------------------------------------------------------------

open import Algebra.Core using (Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module Data.Real.Abstract.Lattice.Properties
  {a ℓ ℓ₂} {A : Set a} {_≈_ : Rel A ℓ} {_<_ : Rel A ℓ₂} {_⊔_ _⊓_ : Op₂ A}
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⇔_; mk⇔)
open import Algebra.Lattice.Structures using (IsLattice; IsDistributiveLattice)
open import Algebra.Definitions _≈_

open IsPseudoOrderedLattice L

⊔-lub : ∀ {x y z} → x ≤ z → y ≤ z → (x ⊔ y) ≤ z
⊔-lub {x} {y} {z} x≤z y≤z z<x⊔y with ⊔-<-split z<x⊔y
... | inj₁ z<x = x≤z z<x
... | inj₂ z<y = y≤z z<y

⊔-≤⇔ : ∀ {x y z} → (x ⊔ y) ≤ z ⇔ (x ≤ z × y ≤ z)
⊔-≤⇔ {x} {y} {z} = mk⇔
  (λ h → ≤-trans {x} {x ⊔ y} {z} (x≤x⊔y x y) h , ≤-trans {y} {x ⊔ y} {z} (y≤x⊔y x y) h)
  (λ { (p , q) → ⊔-lub p q })

⊓-glb : ∀ {x y z} → z ≤ x → z ≤ y → z ≤ (x ⊓ y)
⊓-glb {x} {y} {z} z≤x z≤y x⊓y<z with ⊓-<-split x⊓y<z
... | inj₁ x<z = z≤x x<z
... | inj₂ y<z = z≤y y<z

⊓-≤⇔ : ∀ {x y z} → z ≤ (x ⊓ y) ⇔ (z ≤ x × z ≤ y)
⊓-≤⇔ {x} {y} {z} = mk⇔
  (λ h → ≤-trans {z} {x ⊓ y} {x} h (x⊓y≤x x y) , ≤-trans {z} {x ⊓ y} {y} h (x⊓y≤y x y))
  (λ { (p , q) → ⊓-glb p q })

<-⊔ : ∀ {x y z} → z < (x ⊔ y) ⇔ (z < x ⊎ z < y)
<-⊔ {x} {y} {z} = mk⇔ ⊔-<-split
  [ (λ z<x → <-≤-trans {z} {x} {x ⊔ y} z<x (x≤x⊔y x y))
  , (λ z<y → <-≤-trans {z} {y} {x ⊔ y} z<y (y≤x⊔y x y)) ]′

⊓-< : ∀ {x y z} → (x ⊓ y) < z ⇔ (x < z ⊎ y < z)
⊓-< {x} {y} {z} = mk⇔ ⊓-<-split
  [ (λ x<z → ≤-<-trans {x ⊓ y} {x} {z} (x⊓y≤x x y) x<z)
  , (λ y<z → ≤-<-trans {x ⊓ y} {y} {z} (x⊓y≤y x y) y<z) ]′

⊓-glb-< : ∀ {x y z} → z < x → z < y → z < (x ⊓ y)
⊓-glb-< {x} {y} {z} z<x z<y with cotrans z<x (x ⊓ y) | cotrans z<y (x ⊓ y)
... | inj₁ z<m | _ = z<m
... | inj₂ m<x | inj₁ z<m = z<m
... | inj₂ m<x | inj₂ m<y = ⊥-elim (asym (⊓<⇒< m<y) (⊓<⇒<′ m<x))
  where
  ⊓<⇒< : (x ⊓ y) < y → x < y
  ⊓<⇒< h = [ (λ x<y → x<y) , (λ y<y → ⊥-elim (irrefl Eq.refl y<y)) ]′ (⊓-<-split h)
  ⊓<⇒<′ : (x ⊓ y) < x → y < x
  ⊓<⇒<′ h = [ (λ x<x → ⊥-elim (irrefl Eq.refl x<x)) , (λ y<x → y<x) ]′ (⊓-<-split h)

⊔-lub-< : ∀ {x y z} → x < z → y < z → (x ⊔ y) < z
⊔-lub-< {x} {y} {z} x<z y<z with cotrans x<z (x ⊔ y) | cotrans y<z (x ⊔ y)
... | inj₂ m<z | _ = m<z
... | inj₁ x<m | inj₂ m<z = m<z
... | inj₁ x<m | inj₁ y<m = ⊥-elim (asym (<⊔⇒< x<m) (<⊔⇒<′ y<m))
  where
  <⊔⇒< : x < (x ⊔ y) → x < y
  <⊔⇒< h = [ (λ x<x → ⊥-elim (irrefl Eq.refl x<x)) , (λ x<y → x<y) ]′ (⊔-<-split h)
  <⊔⇒<′ : y < (x ⊔ y) → y < x
  <⊔⇒<′ h = [ (λ y<x → y<x) , (λ y<y → ⊥-elim (irrefl Eq.refl y<y)) ]′ (⊔-<-split h)

⊔-comm : Commutative _⊔_
⊔-comm x y = ≤-antisym′ {x ⊔ y} {y ⊔ x}
  (⊔-lub {x} {y} {y ⊔ x} (y≤x⊔y y x) (x≤x⊔y y x))
  (⊔-lub {y} {x} {x ⊔ y} (y≤x⊔y x y) (x≤x⊔y x y))

⊔-assoc : Associative _⊔_
⊔-assoc x y z = ≤-antisym′ {(x ⊔ y) ⊔ z} {x ⊔ (y ⊔ z)} fwd bwd
  where
  fwd : ((x ⊔ y) ⊔ z) ≤ (x ⊔ (y ⊔ z))
  fwd = ⊔-lub {x ⊔ y} {z} {x ⊔ (y ⊔ z)}
    (⊔-lub {x} {y} {x ⊔ (y ⊔ z)} (x≤x⊔y x (y ⊔ z))
      (≤-trans {y} {y ⊔ z} {x ⊔ (y ⊔ z)} (x≤x⊔y y z) (y≤x⊔y x (y ⊔ z))))
    (≤-trans {z} {y ⊔ z} {x ⊔ (y ⊔ z)} (y≤x⊔y y z) (y≤x⊔y x (y ⊔ z)))
  bwd : (x ⊔ (y ⊔ z)) ≤ ((x ⊔ y) ⊔ z)
  bwd = ⊔-lub {x} {y ⊔ z} {(x ⊔ y) ⊔ z}
    (≤-trans {x} {x ⊔ y} {(x ⊔ y) ⊔ z} (x≤x⊔y x y) (x≤x⊔y (x ⊔ y) z))
    (⊔-lub {y} {z} {(x ⊔ y) ⊔ z}
      (≤-trans {y} {x ⊔ y} {(x ⊔ y) ⊔ z} (y≤x⊔y x y) (x≤x⊔y (x ⊔ y) z))
      (y≤x⊔y (x ⊔ y) z))

⊔-idem : Idempotent _⊔_
⊔-idem x = ≤-antisym′ {x ⊔ x} {x}
  (⊔-lub {x} {x} {x} ≤-refl ≤-refl) (x≤x⊔y x x)

⊓-comm : Commutative _⊓_
⊓-comm x y = ≤-antisym′ {x ⊓ y} {y ⊓ x}
  (⊓-glb {y} {x} {x ⊓ y} (x⊓y≤y x y) (x⊓y≤x x y))
  (⊓-glb {x} {y} {y ⊓ x} (x⊓y≤y y x) (x⊓y≤x y x))

⊓-assoc : Associative _⊓_
⊓-assoc x y z = ≤-antisym′ {(x ⊓ y) ⊓ z} {x ⊓ (y ⊓ z)} fwd bwd
  where
  fwd : ((x ⊓ y) ⊓ z) ≤ (x ⊓ (y ⊓ z))
  fwd = ⊓-glb {x} {y ⊓ z} {(x ⊓ y) ⊓ z}
    (≤-trans {(x ⊓ y) ⊓ z} {x ⊓ y} {x} (x⊓y≤x (x ⊓ y) z) (x⊓y≤x x y))
    (⊓-glb {y} {z} {(x ⊓ y) ⊓ z}
      (≤-trans {(x ⊓ y) ⊓ z} {x ⊓ y} {y} (x⊓y≤x (x ⊓ y) z) (x⊓y≤y x y))
      (x⊓y≤y (x ⊓ y) z))
  bwd : (x ⊓ (y ⊓ z)) ≤ ((x ⊓ y) ⊓ z)
  bwd = ⊓-glb {x ⊓ y} {z} {x ⊓ (y ⊓ z)}
    (⊓-glb {x} {y} {x ⊓ (y ⊓ z)} (x⊓y≤x x (y ⊓ z))
      (≤-trans {x ⊓ (y ⊓ z)} {y ⊓ z} {y} (x⊓y≤y x (y ⊓ z)) (x⊓y≤x y z)))
    (≤-trans {x ⊓ (y ⊓ z)} {y ⊓ z} {z} (x⊓y≤y x (y ⊓ z)) (x⊓y≤y y z))

⊓-idem : Idempotent _⊓_
⊓-idem x = ≤-antisym′ {x ⊓ x} {x}
  (x⊓y≤x x x) (⊓-glb {x} {x} {x} ≤-refl ≤-refl)

⊔-absorbs-⊓ : _⊔_ Absorbs _⊓_
⊔-absorbs-⊓ x y = ≤-antisym′ {x ⊔ (x ⊓ y)} {x}
  (⊔-lub {x} {x ⊓ y} {x} ≤-refl (x⊓y≤x x y)) (x≤x⊔y x (x ⊓ y))

⊓-absorbs-⊔ : _⊓_ Absorbs _⊔_
⊓-absorbs-⊔ x y = ≤-antisym′ {x ⊓ (x ⊔ y)} {x}
  (x⊓y≤x x (x ⊔ y)) (⊓-glb {x} {x ⊔ y} {x} ≤-refl (x≤x⊔y x y))

⊓-distribˡ-⊔ : _⊓_ DistributesOverˡ _⊔_
⊓-distribˡ-⊔ x y z = ≤-antisym′ {x ⊓ (y ⊔ z)} {(x ⊓ y) ⊔ (x ⊓ z)} t≤w w≤t
  where
  t≤w : (x ⊓ (y ⊔ z)) ≤ ((x ⊓ y) ⊔ (x ⊓ z))
  t≤w w<t with ⊔-<-split (<-≤-trans w<t (x⊓y≤y x (y ⊔ z)))
  ... | inj₁ w<y = x≤x⊔y (x ⊓ y) (x ⊓ z) (⊓-glb-< (<-≤-trans w<t (x⊓y≤x x (y ⊔ z))) w<y)
  ... | inj₂ w<z = y≤x⊔y (x ⊓ y) (x ⊓ z) (⊓-glb-< (<-≤-trans w<t (x⊓y≤x x (y ⊔ z))) w<z)
  w≤t : ((x ⊓ y) ⊔ (x ⊓ z)) ≤ (x ⊓ (y ⊔ z))
  w≤t = ⊔-lub {x ⊓ y} {x ⊓ z} {x ⊓ (y ⊔ z)}
    (⊓-glb {x} {y ⊔ z} {x ⊓ y} (x⊓y≤x x y)
      (≤-trans {x ⊓ y} {y} {y ⊔ z} (x⊓y≤y x y) (x≤x⊔y y z)))
    (⊓-glb {x} {y ⊔ z} {x ⊓ z} (x⊓y≤x x z)
      (≤-trans {x ⊓ z} {z} {y ⊔ z} (x⊓y≤y x z) (y≤x⊔y y z)))

⊔-distribˡ-⊓ : _⊔_ DistributesOverˡ _⊓_
⊔-distribˡ-⊓ x y z = ≤-antisym′ {x ⊔ (y ⊓ z)} {(x ⊔ y) ⊓ (x ⊔ z)} s≤m m≤s
  where
  s≤m : (x ⊔ (y ⊓ z)) ≤ ((x ⊔ y) ⊓ (x ⊔ z))
  s≤m = ⊓-glb {x ⊔ y} {x ⊔ z} {x ⊔ (y ⊓ z)}
    (⊔-lub {x} {y ⊓ z} {x ⊔ y} (x≤x⊔y x y)
      (≤-trans {y ⊓ z} {y} {x ⊔ y} (x⊓y≤x y z) (y≤x⊔y x y)))
    (⊔-lub {x} {y ⊓ z} {x ⊔ z} (x≤x⊔y x z)
      (≤-trans {y ⊓ z} {z} {x ⊔ z} (x⊓y≤y y z) (y≤x⊔y x z)))
  m≤s : ((x ⊔ y) ⊓ (x ⊔ z)) ≤ (x ⊔ (y ⊓ z))
  m≤s s<m with ⊔-<-split (<-≤-trans s<m (x⊓y≤x (x ⊔ y) (x ⊔ z)))
             | ⊔-<-split (<-≤-trans s<m (x⊓y≤y (x ⊔ y) (x ⊔ z)))
  ... | inj₁ s<x | _ = x≤x⊔y x (y ⊓ z) s<x
  ... | inj₂ s<y | inj₁ s<x = x≤x⊔y x (y ⊓ z) s<x
  ... | inj₂ s<y | inj₂ s<z = y≤x⊔y x (y ⊓ z) (⊓-glb-< s<y s<z)

⊓-distribʳ-⊔ : _⊓_ DistributesOverʳ _⊔_
⊓-distribʳ-⊔ x y z = Eq.trans (⊓-comm (y ⊔ z) x)
  (Eq.trans (⊓-distribˡ-⊔ x y z) (⊔-cong (⊓-comm x y) (⊓-comm x z)))

⊔-distribʳ-⊓ : _⊔_ DistributesOverʳ _⊓_
⊔-distribʳ-⊓ x y z = Eq.trans (⊔-comm (y ⊓ z) x)
  (Eq.trans (⊔-distribˡ-⊓ x y z) (⊓-cong (⊔-comm x y) (⊔-comm x z)))

isLattice : IsLattice _≈_ _⊔_ _⊓_
isLattice = record
  { isEquivalence = isEquivalence
  ; ∨-comm        = ⊔-comm
  ; ∨-assoc       = ⊔-assoc
  ; ∨-cong        = ⊔-cong
  ; ∧-comm        = ⊓-comm
  ; ∧-assoc       = ⊓-assoc
  ; ∧-cong        = ⊓-cong
  ; absorptive    = ⊔-absorbs-⊓ , ⊓-absorbs-⊔
  }

isDistributiveLattice : IsDistributiveLattice _≈_ _⊔_ _⊓_
isDistributiveLattice = record
  { isLattice   = isLattice
  ; ∨-distrib-∧ = ⊔-distribˡ-⊓ , ⊔-distribʳ-⊓
  ; ∧-distrib-∨ = ⊓-distribˡ-⊔ , ⊓-distribʳ-⊔
  }

------------------------------------------------------------------------
-- Comparable elements, monotonicity and uniqueness

x≤y⇒x⊔y≈y : ∀ {x y} → x ≤ y → (x ⊔ y) ≈ y
x≤y⇒x⊔y≈y {x} {y} x≤y = ≤-antisym′ (⊔-lub x≤y ≤-refl) (y≤x⊔y x y)

y≤x⇒x⊔y≈x : ∀ {x y} → y ≤ x → (x ⊔ y) ≈ x
y≤x⇒x⊔y≈x {x} {y} y≤x = ≤-antisym′ (⊔-lub ≤-refl y≤x) (x≤x⊔y x y)

x≤y⇒x⊓y≈x : ∀ {x y} → x ≤ y → (x ⊓ y) ≈ x
x≤y⇒x⊓y≈x {x} {y} x≤y = ≤-antisym′ (x⊓y≤x x y) (⊓-glb ≤-refl x≤y)

y≤x⇒x⊓y≈y : ∀ {x y} → y ≤ x → (x ⊓ y) ≈ y
y≤x⇒x⊓y≈y {x} {y} y≤x = ≤-antisym′ (x⊓y≤y x y) (⊓-glb y≤x ≤-refl)

⊔-unique : ∀ {x y m} → x ≤ m → y ≤ m → (∀ {z} → x < z → y < z → m < z) → m ≈ (x ⊔ y)
⊔-unique {x} {y} {m} x≤m y≤m least = ≤-antisym′
  (λ j<m → irrefl Eq.refl (least (≤-<-trans (x≤x⊔y x y) j<m) (≤-<-trans (y≤x⊔y x y) j<m)))
  (⊔-lub x≤m y≤m)

⊔-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → (x ⊔ u) ≤ (y ⊔ v)
⊔-mono-≤ {x} {y} {u} {v} x≤y u≤v = ⊔-lub (≤-trans x≤y (x≤x⊔y y v)) (≤-trans u≤v (y≤x⊔y y v))

⊓-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → (x ⊓ u) ≤ (y ⊓ v)
⊓-mono-≤ {x} {y} {u} {v} x≤y u≤v = ⊓-glb (≤-trans (x⊓y≤x x u) x≤y) (≤-trans (x⊓y≤y x u) u≤v)
