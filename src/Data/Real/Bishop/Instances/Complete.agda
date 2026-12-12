{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Bishop's reals are Archimedean, Cauchy complete and rationally
-- approximable: the instances of Data.Real.Abstract.Archimedean,
-- Data.Real.Abstract.Complete and Data.Real.Specification.  The proofs
-- are the existing ones (Properties.Rational, Completeness), transported
-- along three comparisons between the abstract notions and Bishop's:
--
--   fromℕ n (n-fold sum of 1ℝ)   ≃  fromℚ (ℕ→ℚ n)
--   1/[1+ n ] (inverse in ℝ)     ≃  fromℚ 1/[1+ n ]
--   ⌜ q ⌝ (fromℤ ↥q * 1/[1+ d])  ≃  fromℚ q
--
-- and between  Within ε a b  and  ∣ a - b ∣ ≤ ε.
------------------------------------------------------------------------

module Data.Real.Bishop.Instances.Complete where

open import Level using (0ℓ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤ
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Nat.Coprimality using (Coprime)
open import Data.Rational.Base as ℚ using (ℚ; mkℚ)
open import Data.Rational.Unnormalised.Base as ℚᵘ using ()
import Data.Rational.Unnormalised.Properties as ℚᵘ
import Data.Rational.Properties as ℚ
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)

open import Function.Base using (_∘_)

open import Data.Real.Bishop.Base
open import Data.Real.Bishop.Properties.Equality
open import Data.Real.Bishop.Properties.Ring using (+-cong; *-cong; -‿cong)
open import Data.Real.Bishop.Properties.Order using (≤⇒≯; ≯⇒≤; <-resp-≃)
open import Data.Real.Bishop.Properties.Abs using (dist⇒within; within⇒dist)
open import Data.Real.Bishop.Properties.Rational
  using (fromℚ-+-homo; fromℚ--‿homo; fromℚ-*-homo; fromℚ-≡)
import Data.Real.Bishop.Properties.Rational as BR
open import Data.Real.Bishop.Properties.Distance using (dist-trans; dist-sym)
open import Data.Real.Bishop.Properties.Field using (inv-unique)
open import Data.Real.Bishop.Completeness as Completeness using (limit; limit-bound)
open import Data.Real.Bishop.Instances.Field using (isOrderedHeytingField)
import Data.Real.Rational as Q

import Data.Real.Abstract.Archimedean as Archimedean
import Data.Real.Abstract.Complete as Complete
open import Data.Real.Abstract.Field.Properties isOrderedHeytingField using (inverse-unique)
import Data.Real.Specification as Specification
open import Data.Real.Abstract.Complete.Bundles using (CauchyCompleteArchimedeanField)
open import Data.Real.Specification.Bundles using (CauchyReals)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)
open import Data.Real.Bishop.Instances.Field using (orderedHeytingField)

private
  module A = Archimedean isOrderedHeytingField
  module C = Complete isOrderedHeytingField
  module S = Specification isOrderedHeytingField

-- Performance (Performance.md, M13d): comparing terms of type ℝ expands
-- them by eta, even identical ones, and that normalised the proofs inside
-- +-regular, neg-regular (Base) and inv (Instances.Field.inv′), taking
-- minutes. Those three are opaque, all ℝ implicits below are written out,
-- and congruence lemmas are proved for variables (sum-cong, prod-cong).

------------------------------------------------------------------------
-- fromℕ

-- Termwise (Performance.md): the sequence of the n-fold sum is constant.
seq-fromℕ : ∀ n k → A.fromℕ n [ k ] ≡ Q.ℕ→ℚ n
seq-fromℕ zero    k = sym Q.ℕ→ℚ-zero
seq-fromℕ (suc n) k = trans (cong (ℚ.1ℚ ℚ.+_) (seq-fromℕ n (1 ·⁺ k))) (sym (Q.ℕ→ℚ-suc n))

fromℕ≃ : ∀ n → A.fromℕ n ≃ BR.fromℕ n
fromℕ≃ n = pointwise-≃ {A.fromℕ n} {BR.fromℕ n} (seq-fromℕ n)

isArchimedean : A.IsArchimedean
isArchimedean = record
  { archimedean = λ x →
      proj₁ (BR.archimedean x) ,
      proj₁ <-resp-≃ {x} {BR.fromℕ (proj₁ (BR.archimedean x))} {A.fromℕ (proj₁ (BR.archimedean x))}
        (≃-sym {A.fromℕ (proj₁ (BR.archimedean x))} {BR.fromℕ (proj₁ (BR.archimedean x))}
               (fromℕ≃ (proj₁ (BR.archimedean x))))
        (proj₂ (BR.archimedean x))
  }

------------------------------------------------------------------------
-- 1/[1+ n ]

1/[1+]≃ : ∀ n → C.1/[1+ n ] ≃ fromℚ 1/[1+ n ]
1/[1+]≃ n = ≃-sym {fromℚ 1/[1+ n ]} {C.1/[1+ n ]}
  (inverse-unique {A.fromℕ (suc n)} {fromℚ 1/[1+ n ]} {C.1/[1+ n ]} h (C.1/[1+]-inverse n))
  where
  h : A.fromℕ (suc n) * fromℚ 1/[1+ n ] ≃ 1ℝ
  h = ≃-trans {A.fromℕ (suc n) * fromℚ 1/[1+ n ]} {fromℚ (Q.ℕ→ℚ (suc n)) * fromℚ 1/[1+ n ]} {1ℝ}
        (*-cong {A.fromℕ (suc n)} {fromℚ (Q.ℕ→ℚ (suc n))} {fromℚ 1/[1+ n ]} {fromℚ 1/[1+ n ]}
           (fromℕ≃ (suc n)) (≃-refl {fromℚ 1/[1+ n ]}))
      (≃-trans {fromℚ (Q.ℕ→ℚ (suc n)) * fromℚ 1/[1+ n ]} {fromℚ (Q.ℕ→ℚ (suc n) ℚ.* 1/[1+ n ])} {1ℝ}
        (≃-sym {fromℚ (Q.ℕ→ℚ (suc n) ℚ.* 1/[1+ n ])} {fromℚ (Q.ℕ→ℚ (suc n)) * fromℚ 1/[1+ n ]}
           (fromℚ-*-homo (Q.ℕ→ℚ (suc n)) 1/[1+ n ]))
        (fromℚ-≡ (Q.ℕ→ℚ[1+m]*1/[1+m] n)))

------------------------------------------------------------------------
-- Within and distance

dist⇒Within : ∀ {a b ε} → ∣ a - b ∣ ≤ ε → C.Within ε a b
dist⇒Within {a} {b} {ε} d = record
  { upper = ≤⇒≯ {a - b} {ε} (proj₁ (dist⇒within {a} {b} {ε} d))
  ; lower = ≤⇒≯ {b - a} {ε} (proj₂ (dist⇒within {a} {b} {ε} d))
  }

Within⇒dist : ∀ {a b ε} → C.Within ε a b → ∣ a - b ∣ ≤ ε
Within⇒dist {a} {b} {ε} w = within⇒dist {a} {b} {ε}
  (≯⇒≤ {a - b} {ε} (C.Within.upper w)) (≯⇒≤ {b - a} {ε} (C.Within.lower w))

------------------------------------------------------------------------
-- Cauchy completeness

-- Proved for variables a b, then instantiated: comparing terms built from
-- C.1/[1+_] by eta for ℝ is slow.
sum-cong : ∀ {a b} p q → a ≃ fromℚ p → b ≃ fromℚ q → (a + b) ≃ fromℚ (p ℚ.+ q)
sum-cong {a} {b} p q a≃ b≃ =
  ≃-trans {a + b} {fromℚ p + fromℚ q} {fromℚ (p ℚ.+ q)}
    (+-cong {a} {fromℚ p} {b} {fromℚ q} a≃ b≃)
    (≃-sym {fromℚ (p ℚ.+ q)} {fromℚ p + fromℚ q} (fromℚ-+-homo p q))

sum≃ : ∀ m n → (C.1/[1+ m ] + C.1/[1+ n ]) ≃ fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])
sum≃ m n = sum-cong 1/[1+ m ] 1/[1+ n ] (1/[1+]≃ m) (1/[1+]≃ n)

isCauchyComplete : C.IsCauchyComplete
isCauchyComplete = record { limit = λ xs reg → limit xs (regular⇒seq xs reg) , conv xs reg }
  where
  regular⇒seq : ∀ xs → C.IsRegular xs → Completeness.IsRegularSeq xs
  regular⇒seq xs reg m n =
    Within⇒dist {xs m} {xs n} {fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])}
      (C.Within-resp-≈ {C.1/[1+ m ] + C.1/[1+ n ]} {fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])}
         {xs m} {xs m} {xs n} {xs n}
         (sum≃ m n) (≃-refl {xs m}) (≃-refl {xs n}) (reg m n))

  conv : ∀ xs (reg : C.IsRegular xs) → C.IsLimit xs (limit xs (regular⇒seq xs reg))
  conv xs reg n =
    C.Within-resp-≈ {fromℚ 1/[1+ n ]} {C.1/[1+ n ]}
      {xs n} {xs n} {limit xs (regular⇒seq xs reg)} {limit xs (regular⇒seq xs reg)}
      (≃-sym {C.1/[1+ n ]} {fromℚ 1/[1+ n ]} (1/[1+]≃ n))
      (≃-refl {xs n}) (≃-refl {limit xs (regular⇒seq xs reg)})
      (dist⇒Within {xs n} {limit xs (regular⇒seq xs reg)} {fromℚ 1/[1+ n ]}
        (limit-bound xs (regular⇒seq xs reg) n))

------------------------------------------------------------------------
-- ⌜_⌝

-- The rational k / (d+1), as a product (transfer to ℚᵘ, as in Data.Real.Rational).
opaque
  unfolding Q.ℕ→ℚ Q.1/[1+_]
  pos-product : ∀ k d .(prf : Coprime k (suc d)) → Q.ℕ→ℚ k ℚ.* 1/[1+ d ] ≡ mkℚ (+ k) d prf
  pos-product k d prf = ℚ.toℚᵘ-injective (ℚᵘ.≃-trans (ℚ.toℚᵘ-homo-* (Q.ℕ→ℚ k) 1/[1+ d ])
    (ℚᵘ.≃-trans (ℚᵘ.*-cong (Q.toℚᵘ-/ (+ k) 0) (Q.toℚᵘ-/ (+ 1) d))
    (ℚᵘ.*≡* (trans (cong (ℤ._* + suc d) (ℤ.*-identityʳ (+ k)))
                    (cong (λ j → + k ℤ.* + suc j) (sym (ℕ.+-identityʳ d)))))))

-- As sum-cong: proved for variables.
prod-cong : ∀ {a b} p q → a ≃ fromℚ p → b ≃ fromℚ q → (a * b) ≃ fromℚ (p ℚ.* q)
prod-cong {a} {b} p q a≃ b≃ =
  ≃-trans {a * b} {fromℚ p * fromℚ q} {fromℚ (p ℚ.* q)}
    (*-cong {a} {fromℚ p} {b} {fromℚ q} a≃ b≃)
    (≃-sym {fromℚ (p ℚ.* q)} {fromℚ p * fromℚ q} (fromℚ-*-homo p q))

neg-cong : ∀ {a} p → a ≃ fromℚ p → (- a) ≃ fromℚ (ℚ.- p)
neg-cong {a} p a≃ =
  ≃-trans { - a} { - fromℚ p} {fromℚ (ℚ.- p)}
    (-‿cong {a} {fromℚ p} a≃)
    (≃-sym {fromℚ (ℚ.- p)} { - fromℚ p} (fromℚ--‿homo p))

⌜⌝≃fromℚ : ∀ q → S.⌜ q ⌝ ≃ fromℚ q
⌜⌝≃fromℚ (mkℚ (+ k) d prf) =
  ≃-trans {A.fromℕ k * C.1/[1+ d ]} {fromℚ (Q.ℕ→ℚ k ℚ.* 1/[1+ d ])} {fromℚ (mkℚ (+ k) d prf)}
    (prod-cong {A.fromℕ k} {C.1/[1+ d ]} (Q.ℕ→ℚ k) 1/[1+ d ] (fromℕ≃ k) (1/[1+]≃ d))
    (fromℚ-≡ (pos-product k d prf))
⌜⌝≃fromℚ (mkℚ -[1+ k ] d prf) =
  ≃-trans {(- A.fromℕ (suc k)) * C.1/[1+ d ]} {fromℚ ((ℚ.- Q.ℕ→ℚ (suc k)) ℚ.* 1/[1+ d ])}
    {fromℚ (mkℚ -[1+ k ] d prf)}
    (prod-cong { - A.fromℕ (suc k)} {C.1/[1+ d ]} (ℚ.- Q.ℕ→ℚ (suc k)) 1/[1+ d ]
       (neg-cong {A.fromℕ (suc k)} (Q.ℕ→ℚ (suc k)) (fromℕ≃ (suc k))) (1/[1+]≃ d))
    (fromℚ-≡ (trans (sym (ℚ.neg-distribˡ-* (Q.ℕ→ℚ (suc k)) 1/[1+ d ]))
                    (cong ℚ.-_ (pos-product (suc k) d prf))))

isRationallyApproximable : S.IsRationallyApproximable
isRationallyApproximable = record
  { approximate = λ x → seq x , reg x , lim x }
  where
  reg : ∀ x → C.IsRegular (S.⌜_⌝ ∘ seq x)
  reg x m n =
    C.Within-resp-≈ {fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])} {C.1/[1+ m ] + C.1/[1+ n ]}
      {fromℚ (x [ m ])} {S.⌜ x [ m ] ⌝} {fromℚ (x [ n ])} {S.⌜ x [ n ] ⌝}
      (≃-sym {C.1/[1+ m ] + C.1/[1+ n ]} {fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])} (sum≃ m n))
      (≃-sym {S.⌜ x [ m ] ⌝} {fromℚ (x [ m ])} (⌜⌝≃fromℚ (x [ m ])))
      (≃-sym {S.⌜ x [ n ] ⌝} {fromℚ (x [ n ])} (⌜⌝≃fromℚ (x [ n ])))
      (dist⇒Within {fromℚ (x [ m ])} {fromℚ (x [ n ])} {fromℚ (1/[1+ m ] ℚ.+ 1/[1+ n ])}
        (dist-trans {fromℚ (x [ m ])} {x} {fromℚ (x [ n ])} {1/[1+ m ]} {1/[1+ n ]}
          (dist-sym {x} {fromℚ (x [ m ])} {1/[1+ m ]} (BR.approx x m))
          (BR.approx x n)))

  lim : ∀ x → C.IsLimit (S.⌜_⌝ ∘ seq x) x
  lim x n =
    C.Within-resp-≈ {fromℚ 1/[1+ n ]} {C.1/[1+ n ]}
      {fromℚ (x [ n ])} {S.⌜ x [ n ] ⌝} {x} {x}
      (≃-sym {C.1/[1+ n ]} {fromℚ 1/[1+ n ]} (1/[1+]≃ n))
      (≃-sym {S.⌜ x [ n ] ⌝} {fromℚ (x [ n ])} (⌜⌝≃fromℚ (x [ n ])))
      (≃-refl {x})
      (dist⇒Within {fromℚ (x [ n ])} {x} {fromℚ 1/[1+ n ]}
        (dist-sym {x} {fromℚ (x [ n ])} {1/[1+ n ]} (BR.approx x n)))

------------------------------------------------------------------------
-- Bundles

cauchyCompleteArchimedeanField : CauchyCompleteArchimedeanField 0ℓ 0ℓ 0ℓ 0ℓ
cauchyCompleteArchimedeanField = record
  { orderedHeytingField = orderedHeytingField
  ; isArchimedean       = isArchimedean
  ; isCauchyComplete    = isCauchyComplete
  }

cauchyReals : CauchyReals 0ℓ 0ℓ 0ℓ 0ℓ
cauchyReals = record
  { orderedHeytingField      = orderedHeytingField
  ; isArchimedean            = isArchimedean
  ; isCauchyComplete         = isCauchyComplete
  ; isRationallyApproximable = isRationallyApproximable
  }
