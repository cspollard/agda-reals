{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Soundness: a proof holds at every stage.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Soundness
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Agda.Primitive using (Setω)
open import Level using (Level; _⊔_) renaming (zero to 0ℓ)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt) renaming (⊤ to 𝟙)
open import Function.Bundles using (module Equivalence)

open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.BinaryProducts 𝒞 using (module BinaryProducts)
open import Categories.Category.Complete.Finitely 𝒞 using (FinitelyComplete)
open import Categories.Internal.Logic regular extensive
  using (⊩-≤; ⊩-resp-≈; Cover; BinaryCover; _▸_)
open import Categories.Internal.Formula regular extensive
open import Categories.Internal.Proof.Syntax regular extensive

private
  cartesian : Cartesian
  cartesian = FinitelyComplete.cartesian (Regular.finitely-complete regular)

open Category 𝒞
open HomReasoning
open Equivalence using (to; from)
open BinaryProducts (Cartesian.products cartesian) using (⟨⟩-cong₂)
open Cover using (cover)
open BinaryCover using (e₁; e₂)

private
  variable
    Γ Θ : Ctx
    X Y : Obj
    Δ Δ′ : Obj

lvlʰ : Hyps Γ → Level
lvlʰ []      = 0ℓ
lvlʰ (φ ∷ H) = lvl φ ⊔ lvlʰ H

Holds : ∀ {Δ} → Env Δ Γ → (H : Hyps Γ) → Set (lvlʰ H)
Holds ρ []      = 𝟙
Holds ρ (φ ∷ H) = (ρ ⊨ φ) × Holds ρ H

-- In Setω because the level of ρ ⊨ G depends on G.
Soundness : Setω
Soundness = ∀ {Γ} {H : Hyps Γ} {G : Fm Γ} → Proof Γ H G →
            ∀ {Δ} (ρ : Env Δ Γ) → Holds ρ H → ρ ⊨ G

private
  holds-atʰ : (H : Hyps Γ) (ρ : Env Δ Γ) → Holds ρ H → (n : ℕ) → ρ ⊨ atʰ H n
  holds-atʰ []      ρ _        n = tt
  holds-atʰ (φ ∷ H) ρ (p , hs) n with length H ≡ᵇ n
  ... | true  = p
  ... | false = holds-atʰ H ρ hs n

  holds-stable : (H : Hyps Γ) {ρ : Env Δ Γ} (k : Δ′ ⇒ Δ) → Holds ρ H → Holds (ρ ∘ᵉ k) H
  holds-stable []      k _        = tt
  holds-stable (φ ∷ H) k (p , hs) = ⊨-stable φ k p , holds-stable H k hs

  holds-wk : (H : Hyps Γ) (ρ : Env Δ Γ) (b : Δ ⇒ X) → Holds ρ H → Holds (ρ , b) (wkʰ H)
  holds-wk []      ρ b _        = tt
  holds-wk (φ ∷ H) ρ b (p , hs) = wk→ φ ρ b p , holds-wk H ρ b hs

  apply : (L : Lemma) (σ : Tms Γ (Lemma.ctx L)) (ρ : Env Δ Γ) →
          ρ ⊨ subᶠ ⌊ σ ⌋ (Lemma.ant L) → ρ ⊨ subᶠ ⌊ σ ⌋ (Lemma.cons L)
  apply (lemma Θ a c v) σ ρ p =
    sub← ⌊ σ ⌋ c ρ (to (sound c ρ′) (⊩-≤ v (from (sound a ρ′) (sub→ ⌊ σ ⌋ a ρ p))))
    where ρ′ = envˢ ⌊ σ ⌋ ρ

  evidence : {H : Hyps Γ} {G : Fm Γ} → H ⊢ G → (ρ : Env Δ Γ) → Holds ρ H → ρ ⊨ G
  evidence {H = H} (hyp n) ρ hs = holds-atʰ H ρ hs n
  evidence triv          ρ hs = tt
  evidence (p ,, q)      ρ hs = evidence p ρ hs , evidence q ρ hs
  evidence (fstᵖ p)      ρ hs = proj₁ (evidence p ρ hs)
  evidence (sndᵖ p)      ρ hs = proj₂ (evidence p ρ hs)
  evidence (inl {φ} {ψ} p) ρ hs = ⊨-∨₁ φ ψ (evidence p ρ hs)
  evidence (inr {φ} {ψ} p) ρ hs = ⊨-∨₂ φ ψ (evidence p ρ hs)
  evidence (give {φ = φ} t p) ρ hs =
    ⊨-∃-intro φ (t ⟨ ρ ⟩ᵗ)
      (⊨-resp φ (envˢ-var ρ , Equiv.refl) (sub→ (one t) φ ρ (evidence p ρ hs)))
  evidence reflᵖ         ρ hs = Equiv.refl
  evidence (symᵖ p)      ρ hs = ⟺ (evidence p ρ hs)
  evidence (transᵖ p q)  ρ hs = evidence p ρ hs ○ evidence q ρ hs
  evidence (congᵖ f p)   ρ hs = refl⟩∘⟨ evidence p ρ hs
  evidence (pairᵖ p q)   ρ hs = ⟨⟩-cong₂ (evidence p ρ hs) (evidence q ρ hs)
  evidence (conv e p)    ρ hs = ⊩-resp-≈ (⟺ (evidence e ρ hs)) (evidence p ρ hs)
  evidence (law h)       ρ hs = h ρ
  evidence (by L σ p)    ρ hs = apply L σ ρ (evidence p ρ hs)

soundness : Soundness
soundness (done p)        ρ hs = evidence p ρ hs
soundness (have φ p q)    ρ hs = soundness q ρ (evidence p ρ hs , hs)
soundness (use L σ p q)   ρ hs = soundness q ρ (apply L σ ρ (evidence p ρ hs) , hs)
soundness {H = H} {G = G} (cases d l r) ρ hs =
  let c , a , b = evidence d ρ hs
  in ⊨-glue G c (soundness l (ρ ∘ᵉ e₁ c) (a , holds-stable H (e₁ c) hs))
                (soundness r (ρ ∘ᵉ e₂ c) (b , holds-stable H (e₂ c) hs))
soundness {H = H} {G = G} (obtain d q) ρ hs with evidence d ρ hs
... | c ▸ (b , p) = ⊨-local G c
  (wk← G (ρ ∘ᵉ cover c) b
    (soundness q (ρ ∘ᵉ cover c , b) (p , holds-wk H (ρ ∘ᵉ cover c) b (holds-stable H (cover c) hs))))
soundness {G = G} (absurd p) ρ hs = ⊨-initial G (evidence p ρ hs)
