{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Proofs as do-blocks with named binders: variables are bound by Agda
-- lambdas and hypotheses are Agda values.
--
--   twice : Lemma
--   twice = fact (∙ ▹ X) (λ x → x ∈ⱽ A ⟹ x ∈ⱽ B) refl
--     λ x p → …                       -- at elements
--
--   chain : Theorem (∙ ▹ X) (λ x → x ∈ⱽ A ⟹ ∃[ y ∶ X ] (y ∈ⱽ C ∧ⱽ y ≐ⱽ x))
--   chain = suppose λ x h → do
--     b       ← get twice x h         -- terms, then the premise
--     (y , c) ← find (get other x b)  -- it concludes ∃[ y ∶ X ] …
--     done (give y (c ,, …))
--
--   chainˡ : Lemma                    -- for later proofs, and for
--   chainˡ = theorem chain refl refl refl      -- at-elements chainˡ x
--
-- get adds no name of its own: the line binds the lemma's conclusion.
-- find also opens an ∃ at its head, eq gives an equation fact as
-- evidence, and restate (core L) takes in a lemma of Proof.Rules.
-- A theorem is translated to a Proof.Syntax derivation; theorem's three
-- refls check that the statement and every variable have the types they
-- claim, and that the evidence used proves the formulas needed.
--
-- Open this module or Categories.Internal.Proof.Rules or
-- Categories.Internal.Do.*, not two of them: they share names (get,
-- find, done, inl, inr, _>>=_, …). Import with using where names such
-- as at or read are already taken.
--
-- The implementation is in Named.Core. Hidden here: hyp (a hypothesis
-- by number), level (a variable by number), and use and obtain (the
-- forms under get and find). The modules of ⊢ⱽ_ and Pf are hidden too,
-- or ⊢ⱽ_.hyp would still reach them.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Named
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Categories.Internal.Proof.Named.Core regular extensive public
  hiding (hyp; level; use; obtain; module ⊢ⱽ_; module Pf)
