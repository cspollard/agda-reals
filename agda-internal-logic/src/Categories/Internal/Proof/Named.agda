{-# OPTIONS --without-K --safe #-}

------------------------------------------------------------------------
-- Proofs as do-blocks with named binders: variables are bound by Agda
-- lambdas, hypotheses are Agda values, lemma terms are found by
-- unification, and each theorem is one definition.
--
--   twice : Lemma
--   twice = fact (∙ ▹ X) (λ x → x ∈ⱽ A ⟹ x ∈ⱽ B) refl
--     λ x p → …                       -- at elements
--
--   chain : Lemma
--   chain = prove (∙ ▹ X) (λ x → x ∈ⱽ A ⟹ ∃[ y ∶ X ] (y ∈ⱽ C ∧ⱽ y ≐ⱽ x))
--     (λ { x x∈A → do
--       b              ← get twice x∈A   -- the premise; terms are found
--       (y , y∈C , y≐) ← find (get other b)
--       done (give y (y∈C ,, …)) })
--     qed
--
-- A later proof gets chain, and at-elements chain x reads it at an
-- element.
--
-- Keep the braces: λ { x h → … }, not λ x h → …. An extended lambda is a
-- definition of its own, so the types of the checks in qed mention it
-- by name. With a plain lambda the whole proof is substituted into
-- them, and a proof of this library's size runs out of 2 GB.
--
-- While a proof has holes, or a term that nothing determines, qed waits:
-- it is reported as an unsolved constraint next to the goals (Pf and
-- the formula to prove) or the get whose term is missing.
--
-- get adds no name of its own: the line binds the lemma's conclusion.
-- A term the premise does not determine may be left to the conclusion's
-- uses, or given by position: get L {a} h.
--
-- Conjunctions are taken apart by pattern matching. The premise arrives
-- in parts (x∈A above is one piece of evidence, as this premise is not
-- a conjunction), and so does the property of the witness that find
-- gives. parts does the same for other evidence (from get, or in a
-- branch of cases): (a , b) ← parts d. _,,_ puts one together. The
-- patterns are stdlib pairs: import _,_ from Data.Product.Base.
--
-- eq gives an equation fact as evidence, and restate (core L) takes in
-- a lemma of Proof.Rules. Ring equations are stated and proved by
-- Categories.Object.OrderedField.Ring, outside this library.
--
-- A theorem is translated to a Proof.Syntax derivation; qed's three
-- refls check that the statement and every variable have the types they
-- claim, and that the evidence used proves the formulas needed. The
-- lemma holds by the soundness of that derivation.
--
-- Open this module or Categories.Internal.Proof.Rules or
-- Categories.Internal.Do.*, not two of them: they share names (get,
-- find, done, inl, inr, _>>=_, …). Import with using where names such
-- as at or read are already taken.
--
-- The implementation is in Named.Core. Hidden here: hyp (a hypothesis
-- by number), level (a variable by number), use and obtain (the forms
-- under get and find), and what prove is made of (Theorem, suppose,
-- theorem, compile, the two checks and the record Checks, and the types
-- of the proof's arguments). The modules of ⊢ⱽ_ and Pf are hidden too,
-- or ⊢ⱽ_.hyp would still reach them.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Named
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Categories.Internal.Proof.Named.Core regular extensive public
  hiding ( hyp; level; use; obtain; module ⊢ⱽ_; module Pf
         ; Theorem; suppose; module Theorem; sound-theorem; compile; WellTyped; WellUsed
         ; When; Unfinished; module Unfinished; Checked; checked; module Checked; isWhole
         ; Checks; checks; module Checks; ForTerms; Suppose )
