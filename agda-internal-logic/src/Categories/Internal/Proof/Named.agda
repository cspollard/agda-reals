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
--   chain = prove (∙ ▹ X)
--     (λ x → x ∈ⱽ A & x ∈ⱽ D ⟹ ∃[ y ∶ X ] (y ∈ⱽ C ∧ⱽ y ≐ⱽ x))
--     (λ { x x∈A x∈D → do
--       x∈B            ← get twice x∈A      -- terms are found
--       (y , y∈C , y≐) ← get other x∈B x∈D
--       done (y , y∈C , y≐) })
--     qed
--
-- A later proof gets chain, and at-elements chain x reads it at an
-- element.
--
-- A statement's premises are separated by _&_, which binds weaker than
-- ∧ⱽ, ∨ⱽ and ∃. get takes one argument for each, none for ⊤ⱽ, and a
-- theorem's lambda receives them the same way. _∧ⱽ_ is for what belongs
-- together and travels as one value (a box, the bounds on a point). To
-- the core language, and at elements, both are conjunction.
--
-- Evidence for φ has the type Ev φ: ∧ⱽ and & are pairs, ∃ a pair of a
-- witness and the evidence for its property, anything else ⊢ⱽ φ. So
-- conjunctions and witnesses are taken apart by pattern matching where
-- they are bound, whether they come from get, as hypotheses or into a
-- branch of cases, and they are put together with pairs: in done, inl,
-- inr and the arguments of get. The pairs are stdlib's: import _,_ from
-- Data.Product.Base.
--
-- Keep the braces: λ { x h → … }, not λ x h → …. An extended lambda is a
-- definition of its own, so the types of the checks in qed mention it
-- by name. With a plain lambda the whole proof is substituted into
-- them, and a proof of this library's size runs out of 2 GB.
--
-- While a proof has holes, or a term that nothing determines, qed waits:
-- it is reported as an unsolved constraint next to the goals (Pf or Ev
-- of the formula to prove) or the get whose term is missing.
--
-- get adds no name of its own: the line binds the lemma's conclusion.
-- A term the premises do not determine may be left to the conclusion's
-- uses, or given by position: get L {a} h.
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
-- done, inl, inr, _>>=_, …). Import with using where names such as at
-- or read are already taken.
--
-- The implementation is in Named.Core. Hidden here: hyp (a hypothesis
-- by number), level (a variable by number), use and obtain (the forms
-- under get and the taking apart of ∃), the constructors of ⊢ⱽ_ and Pf
-- that pairs, done, cases, inl and inr stand for, and what prove is
-- made of (Theorem, suppose, compile, the checks, and the types of the
-- proof's arguments). The modules
-- of ⊢ⱽ_ and Pf are hidden too, or ⊢ⱽ_.hyp would still reach them.
------------------------------------------------------------------------

open import Categories.Category.Core using (Category)
open import Categories.Category.Regular using (Regular)
open import Categories.Category.Extensive using (Extensive)

module Categories.Internal.Proof.Named
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞) where

open import Categories.Internal.Proof.Named.Core regular extensive public
  hiding ( hyp; level; use; obtain; module ⊢ⱽ_; module Pf
         ; triv; _,,_; fstᵖ; sndᵖ; both; both₁ᵖ; both₂ᵖ; left∨; right∨; give
         ; finish; split∨
         ; Theorem; suppose; module Theorem; sound-theorem; compile; WellTyped; WellUsed
         ; When; Unfinished; module Unfinished; Checked; checked; module Checked; isWhole
         ; Checks; checks; module Checks; ForTerms; Suppose )
