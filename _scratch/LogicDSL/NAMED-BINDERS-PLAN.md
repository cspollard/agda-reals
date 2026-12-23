# Named variables in the proof language: literature and plan

Status, 2026-12-23: steps 1–5 are done; the front end is in the library (`1fa8610`). What follows it
is in `LogicDSL.md` §15 and `PLAN.md` (M23). The rest of this file is as written on 2026-12-22, when
everything was still in `_scratch/LogicDSL/`.

## Goal

Write

    (a , l , u) ← find (get C₁.gap p ε 0<ε)

with `a` an ordinary Agda variable and `l : ⊢ L [ p , a ]`, and still get a
theorem of the category, under `--safe`, with no axioms and no instance arguments.

**The difficulty.** Hypotheses mention variables. The present language stores them as
de Bruijn formulas, so an opaque `a` does not match them. (Tested: a λ-bound `Var n`
fails; `let (p , q , a) = vars 3` works, because it computes.)

## What the literature gives us

| Source | What it establishes | Use here |
|---|---|---|
| Atkey, Lindley, Yallop, *Unembedding DSLs* (2009) [1] | Terms written with host-language λ can be converted to de Bruijn. The proof that this never fails needs parametricity (Kripke relations over growing contexts). They say plainly that moving to Agda or Coq does not remove the need. | A conversion valid for *all* HOAS terms is not available to us. |
| Chlipala, *CPDT*, "Intensional Transformations" [2] | The way round, without axioms: make variables de Bruijn *levels*, define by recursion a predicate `wf` saying each level has the right type, and have the conversion take a proof of `wf`. | **The core of the plan.** `wf` is checked per theorem. |
| Prinz, Kavvos, Lampropoulos, *Deeper Shallow Embeddings* (ITP 2022) [3] | In Agda, with dependent types: name variables by strings and compute the lookup in the type checker. A misspelt name is a type error. | **The fallback.** It works because it computes, as `vars` does. |
| Hostert, Koch, Kirst, *A Toolbox for Mechanised First-Order Logic* (2021) [4, 5] | First-order logic in Coq: a HOAS input language for *formulas*, converted to de Bruijn by tracking depth; *proofs* use tactics and a display layer over de Bruijn. | Same formula conversion. The proof half relies on tactics, which Agda lacks. |
| Iris proof mode [6] | `iDestruct … as (x) "H"` names a witness with an ordinary introduction pattern. | The notation to aim for, but again tactics. |
| UniMath hyperdoctrines [7] | The nearest relative: internal logic of a hyperdoctrine, shallow, variables as projections, with a simplification tactic for substitutions. | Same clutter as our older `Do` modules; no named binding in the part read. |
| Swierstra & Baanen (2019) [8]; *Dijkstra Monads for All* (2019) [9] | Do-blocks read as predicate transformers. | Already our `Action`: proofs of the later goal to proofs of the earlier one. |

### Established, and not

- **Established:** HOAS input for terms and formulas; converting via levels plus a
  well-formedness proof, axiom-free; do-blocks as predicate transformers.
- **Not found:** the same for *proofs* whose hypotheses mention the bound variables,
  or any such notation for the internal logic of a category. This is our own step. It is
  narrower than HOAS for full dependent types: there are only three layers (terms,
  formulas, proofs), and no layer computes with a later one.
- An alternative is a type theory with internal parametricity (Agda `--bridges` [10]).
  It extends Cubical Agda, so it does not fit this library.

## Design

Front end only. It translates into the present `Proof.Syntax.Proof`, so soundness, facts
and all existing proofs are reused unchanged.

1. **Variables** `V X`: a level with its claimed type. No context in any type the user sees.
2. **Terms and formulas** `Tmⱽ X`, `Fmⱽ` over `V`; binders are Agda functions.
   `read φ Γ : Typed φ Γ → Fm Γ` reads levels in a context. Weakening disappears: the same
   `φ` is read in the larger context.
3. **Proofs.** `⊢ⱽ φ` is evidence and `Pf G` a proof of the goal:

       obtain : ⊢ⱽ ∃ⱽ X φ → ((x : Tmⱽ X) → ⊢ⱽ φ x → Pf G) → Pf G
       cases  : ⊢ⱽ φ ∨ⱽ ψ → (⊢ⱽ φ → Pf G) → (⊢ⱽ ψ → Pf G) → Pf G

4. **Checking**, by three `refl`s in `theorem t refl refl refl`:
   - `TypedS`: the statement's variables have the types they claim;
   - `WellTyped`: so do the variables in the proof;
   - `WellUsed`: wherever a rule needs a given formula (the goal, a premise, a witness, what
     is opened or split), the evidence proves it.

   `compile` then gives a `Proof` of the present language.
5. **Existing facts** come in by `restate`, with two `refl`s: the statement is well typed,
   and it equals the old one.
6. **Equations** are named facts `⊤ⱽ ⟹ s ≐ⱽ t`, proved at elements and used as `eq diff a q`.

Differences from CPDT: `V` is fixed to levels rather than quantified over, since only that
instance is needed; and well-formedness is stated as equations, so that `refl` proves it.
(Types here are objects of 𝒞, with no decidable equality, so it cannot be a boolean test.)

**What is trusted.** Nothing new. The formula a hypothesis claims is not compared directly;
its formula is taken from the context and compared where it is used. A wrong claim can
therefore pass if the hypothesis proves what is needed anyway, but the result is still a
fully typed core `Proof`, so no false theorem can get through.

## Steps, each with a stop condition

| Step | Work | Stop if | Result |
|---|---|---|---|
| 1. Formulas | `V`, `Tmⱽ`, `Fmⱽ`, `⌈_⌉`. Restate the facts in `CutRules`. | Any does not equal its present statement by `refl`. | **Done.** 14 facts restated, all by `refl`. |
| 2. Proofs | `⊢`, `Pf`, `wf`, `compile` for ∃ ∧ ∨ ⊥ ≐ and lemmas. Port `disjoint₊`. | `refl` does not suffice, or `compile` needs an axiom. | **Done.** Three `refl`s, no axiom. |
| 3. Real test | Port `located₊`, then `Sum-assoc` and `Sum-between`. | Over 60 s or 2 GB. (Present style: 11 s, 1.5 GB for all four.) | **Done.** Each file at most 7.4 s and 1.21 GB. |
| 4. Judgement | Compare the present style, `vars` and this side by side: proof text, hole display, messages for deliberate mistakes, check time. | It does not read clearly better. | Recommended: adopt. Awaiting the user. |
| 5. Library | Only with approval: promote, then migrate `Sum` and `SumLaws` where it reads better. | | Not started, not approved. |

Steps 1–4 stay in `_scratch/LogicDSL/`. If step 3 or 4 fails, fall back to `vars` (tested on
all the trial theorems), or to string names as in [3].

## Findings

**Memory was the main obstacle, and is solved for the proofs so far.** Each file alone,
time and peak memory (resident set):

| File | First version | Now |
|---|---|---|
| `NamedDisjoint` | 26.8 s, 2.30 GB | 6.4 s, 0.85 GB |
| `NamedLocated` | not written | 7.4 s, 1.21 GB |
| `NamedAssoc` | not written | 7.2 s, 1.01 GB |
| `NamedBetween` | not written | 6.7 s, 0.98 GB |
| synthetic, 4 `get`s | 11–12 s, 1.47 GB | 5.8 s, 0.74 GB |
| synthetic, 8 `get`s | out of memory at 2 GB | 6.3 s, 0.91 GB |

- *Cause.* The profile points to evaluation inside the `WellUsed` `refl`, not to unification:
  from 4 to 8 `get`s, metas and conversion steps grew modestly while that one declaration
  went from 1.9 s to 22 s. The compared values were nested record pairs whose types were
  recomputed by running the translation again. (The exact mechanism in Agda is inferred.)
- *What fixed it.* Comparing two trees indexed by the translated proof, so their types need
  no computing; pairs as `data` rather than records; projections that do not carry whole
  products in implicit arguments.
- *`opaque` does not help.* On the soundness proof or on `compile` it makes no measurable
  difference. On a basic relation (`<`), a lemma that unfolds it becomes opaque itself and
  `get` can no longer compute its argument types.

**Mistakes.**
- Swapped variables or the wrong hypothesis fail in ordinary type checking, at the line,
  with about 300 characters.
- Only forging a hypothesis with the internal constructor `hyp` gives an unreadable message
  (up to 99,000 characters). `Named` now hides it; the implementation is in `NamedCore`.

**Costs.** The front end is about 700 lines. Existing facts must be restated, and each theorem
ends in `refl refl refl`. Proof blocks are shorter (10 lines against 13–14 for `Sum-assoc`
and `Sum-between`), but whole files are longer: 59 lines against 52, and 33 against 27.

**Still clumsy.**
- An export needs a separate `theorem … refl refl refl` and a written-out environment
  `((tt , g) , s)`, where the present style has `at-elements`.
- `eq telescope r a s` needs the arguments in the right order; `law` inferred them.
- Facts restated from the old language state their formula twice; the new `fact` avoids this.

**Remaining risks**
- *Longer proofs.* Growth is mild up to 8 `get`s; nothing longer has been tried.
- *Holes.* They show the user's names, with some noise from qualified names.

## Sources

Read in the relevant parts: [1]–[6]. [7]: first half of the main file only. Search summaries
only: [8]–[10]. Not obtained: McBride's "Jigger" code (a related Agda trick for binding de
Bruijn variables with λ), whose list archive refused access.

1. https://www.cl.cam.ac.uk/~jdy22/papers/unembedding.pdf
2. http://adam.chlipala.net/cpdt/html/Intensional.html
3. https://par.nsf.gov/servlets/purl/10407306 (LIPIcs 237, 28:1–28:18)
4. https://www.ps.uni-saarland.de/~kirst/downloads/abstract_CoqWS_21.pdf
5. https://github.com/uds-psl/coq-library-fol/blob/rocq-9.0/theories/Proofmode/Hoas.v
6. https://gitlab.mpi-sws.org/iris/iris/-/raw/master/docs/proof_mode.md
7. https://github.com/UniMath/UniMath/blob/master/UniMath/CategoryTheory/Hyperdoctrines/FirstOrderHyperdoctrine.v
8. https://webspace.science.uu.nl/~swier004/publications/2019-icfp-anne.pdf
9. https://arxiv.org/pdf/1903.01237
10. https://popl24.sigplan.org/details/POPL-2024-popl-research-papers/10/Internal-and-Observational-Parametricity-for-Cubical-Agda
