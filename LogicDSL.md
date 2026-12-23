# Making the internal logic feel like Agda

Audit, 2026-12-21. Question: proofs in the internal logic are much heavier than ordinary Agda
proofs; can a DSL with `do`-notation fix that for users in an arbitrary regular extensive
category? **Largely yes for the logic, not by itself for the term equations.** A prototype
typechecks (`_scratch/LogicDSL/LogicDSL.agda`, `--safe`, under 4 s, no instance arguments).

The prototypes of §§1–14 are tracked in git under `_scratch/LogicDSL/`, outside both libraries, so
`make check` does not cover them. Later ones are not tracked unless a section says so. All of them typechecked on 2026-12-22, after the split into
`agda-internal-logic/`.

```bash
cd _scratch/LogicDSL && agda +RTS -M2G -RTS -i . -i ../../src LogicDSL.agda
```

**Where this stands (2026-12-23).** Both layers are in the library: the `do`-notation of §6
(`Categories.Internal.Do`) and the proof language of §§7–11 (`Categories.Internal.Proof`, §12).
For new proofs open `Proof.Named` (§16; background in §§14–15, a trial without numbers in §17), the most readable design so far: proofs read step by
step, with ordinary named variables. It is a front end to the proof language; `Proof.Rules`
(§§10–13) numbers its variables. Neither makes files shorter. Migrated so far: one proof to
`Proof.Rules` (§12), and to `Proof.Named` those of `Sum`, `SumLaws`, `ProductCut`, `ProductDistrib`
and `ProductLocated` that gained by it (§16). The literature behind named variables is in
`_scratch/LogicDSL/NAMED-BINDERS-PLAN.md`.

§§1–5 are the audit of 2026-12-21, before anything was built; §§6–11 are in the order the work
was done, so later sections revise earlier verdicts. The prototypes are checked with
`agda +RTS -M2G -RTS -i _scratch/LogicDSL <file>` from the repository root.

## 1. Where the weight comes from

Matching lines in `src/Categories/Object` (36,750 lines; a grep, so approximate):

| plumbing | lines |
|---|---|
| any of: category `assoc`, `⟨⟩∘`, `⟨⟩-cong₂`, `⊩-resp-≈`, `<-resp-≈`, `pull`, `identity`, `{φ = …}` | 3,551 (about 10%) |
| `Locally-do` (the existing `do`-notation) | 1 |

Four causes:

1. **`do` only covers ∃.** `Locally-do` works when the result is itself `Locally`. A cover from
   ∨ is a `BinaryCover`, closed by hand with `glue⟨⟩`, `initial-glue` or `⊩-local`, and the
   closing lemma depends on the shape of the goal.
2. **Goals do not say how they descend.** `x < y`, `x ≤ y`, falsity and `≈` each have their own
   "true locally, so true" lemma, which the user picks every time.
3. **Arguments are not inferred.** `x < y` unfolds to `⟨ x , y ⟩ ⊩ <ₛ`, and `⟨_,_⟩` is not
   injective, hence `{x = …}`, `{φ = …}` and typed `where` helpers.
4. **Restriction is composition.** Moving to a cover turns `x` into `x ∘ k`, and arithmetic on
   top needs equations: `(x + 1) ∘ k ≈ x ∘ k + 1`, `(x ∘ j) ∘ k ≈ x ∘ (j ∘ k)`.

## 2. The prototype: fixes causes 1–3

About 80 lines of library code for `<`, `≤` and falsity.

- **Goals are codes.** `data Goal Γ` has constructors `lt x y`, `le x y`, `false`; `⊢ g` is a
  record holding its meaning. Constructors are injective, so `x` and `y` are inferred, and
  restriction `g ↾ k` computes.
- **The library proves descent once** per constructor (`descend∃`, `descend∨`).
- **One `do` for ∃ and ∨.** `◇ P` is "P on one cover, or on the two pieces of a binary cover".
  Its bind hands the continuation the new stage `k` and the evidence; ∨ evidence is an ordinary
  `⊎`, so case analysis is Agda's `case`. The continuation runs once per branch and the library
  glues the results.
- **One restriction operator.** `p ↑ k` moves any hypothesis to stage `k`.

`≤-trans`, today:

```agda
≤-trans {x = x} {y} {z} (mk≤ f) (mk≤ h) = mk≤ λ g r →
  let (c , l , r′) = <-cotrans r (y ∘ g)
  in initial-glue c (h (g ∘ e₁ c) (<-resp-≈ assoc assoc l))
                    (f (g ∘ e₂ c) (<-resp-≈ assoc assoc r′))
```

and in the prototype:

```agda
≤-trans′ {y = y} p q = ≤-intro λ k z<x → do
  j , h ← cotrans z<x (y ∘ k)
  case h of λ where
    (inj₁ z<y) → contra-≤ (q ↑ k ↑ j) z<y
    (inj₂ y<x) → contra-≤ (p ↑ k ↑ j) y<x
```

For lemmas this small the line count does not fall. What goes is the choice of gluing lemma,
the re-association, and the implicit annotations. An ∃ is consumed the same way:

```agda
through z m = do
  k , x<z , z<y ← choose m      -- m : Locally …, as from archimedean or density
  <-trans′ x<z z<y
```

What remains unlike plain Agda: the `k` in each bind and the `↑ k` on each older hypothesis.
I see no way to drop these without instance arguments or a reflection macro, and have tried
neither.

## 3. What the prototype does not show

- **∃ and ∨ as goals.** Proving `∃ n. …` in a `do` block needs `Goal` constructors for ∃ and ∨,
  and restriction of an ∃ over a ∨-cover needs binary covers to pull back. Untested.
- **Equations as goals** (`f ≈ g`). Should work through `cover-epi`; untested.
- **A large proof.** All demonstrations are short order lemmas. The ones that hurt most
  (`Properties/Density.between-ℕ`, `Properties/Cauchy`) mix logic with arithmetic.
- **Cost at scale.** `Holds` computes through a `data` code. This is cheap here; unmeasured in
  a big module.
- **Generality.** `Goal` is tied to one ordered field. A library version should take codes from
  `Formula` (`(φ , ρ)` with `ρ ⊨ φ`), which already has generic `⊨-stable` and `⊨-local` and
  covers every relation. Whether inference stays as good is the main open risk.

## 4. Cause 4: term equations

The DSL does not touch this, and it is probably the larger share of the 3,551 lines. Options:

| option | effect | cost / risk |
|---|---|---|
| a. State hypotheses with `Term` syntax, restrict with `<-restrict` | already exists; removes `assoc`/`⟨⟩∘` | terms must be written out; earlier trial: call sites not shorter |
| b. A reflection tactic for naturality: `f ∘ k ≈ g` by normalising products and ring operations | would remove most of the equations | real work; macro speed against the 1 min budget unknown |
| c. Use element-style names for operations (`Kit`-like lemma bundles) | small, local gains | does not change the picture |

`agda-categories` 0.3.0 ships a solver for plain categories only (`Categories.Tactic.Category`),
so products and the ring operations would be new.

## 5. Recommended order

1. **Generic `⊢`/`do` layer over `Formula`** (`Categories.Internal.Do`), including ∃, ∨, `≈` and
   `⊥` goals. Types first. Decide from this whether inference survives.
2. **Port one hard module** (`Density`) and measure lines, check time and memory. Stop here if
   it is not clearly better.
3. **Spike the naturality tactic (b)** separately, on the restriction lemmas in `Density`.
4. Only then migrate further and rewrite `Tutorial.md` around the new style.

Cheap and worthwhile whatever happens: make `_<_` a record (as `_≤_` already is), so that `x`
and `y` are inferred everywhere. It touches every place that treats `x < y` as `⊩` directly.

## 6. What was built, and what the port showed

`Categories.Internal.Do`, one level per amount of structure, each building on `Do.Base` (goals
`ρ ⊪ φ`, `ρ ⊮ φ` and `⊢ false` over any `Formula`, restriction `↑`, ∧ and ∃):

| module | logic | adds |
|---|---|---|
| `Do.Regular` | ⊤ ∧ ∃ ≐ | `do` over `Locally` |
| `Do.Coherent` | + ∨ ⊥, refutation | `do` over `◇` (∃ and ∨), `split`, `inl`, `inr` |
| `Do.Heyting` | + ⇒ ∀ ¬ | `assume`, `·`, `generalize`, `at`, `negate` |
| `Do.Induction` | parametrised NNO | `induction`, formula inferred |

`Categories.Object.OrderedField.Do` gives `<ᵈ`, `≤ᵈ`, `cotrans` and the order lemmas.
`_scratch/LogicDSL/DoTest.agda` exercises ∨ and ∃ as goals, ⇒, ∀ and induction. No instance
arguments. The foundations still assume regular *and* extensive throughout, so `Do.Regular`
limits what a proof uses, not yet which categories it applies to.

**Port of `Properties/Density`** (`_scratch/LogicDSL/DensityDo.agda`; the arithmetic lemmas
`gap`, `step`, `divide` are copied unchanged):

| | original | do-notation |
|---|---|---|
| check, one module, dependencies built | 7.8 s, 0.90 GB | 7.4 s, 1.00 GB |
| lines of the ported definitions | 73 | 82 |

Line counts are by script and approximate.

- **Better:** `between-ℕ`, its two stages and `density⁺⁺` are shorter. The `reindex` and `shift`
  helpers disappear. A hypothesis stated as a formula with terms (`X + 1 + 1 < Y`) restricts
  along `↑ k` with no equations, which removes part of cause 4; the audit did not expect this.
- **Worse:** `scaled` more than doubles. It passes composite elements (`x · M`) to a lemma and
  then needs them pushed through two restrictions, with every intermediate type written out.
- **Trap:** an untyped bind source or `let` made Agda run past 10 minutes or exhaust 2 GB rather
  than report an error. A `with` clause did the same.

**Readability follow-up (same day).** The port's statements now use named binders
(`∃ᶠ[ n₁ ∶ N ]`) instead of de Bruijn variables, and each formula has a name at elements, so a
type reads `Shifted X a z → Room X Y → Pos z → Between X Y`. It typechecks with no change in
check time (about 7 s) and slightly less memory (0.91 GB against 1.13 GB). The names have to be
written once per statement (a formula, a name, and `𝑥 𝑦 … = var 0, var 1 …` for the context
variables, which `Λᶠ` cannot name except for the innermost). The proofs themselves are
unchanged, including `scaled`.

**Verdict:** by the rule in §5, this is not yet clearly better for arithmetic-heavy proofs, so
no further migration. It is better for proofs that are mostly logic. Next candidates: state
lemmas like `between-ℕ` over terms so that composites restrict themselves, or the naturality
tactic of §4 (b).

**Decision (2026-12-21):** no naturality tactic for now; it is kept as a possible improvement
(`PLAN.md`, after M22).


## 7. Literature (2026-12-21)

A targeted search, not a systematic review. *Read* means the relevant passages, not the whole
work.

**Answer.** Using the internal language is well established, and so is the structure behind our
`do`. The established way to *write* proofs differs from ours: the user argues in an ordinary
constructive language with no stages, and a soundness theorem does the translation once. I
found no library that offers `do`-notation or a proof mode for the internal logic of a category.

### The pedagogy

- **Blechschmidt**, [Using the internal language of toposes in algebraic
  geometry](https://arxiv.org/abs/2111.03685), §2 (read). Prove the statement as in ordinary
  mathematics, constructively: no excluded middle, no choice (unique choice is fine, §2.2).
  Locality (Prop. 2.4) and soundness (Prop. 2.5) then give the external statement. Forcing
  clauses are for translating statements, not for writing proofs.
- **Shulman**, [Stack semantics](https://arxiv.org/abs/1004.3802), Conventions 3.14 and §7
  (read in part). The same convention for any Heyting pretopos, with arrows written as terms
  `f(g(x))`. The introduction says the method is implicit in much of the literature but had not
  had a formal statement.

### The structure of `do`

- **Coherent proofs are trees.** [Bezem, Buchholtz and Coquand](https://arxiv.org/abs/1712.07743),
  Def. 3.6 (read in part), generate covers inductively: the identity, or one axiom instance
  followed by a cover of each disjunct.
- **A proof format with that shape.** [Stojanović, Narboux, Bezem and
  Janičić](https://arxiv.org/abs/1405.3391), §3 (read in part):
  `proof ::= mp* (cs(proof ≥2) | as | efq)`, proposed for readability and export to proof
  assistants. No step changes the goal.
- **It is a monad.** [Baillon, Mahboubi and Pédrot](https://www.xn--pdrot-bsa.fr/articles/esop2026.pdf),
  §2 (read in part): a Lawvere–Tierney topology is a monad on `Prop`, and sheafification is a
  "ask, then branch" monad given as a quotient inductive type. Our `Locally` and `◇` are
  fragments of this. They work in a type theory read inside presheaves, so restriction never
  appears; that setting is not available to us in plain Agda.
- **Same method in algebra** (search results only): dynamical proofs of Coste, Lombardi and
  Roy; [Bezem and Coquand, Automating coherent logic](https://link.springer.com/doi/10.1007/11591191_18).

### Stages and restriction

- **Mathlib's** [refinements](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Abelian/Refinements.html)
  (read) is `Locally` for abelian categories. The user supplies the epimorphism and the lift
  by hand, as we do.
- **Forcing translations** (Jaber, Tabareau, Sozeau; Pédrot; search results only) insert the
  restrictions automatically, as a translation of type theory implemented in a Coq plugin.
- **Internal language in Agda** (search results only): [Orton and
  Pitts](https://arxiv.org/abs/1712.04864) use Agda as the language of a topos by postulating
  axioms. That gives no statement about an arbitrary `𝒞` of agda-categories.
- **Iris Proof Mode** (search results only) is the best-known proof mode for an embedded logic.

### What this means for us

These are inferences from the sources, not results in them.

- §2 and §6 are on the right track for the logic: one bind over cover trees. `◇` covers only
  one split at a time, which is enough because bind nests.
- The remaining weight (`↑ k`, `X ∘ g`, equations in `scaled`) comes from writing proofs in
  the semantics. The literature's answer is a proof language plus soundness, so a better
  shallow layer is unlikely to remove it.
- The candidate to try is a proof-term datatype for coherent logic over the existing `Term`
  and formula syntax, with one soundness theorem. The open risks are naming variables without
  de Bruijn indices, doing the ring equations inside the object language, and check time.

**Prototype:** `_scratch/LogicDSL/ProofLang.agda` (`--safe`, a few seconds to check). Rules,
lemmas as entailments, `soundness` proved from the existing `Formula` lemmas (substitution is
evaluation of the environment), and two small examples, one read back into `𝒞`. Not covered:
`⇒`/`∀` goals, negative hypotheses, induction. 

**`scaled` in the language** (`_scratch/LogicDSL/ProofScaled.agda`). It typechecks, and
`scaled-sound` returns exactly `DensityDo`'s statement.

| | do-notation | proof language |
|---|---|---|
| `scaled` itself | 40 lines, with its `where` block | 16 lines with its statement; the proof is 11 |
| lemmas it needs | (inline) | 20 lines: `shrink`, `between`, `divide` |
| term abbreviations | | 17 lines |

Counts are non-blank, non-comment lines. The file checks in about 6 s with 0.74 GB,
dependencies built. All restriction equations (`M∘`, `assoc′`, `sub1-∘`) are gone, because each
lemma is proved once for any environment and substitution does the rest. The total is not
shorter; the gain is that no line is about stages. Costs: each lemma's hypotheses and
conclusion are written as formulas, and hypotheses are referred to by number. `gap` and `step`,
`divide`'s arithmetic, and the `between-ℕ` proof are reused, not rewritten. `law` is still
unused: the ring steps live inside the lemmas.

**All of `Properties/Density` in the language** (`_scratch/LogicDSL/ProofDensity.agda`,
`--safe`, 7.5 s and 0.86 GB with dependencies built). `between-ℕ`, `density⁺⁺`, `density⁺`,
`density`, `density⁻`, `approx⁻` and `approx⁺` are stated with the library's own types. `gap`,
`step`, `divide` and `up` are reused as lemmas.

| logical layer only, non-blank non-comment lines (by script, approximate) | |
|---|---|
| original module | about 100 |
| proof language: term abbreviations | 31 |
| proof language: lemmas (statement and wrapper) | 59 |
| proof language: proofs | 93 |
| proof language: adapters to the library's statements | 45 |
| proof language: total | 228 |

- **Better:** the proofs contain no stage, restriction or re-association; each reads as a list
  of steps. Proofs compose (`thm` turns one into a lemma), and `back` uses the `law` rule.
- **Worse:** more than twice the code. Every lemma needs its formulas written out, hypotheses
  are numbers, and stating results in the library's form needs an adapter, because a nested `∃`
  reads as two covers where the library uses one.
- **Traps:** a `with` on a `soundness` result exhausted 2 GB. Adapters written without stating
  the nested type took 5–7 s each; with the type stated the whole file went from 31 s to 7.5 s.
  A `let`-bound compound term does not stay usable at two different contexts.

**Verdict:** the language does what it was meant to do, and it is not yet worth migrating to.
What would change that: writing lemma statements from existing element-level lemmas
automatically, named hypotheses, and a `∃`-pair that reads as a single cover.

## 8. Three changes to the proof language, tried (2026-12-22)

Files: `_scratch/LogicDSL/ProofNamed.agda` (35 lines), `Generate.agda` (227),
`ProofDensity2.agda` (the Density port again).  Soundness is unchanged.

**Two witnesses on one cover: works.**  `∃₂-elim` / `sound∃₂` is one lemma
of a few lines and replaces all four adapters (`flat flat⁺ flat⁻ flatⁿ`,
their `Nested` types and the re-association helpers: 33 lines to 0).

**Named hypotheses: works, for hypotheses only.**  `useⁿ L σ p λ x<y → …`
and `obtainⁿ d λ dt → …` are derived forms; no index is counted by hand.
Variables cannot be bound the same way: the types in the proof compute on
the variable, and a lambda's argument is opaque.  They stay
`let t = var 2 in`, so their numbers are still counted.  A `let`-bound
*term* (`b = y ‵×suc m`) is also fixed to one context and must be written
again under new binders.

**Statements generated from element-level lemmas: works, with limits.**
`generate gen (D.gap F)` reads the lemma's type by reflection and gives the
`Lemma`, proved by the element lemma.  `step`, `divide` and `gap` are
generated.  Limits:

- operations are recognised by name, from a table that knows this module's
  names (`.F.`, `.Q.`, `invℚ`, `frac`);
- only `<`, `≈` and `×`: not conclusions with `∃` (`Locally`), so the
  lemmas from `archimedean`, `near-ℕ` and `inverse` are still written;
- each user module needs an interpretation of the generated syntax
  (54 lines here; it could be shared for one ordered field);
- the generated statement is the element lemma's, not the one the proof
  would choose: `divide` needed a new 6-line lemma (`raise`) to adjust a
  hypothesis that the hand-written statement had absorbed.

| lines (non-blank, non-comment) | `ProofDensity` | `ProofDensity2` |
|---|---|---|
| terms and formulas | 31 | 31 |
| lemma statements | 59 | 46 |
| proofs | 87 | 87 |
| adapters | 33 | 0 |
| library statements | 18 | 20 |
| **total** | **228** | **184** |
| reading of generated syntax | – | 54 |
| check time / peak memory | 7.8 s / 0.98 GB | 10.1 s / 1.15 GB |

(Counted by one script for both, so the figures differ slightly from the
earlier table.)

**Verdict.**  Keep the two-witness lemma and the named hypotheses: both are
small and remove real friction.  Generation is not worth it at this size:
it saves 13 lines of statements and costs 54 lines of interpretation plus a
227-line macro tied to names.  It would pay only for a module that reuses
many element-level lemmas over one fixed signature.  The proof language is
still longer than the original module's logic layer (about 100 lines).

## 9. Restriction bookkeeping, and removing it without a tactic (2026-12-22)

`DensityDo.agda` passes compound values (`x·(m+1)`, `t+t+t+t`) to
sub-lemmas as elements, so each new stage needs a proof that they commute
with restriction (`M∘`, `sub1-∘`, `tttt∘`, `assoc′`).  `DensityEnv.agda`
passes them as *terms over the current environment*, through a two-line
adapter `inst` (ProofLang's substitution lemmas).  Restricting an
environment restricts its terms definitionally, so there is nothing to
prove.  No reflection or tactic is involved.

| `between-ℕ`, `scaled`, `unit`, `density⁺⁺` with their local lemmas | `DensityDo` | `DensityEnv` |
|---|---|---|
| lines (non-blank, non-comment) | 84 | 57 |
| uses of naturality lemmas and helpers | 27 | 0 |
| `∘ stage` on elements | 53 | 2 |
| `↑` on hypotheses | 7 | 5 |
| module check time / peak memory | 7.1 s / 0.93 GB | 7.5 s / 1.19 GB |

What it costs:

- the current environment is named at each call (`{ρ = envOf p}`), and
  sometimes its context (`{Ξ = …}`);
- terms refer to variables by number again (`var 2`);
- a fact moved to another context is re-wrapped (`proved (proof p)`);
- errors, when a context is missing, are unsolved level constraints.

Only the part `DensityDo` covered was ported (not `density⁻` or `approx`).
The naturality tactic is not needed for this example.

For scale, the same part of the library's `Density.agda`, which uses
neither layer, is 70 lines with 31 naturality uses and 33 stage
compositions (counted the same way; its formula declarations are fewer,
so the line figures are only roughly comparable).

## 10. The developed design: `Rules.agda` (2026-12-22)

`Rules.agda` (107 lines over `ProofLang`) and `DensityRules.agda`, a port of
all of Density.  The environment-passing do-notation of §9 names each
environment; this removes that by going back to ProofLang, where the
environment is implicit, and putting do-notation and named statements on
top.

```agda
density⁺⁺ᵖ : Theorem (∙ ▹ C ▹ C) (λ x y → x <′ y ⟹ dense⁺⁺F x y)
density⁺⁺ᵖ = suppose λ x<y → do
  let x = var 0 ; y = var 1
  dt    ← find (get inverse x y x<y)
  let t = var 2
  4t<m  ← find (get archL (‵4× t) triv)
  let m = var 3
  wide  ← get gap x y t m (x<y ,, (dt ,, 4t<m))
  dense ← get scaledT x y m wide
  done dense
```

- A lemma is applied to terms like a function; `get` adds its conclusion,
  `find` and `find₂` also open one or two `∃`.
- `fact` states a lemma with named variables and proves it at elements, one
  argument per variable.
- Hypotheses are Agda names; no environments, restrictions or re-wrapping.
- Variables in proofs are still `let t = var 2`.

**A design constraint found on the way.**  The first version had one verb
and computed the new context from the lemma's conclusion.  It exhausted the
2 GB heap on the first proof (about 6 s, 11 s, 46 s over three successive
lines): the computed context sits in the implicit arguments of every later
formula.  Contexts must come from the shape of a type, hence three verbs.

| | library `Density` | `ProofDensity` (§8) | `DensityRules` |
|---|---|---|---|
| terms and formulas | – | 31 | 31 |
| lemma statements | – | 59 | 47 |
| proofs | – | 87 | 75 |
| adapters and library statements | – | 51 | 18 |
| **total** | **95** | **228** | **171** |
| check time / peak memory | not measured | 7.8 s / 0.98 GB | 7.8 s / 0.99 GB |

(Non-blank, non-comment lines; the arithmetic lemmas `gap`, `step`, `divide`
are excluded from all three.  The library figure includes its definitions
of `Between` and `Dense`, which the ports import.)

**Assessment.**  The proofs now read line by line like the mathematics.  The
module as a whole is still about 1.8 times the library's, mostly because
each fact used must be stated as a formula (the library does that
arithmetic inline) and the term operations are declared locally.  Not
covered: `∨` (ProofLang's `cases` is available but has no do form), and the
quality of error messages has not been assessed.

## 11. Case splits (2026-12-22)

`MaxRules.agda` ports the upper-half lemma of `OrderedField/Lattice`
(`z < max x y ⇔ z < x ∨ z < y`, from `max-<` by cotransitivity): two nested
`∨` eliminations, `∨` introduction on both sides, and a `⊥` branch.  The
only addition to the design is `casesⁿ`, a few lines in `Rules.agda`.

```agda
split₁ ← get cotrans z (M x y) x z<M
casesⁿ split₁
  (λ z<x → done (inl z<x))
  λ x<M → do …
```

- It typechecked with no change to the design (4.6 s, 0.78 GB).
- The library builds a subobject `Orₛ` with `or₁`, `or₂`, `or-out` and
  `glue-or` so that the disjunction can be glued; none of that is needed.
- Size: 51 lines against 48 for the library block, so no saving here: the
  facts and statements take the room the `Orₛ` encoding did.
- A case split ends a block: both branches prove the goal, so a step common
  to both after the split has to be a separate theorem.

**Error messages** (three deliberate mistakes: `inr` for `inl`, a wrong
term argument, a wrong hypothesis): each is reported at the exact
expression.  The message itself is poor — a mismatch of de Bruijn indices
(`there here != here`) followed by the whole hypothesis list as unreduced
`subᶠ` terms, 900–1200 characters or more.

## 12. In the library: `Categories.Internal.Proof` (2026-12-22)

| module | contents | from |
|---|---|---|
| `Proof.Substitution` | substitution and weakening; `sub→`, `sub←` | `ProofLang` |
| `Proof.Syntax` | `Hyps`, `Lemma`, `_⊢_`, `Proof` | `ProofLang` |
| `Proof.Soundness` | `soundness` | `ProofLang` |
| `Proof.Rules` | `get`, `find`, `find₂`, `cases`, `fact`, `Theorem`, `theorem`, `at-elements`, `sound∃₂` | `Rules` |

Open `Proof.Rules`; it re-exports the rest. Do not open it together with `Do.*`: they share
names. Differences from the prototypes:

- `casesⁿ` is called `cases`, and the raw constructor is hidden.
- `at-elements t x y p` reads a theorem at elements, replacing
  `soundness (derivation t) ((_ , x) , y) (p , tt)`.

The Density and `IsMax` ports check against it in 9.3 s (0.99 GB) and 5.7 s (0.67 GB).
`sound∃₂` is defined in `Rules` for a reason: see Performance.md, "Proof language".

**First use.** `Categories.Object.OrderedField.Rules` states 17 standard facts once, under the
library's own names (open it qualified: `get O.<-cotrans x y z x<y`). There are none about ≤,
which is a negation. `OrderedField.MaxUpper` proves the upper half of a maximum with them and
replaces the hand-built disjunction in `OrderedField.Lattice`. The proof is 50 lines against 47
(non-blank, non-comment); `Lattice` is 46 lines shorter, and `MaxUpper` is 76 with its header.
The gain is that nothing in it is about covers or restriction. It uses two of the 17 facts, so
it does not show whether sharing them pays.

## 13. Readable errors (2026-12-22)

The hypotheses and goals in an error message were unreduced substitutions (§11). In
`Proof.Rules` a statement is now a function of terms in any context, and `get` returns it applied
to the terms given. With two hypotheses swapped in the `IsMax` proof, the goal at the end of the
message changes from

```
subᶠ ⌊ ((tt , var 0) , var 1) , M (var 0) (var 1) ⌋
  (variables … (∙ ▹ C ▹ C ▹ C) .proj₁ .proj₁ .proj₂ <′ variables … .proj₂)
```

to `var 0 <′ M (var 0) (var 1)`. Over four deliberate mistakes the messages went from 1.1–2.8 KB
to 0.7–0.9 KB in the prototype; in the library, longer module names add about 0.2 KB.

How: the types of `get` and `suppose` are computed by recursion on the context while carrying the
statement along (`ForTerms`, `AtVariables`), so what remains is the statement's own body, already
applied. The substitution lemma needed for soundness is a hypothesis, `Natural`.

What it asks of the user:

- `fact Θ statement refl proof` and `theorem t refl`: the `refl` proves `Natural`. It was
  accepted for every statement of the Density and `IsMax` ports.
- `∃ˢ[ t ∶ X ] φ` in statements, not `∃ᶠ[ t ∶ X ] φ`: the latter's named variable is numbered from
  the outside, which does not compute in an unknown context. Inside `∃ˢ`, terms from outside are
  still weakened by hand (`wkᵗ x`).

Cost: none measurable (single runs: Density 12.4 s before, 11.6 s after; `IsMax` 7.6 s and 8.3 s).

Still rough: a theorem's own variables print as `‵ there here`, not `var 1`; the first line of an
error can be an index mismatch (`here != there here`); every message lists all hypotheses.

## 14. Named variables: `Categories.Internal.Proof.Named` (2026-12-22)

*The form of proofs shown here has changed: see §15.*

In `Proof.Rules` a variable is a number (`let r = var 2`). In `Proof.Named` it is bound where it
is found, and statements need no `wkᵗ`:

```agda
assoc⇒ᵖ : Theorem (∙ ▹ Γ ▹ Qᶜ) (λ p s → Sumₛ φ₁₂ φ₃ [ p , s ] ⟹ Sumₛ φ₁ φ₂₃ [ p , s ])
assoc⇒ᵖ = suppose λ p s h → do
  (r , m) ← find (get (split φ₁₂ φ₃) p s h)
  m₁₂     ← get to₁₂ p r (fstᵖ m)
  (a , n) ← find (get (split φ₁ φ₂) p r m₁₂)
  …
```

| to | write |
|---|---|
| state a lemma proved at elements | `fact Θ statement refl proof` |
| use a lemma of `Proof.Rules` | `restate (core L) statement refl refl` |
| turn a proof into a lemma | `theorem t refl refl refl` |
| read a lemma at elements | `at-elements L x y p` |
| use an equation fact `⊤ⱽ ⟹ s ≐ⱽ t` as evidence | `eq L x y` |

**How it works.** A variable is a de Bruijn level with the type it claims to have, so formulas
and evidence need no context while a proof is written. The proof is then translated to a
`Proof.Syntax` derivation, and three `refl`s check that the statement's variables, then the
proof's, have the types they claim, and that the evidence proves what each rule needs. Levels
with a well-formedness proof are from Chlipala's *Certified Programming with Dependent Types*
("Intensional Transformations"); converting every such term without a check would need
parametricity (Atkey, Lindley and Yallop, *Unembedding Domain-Specific Languages*, 2009). We
found no precedent for doing this to proofs whose hypotheses mention the bound variables.

**Soundness.** Nothing new is trusted: the result is a typed `Proof`. The formula a hypothesis
claims is not compared directly, only where it is used.

**First use.** `disjoint₊` and `located₊` in `Reals.Properties.Sum`, `Sum-assoc` and
`Sum-between` in `SumLaws`, with shared facts in `OrderedField.Named` and `Properties.CutFacts`.
Covers and restriction no longer appear in them, apart from the export of `Sum-between`. The
files are longer (336 to 352 lines, 335 to 376) and need more memory (1.32 to 1.51 GB, 0.92 to
1.33 GB).

**Still rough.** There is no rule to rewrite inside a formula with an equation, other than
`conv`. (Explicit terms and the second definition are gone: §15.) `Proof.Rules` and `OrderedField.Rules` remain, so there are two
styles until their users move.

## 15. Four improvements, in the library (2026-12-23)

*`find`, `parts` and `_,,_`, used here, are replaced in §16.*

The main clutter left in §14's proofs was explicit terms and projections. `Proof.Named` now has
one form of proof, below, which replaces `suppose` and `theorem`. The proofs of §14 use it:

```agda
assoc⇒ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p s → Sumₛ φ₁₂ φ₃ [ p , s ] ⟹ Sumₛ φ₁ φ₂₃ [ p , s ])
  (λ { p s h → do
    (r , r∈ , s-r∈) ← find (get (split φ₁₂ φ₃) h)
    m₁₂             ← get to₁₂ r∈
    (a , a∈ , r-a∈) ← find (get (split φ₁ φ₂) m₁₂)
    sum₂₃           ← get (join φ₂ φ₃) (r-a∈ ,, (s-r∈ ,, eq telescope))
    m₂₃             ← get from₂₃ sum₂₃
    sum             ← get (join φ₁ φ₂₃) (a∈ ,, (m₂₃ ,, eq add-diff))
    done sum })
  qed
```

1. **Terms left out.** `get` and `eq` take a lemma's terms implicitly. `Fmⱽ` and `Tmⱽ` are data,
   so unification reads the terms off the evidence. In these proofs every term is found, also
   those that only the conclusion mentions, which later lines fix. A term can be given by
   position, `get L {p} h`, but not by name, so variables the premise does not determine should
   come first.
2. **One definition per theorem.** `prove` takes the statement, the proof and `qed`, one pattern
   synonym for the three `refl`s. **The braces matter:** with a plain `λ p s h → …` both proofs
   measured run out of 2 GB; with `λ { … }` they cost the same as two definitions. Probably
   because an extended lambda is a definition of its own, which the types of the checks mention
   by name.
3. **Equations.** `congᵖ` and `pairᵖ` are in the front end; with `pairᵖ` and `conv`, `halves` is
   proved in the language. `ring 3 (λ r a s → (r :- a) :+ (s :- r) := s :- a) solved` states a
   ring equation once and proves it with `Data.Real.Abstract.Solver.Ring`
   (`Categories.Object.OrderedField.Ring`). The five ring facts of
   these proofs are done so; `room`, an inequality, is still proved at elements.
4. **Conjunctions taken apart by matching.** The witness of `find` comes with the parts of its
   property, and a theorem's premise arrives in parts: `λ { p q (low , high) → … }`. `parts`
   does it for other evidence, `_,,_` puts a conjunction together. No rule was added: a part is
   `fstᵖ` or `sndᵖ` of the evidence. An eight-fold conjunction matched in one pattern checked
   in 6.1 s and 0.92 GB.

**Cost.** The files are 350 and 362 lines (352 and 376 before); exported statements are unchanged.
Two changes to what `qed` checks then made it cheaper:
- *Trees of formulas only.* The two trees compared were indexed by the evidence, so each node held
  all the evidence below it as a hidden argument, and it was compared again at each level. Without
  the index, that check takes 0.9 s instead of 7.4 s for the disjointness of a product, and the
  module 8 s and 1.3 GB instead of 14 s and 3.0 GB. `Sum` went from 12.0 s and 1.52 GB to 10.3 s and
  1.33 GB, `SumLaws` from 9.8 s and 1.32 GB to 8.9 s and 1.14 GB.
- *Wait for the whole proof.* The type of the checks is stuck until the translation meets no hole
  and no undetermined term. An interactive load of `Sum` with a hole in a proof takes 10 s and shows
  the goal, `Pf` of a formula; before, it ran out of 2 GB after 44 s.

**Mistakes.** Swapped evidence, a wrong hypothesis and the wrong side of a disjunction are
reported at their line in about ten lines. A false ring equation is reported at `solved`: `false
!= true`, then noise. A term that nothing determines is reported in four lines, with the place of
its `get` and of the `qed` that waits for it.

## 16. One argument per premise (2026-12-23)

In §15 evidence had to be packed for `get` (`_,,_`) and its conclusion unpacked (`find`, `parts`).
Now `get` takes the premises one by one and binds the conclusion already taken apart:

```agda
disjointˡ = prove (∙ ▹ Γ ▹ Qᶜ) (λ p q → L [ p , q ] & U [ p , q ] ⟹ ⊥ⱽ)
  (λ { p q q∈L q∈U → do
    (w , (ab , cd) , below)     ← get (splitL L₁ U₁ L₂ U₂) q∈L
    (v , (a′b′ , c′d′) , above) ← get (splitU L₁ U₁ L₂ U₂) q∈U
    (s , s∈ab , s∈a′b′)         ← get (common ic₁) ab a′b′
    (t , t∈cd , t∈c′d′)         ← get (common ic₂) cd c′d′
    q<st                        ← get interior-loⱽ s∈ab t∈cd below
    st<q                        ← get interior-hiⱽ s∈a′b′ t∈c′d′ above
    no                          ← get <-asym q<st st<q
    done no })
  qed
```

- **`_&_` separates premises**, `_⟹_` comes before the conclusion. `φ ∧ⱽ ψ` is one premise, for
  what belongs together (a box, the bounds on a point). The separator is needed because a
  conjunction does not say how many arguments it is. To the core language both are `_∧ᶠ_`, so
  derivations, soundness and the types at elements do not change.
- **`Ev φ` is the type of evidence for `φ`**: a pair for `∧ⱽ` and `&`, a pair of a witness and
  its property for `∃ⱽ`, `⊢ⱽ φ` for the rest. It is used in the same way for the arguments and
  the conclusion of `get`, the hypotheses of a theorem, `done`, `cases`, `inl` and `inr`.
- **Gone** from proofs: `find`, `parts`, `_,,_`, `fstᵖ`, `sndᵖ`, `give`, `triv`. A premise `⊤ⱽ` takes no
  argument.
- `get` remains: a lemma is a statement about the category, not an Agda function, and a witness
  exists only on a cover.

**Used in** `CutFacts`, `OrderedField.Named`, `Sum` and `SumLaws` (exported statements unchanged),
and in `Properties/ProductCut`, migrated from a trial port on 2026-12-23. Its lemmas about corners and
boxes are in `ProductFacts`, disjointness is in `ProductDisjoint`. All twelve exports have the types
they had, checked by `refl` against the old file.

**Cost** (`--safe`, 2 GB limit, one module at a time; before: §15's language)

| Module | Before | Now |
|---|---|---|
| `Sum` | 10.3 s, 1.33 GB | 10.0 s, 1.32 GB |
| `SumLaws` | 8.9 s, 1.14 GB | 8.7 s, 1.30 GB |

`ProductCut` before and after (`scripts/time-modules.py`: `--safe`, 2 GB limit, compacting GC):

| Module | Lines | Time | Memory |
|---|---|---|---|
| before: `ProductCut` | 340 | 12.3 s | 1.15 GB |
| `ProductFacts` | 218 | 15.1 s | 1.42 GB |
| `ProductDisjoint` | 133 | 10.4 s | 1.31 GB |
| `ProductCut` | 193 | 10.8 s | 1.38 GB |
| `OrderedField.Named` (three facts added) | 64 | 5.2 s | 0.70 GB |

The migrated files are longer in total and take about three times as long, because each module
repeats its imports and `ProductFacts` states the facts about corners and boxes as lemmas. The
common point of two intervals took about 50 lines, mostly covers and restriction, and takes under 40
with its statement at elements.

`ProductDistrib` and `ProductLocated`, migrated on 2026-12-23. Old and new files were timed one after
the other, as above:

| Module | Lines | Time | Memory |
|---|---|---|---|
| before: `ProductDistrib` | 332 | 24.8 s | 1.57 GB |
| `ProductRows` (arithmetic) | 133 | 8.1 s | 0.93 GB |
| `ProductDistrib` | 156 | 14.4 s | 1.58 GB |
| before: `ProductLocated` | 221 | 20.8 s | 1.38 GB |
| `ProductMargins` (arithmetic) | 175 | 8.9 s | 1.02 GB |
| `ProductLocated` | 136 | 11.9 s | 1.48 GB |
| `CutFacts`, before | 95 | 7.5 s | 0.89 GB |
| `CutFacts` (`above₂`, `below₂` added) | 124 | 7.8 s | 0.88 GB |
| `ProductDisjoint`, before | 133 | 11.4 s | 1.34 GB |
| `ProductDisjoint` (`above₂` moved out) | 117 | 11.5 s | 1.34 GB |

`located-×` was seven nested steps in 76 lines, after a last step (`finish`) of 40. It is now one `do`
block of about 20 lines, with a lemma `narrow` used once for each factor. `distL` and `distU` were 47
lines each, after 26 for each joined box (`coreL`, `coreU`); they are now six steps each and share the
lemma `joined`.

**A fact's proof must be a named lemma** (corrected in §17; this said "opaque"). The first versions of
both files ran out of 2 GB, and splitting the proofs did not help: three steps were enough. A fact
whose whole proof is one lemma, defined on its own and applied to its variables, avoids this
(`fact Θ statement refl add-belowᵉ`): `ProductDistrib` went from over 2 GB to 0.8 GB of live data, and
`ProductLocated` from 1.7 to 0.7 GB, part of it from `narrow`. The lemmas in `ProductRows` and
`ProductMargins` are also `opaque`, which is harmless but not what helps.

**Mistakes.** Wrong evidence is reported at the argument. With one argument too few, the message
names the missing premise. With one too many it is obscure: `Pf _G !=< (_A → Pf G) → Pf G`. A
hole shows its goal, now as `Ev (r <ⱽ q)`.

**Terms by position are gone** from `ProductCut`. All that the trial gave (`get lb₄ {a} {b} {c} {d}`,
`get lower₂ {m} {n}`, `get C₁.inhabitedL {p}`, `get <-cotrans {a′} a<r`) can be dropped: later lines
of the proof determine them. So leave terms out first, and give one only when `qed` waits for it.
`roundL⇐` and `roundU⇐` no longer use `<-trans` four times: `below-down` and `above-up` move
all four corner inequalities along an inequality.

**Still clumsy**
- The box of a member is one witness `w : Q⁴` with its ends read off by projections, so `splitL` and
  `splitU` each repackage the box that `Mul-elim` gives. Not tried: four separate witnesses.
- Each lower fact has an upper twin with the same proof (`below-down`, `above-up`; `roundL⇐`, `roundU⇐`).

## 17. A category with no numbers, and what a fact's proof costs (2026-12-23)

### The trial

`_scratch/Numberless/`, over a regular extensive category and nothing else; nothing from `src/` is
imported. `Relations.agda` proves in the language:
1. composition of relations distributes over union, `R ⨾ (S ∨ₛ T) ≅ₛ (R ⨾ S) ∨ₛ (R ⨾ T)`, which needs ∃
   and a case split;
2. Frobenius reciprocity, `∃ₛ f (S ∧ₛ f ^* T) ≅ₛ ∃ₛ f S ∧ₛ T`;
3. `φ ∧ₛ (ψ ∨ₛ χ) ≅ₛ (φ ∧ₛ ψ) ∨ₛ (φ ∧ₛ χ)`.

The proofs of 2 and 3 at elements are in `Subobject.Lattice` (`∃-Frobenius`, `∧-distribˡ-∨`). There was none
of 1, so `RelationsElements.agda` was written for the comparison. One direction of 1, before:

```agda
λ x z h →
  let c ▸ (y , xy , yz) = to (⊩-⨾ R (S ∨ₛ T)) h
      (b , yz₁ , yz₂)   = to (⊩-∨ {φ = S} {T}) yz
  in ⊩-local⟨⟩ {φ = (R ⨾ S) ∨ₛ (R ⨾ T)} c (from (⊩-∨ {φ = R ⨾ S} {R ⨾ T})
       ( b
       , ⊩-resp-≈ {φ = R ⨾ S} (⟺ ⟨⟩∘) (from (⊩-⨾ R S) (pureᴸ
           ( (y ∘ e₁ b) ∘ id
           , ⊩-later {φ = R} id (⊩-later {φ = R} (e₁ b) xy)
           , ⊩-later {φ = S} id (⊩-resp-≈ {φ = S} ⟨⟩∘ yz₁))))
       , …))                                        -- the same again for T
```

and after:

```agda
λ { x z xz → do
  (y , xy , yz) ← get ⨾-split xz
  side          ← get (∈-∨⁻ S T) yz
  cases side
    (λ yz∈S → do
      xz∈S ← get ⨾-join xy yz∈S
      xz∈  ← get (∈-∨⁺ (R ⨾ S) (R ⨾ T)) (inl xz∈S)
      done xz∈)
    (λ yz∈T → …) }
```

**It works with no numbers.** `Proof.Named` needed no change and nothing from `OrderedField`. All three
theorems checked at the first attempt.

**Legibility.** It pays where there are covers and restrictions to hide. 1 is clearly better: the
steps are the argument, and `⊩-later`, `⟨⟩∘` and both covers are gone. 2 is somewhat better: one named
step per line instead of nested `from`s, at about the same length. 3 is not better: its proof at elements
hardly restricts anything, and in the language it is twice as long. There is no reason to migrate
`Subobject.Lattice`, and it could not be: the language is built on it.

**Missing or clumsy**
- *Membership in a built subobject.* The language knows `x ∈ⱽ S` for a given `S`, but has no lemmas for
  `S ∧ₛ T`, `S ∨ₛ T`, `f ^* T` and `∃ₛ f S`. `Membership.agda` states them, eight facts in about 20 lines,
  each a forcing clause of `Internal.Logic`. They belong in the library if such proofs are written there.
  With them, each use is a `get` of its own, which is most of the steps of 2 and 3.
- *Their subobjects must be given:* `get (∈-∨⁻ S T) yz`. Left implicit, `∧ₛ` and `f ^*` unfold to pullbacks
  and their arguments are not found. `_⨾_` is `opaque`, and `get ⨾-split xz` finds `R` and `S`.
- *Rewriting along an equation* is `conv (symᵖ fx≐y) fx∈`, with the direction to work out by hand.
- *From elements to `≅ₛ`* at a product needs a small lemma (`≤-pairs`), as at elements.

**Cost** (`--safe`, 2 GB limit, compacting GC, imports already checked)

| Module | Lines | Time | Resident | Live data |
|---|---|---|---|---|
| `Compose` (shared definitions) | 62 | 4.0 s | 0.42 GB | 227 MB |
| `Membership` | 49 | 4.5 s | 0.43 GB | 230 MB |
| `RelationsElements` (1, at elements) | 55 | 4.7 s | 0.46 GB | 225 MB |
| `Relations` (1, 2 and 3, in the language) | 166 | 6.6 s | 0.61 GB | 283 MB |

Most of each time is loading imports.

### Can `fact` keep its proof opaque by itself?

**No, not with `Lemma` as it is. But the proof need not be opaque: it is enough that it is a name.**

*The cost reproduced.* `_scratch/FactCost/`: the facts of `ProductRows` as named lemmas without `opaque`
(`RowsN`), with the arithmetic written inside `fact` (`RowsI`), and a theorem of one step that uses one
of them (`UseN`, `UseI`). The last three rows use copies of `ProductDistrib`.
Most were run once, up to four at a time. Live data (maximum residency) varies by up to about 20% from run
to run (`UseI`: 1465 to 1729 MB), so only the large differences mean anything.

| Fact's proof | Theorem | Time | Live data |
|---|---|---|---|
| a named lemma | one step | 8.4 s (0.9 s the theorem) | 578 MB |
| written inside `fact` | one step | 17.2 s (9.4 s the theorem) | 1465 MB |
| an `opaque` named lemma | `ProductDistrib` | 14.1 s | 777 MB |
| a named lemma, not `opaque` | `ProductDistrib` | 14.0 s | 775 MB |
| written inside `fact` | `ProductDistrib` | – | over 2 GB |

`ProductLocated` with the `opaque` taken out of `ProductMargins`: 745 MB against 712 MB, no real difference.

*Where the proof is visited.* Importing the fact costs nothing (536 MB either way), and its interface is
no larger. The time is all in checking the theorem, with only some 2000 comparisons. It goes to Agda's
syntactic equality test, a shortcut that compares two terms node by node before evaluating them. `get L`
reads the statement of `L` by unfolding `L`, and `L` unfolds to a term that contains its proof, so the
terms compared contain the proof too. That last step is inferred; what is measured is that limiting the test
(`--syntactic-equality=1`) takes the one-step theorem from 1465 to 478 MB. A name stays one node,
because nothing evaluates it: that is why naming the proof is enough.

*Tried*
- **`opaque` inside `fact`** (`RowsW`, `UseW`: the soundness proof under an opaque function): 1357 MB, no real
  difference from `UseI`. As suspected, the function does not unfold, but its argument is still part of the term.
- **A limit on the test**, `{-# OPTIONS --syntactic-equality=N #-}` in the file with the theorem.
  `ProductDistrib` with the arithmetic written inside `fact`:

  | N | 1–4 | 5 | 7 | 10 | 14, 20, 100, none |
  |---|---|---|---|---|---|
  | | stopped after 50–75 s | 581 MB, 13.2 s | 646 MB, 13.6 s | 574 MB, 14.3 s | over 2 GB |

  With N = 7 the present `Sum`, `SumLaws`, `ProductFacts`, `ProductCut`, `ProductDisjoint`, `ProductLocated`
  and `ProductDistrib` all pass, at about the same speed and with the same or less live data. Not adopted:
  it is a setting of each file or of the build, not of the language; the range that works is narrow, and
  was found by trial for one theorem; and the unit is an internal detail of Agda. It is a good test of
  whether a slow theorem suffers from this, and a way out for one file. Put it in the file's pragma: on
  the command line it applies to stdlib and agda-categories too, and rechecks them.

*Why not in `fact`.* `add-below = fact Θ s refl h` has to unfold for its statement to be read, and it then
contains `h`, whatever `fact` does with it. A function cannot give its argument a name.
**What might work, not tried:** put the statement in the type, `add-below : Lemma Θ s`, so that `get` reads
it without unfolding the lemma. That changes the type of every lemma and the API, so it is a redesign.
It is not worth it for this alone, as naming the proof costs the author one line.
