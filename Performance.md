# Typechecking performance notes

These are lessons learned while building the library, so they don't need to be found again.
PLAN.md §1a states the rules; this file records the evidence and how to diagnose problems.

Budget: **each module should check in under about one minute, and typechecking must never
use more than 2 GB of RAM.** Always run Agda as `agda +RTS -M2G -RTS …` (the `Makefile`
passes it through `AGDA_RTS`). Agda then stops with `Heap exhausted` instead of growing
without bound; treat that exactly like a timeout and bisect (below). To see actual peak
use, add `-s` to the RTS flags (`+RTS -M2G -s -RTS`) and read "maximum residency" /
"total memory in use".

The limit holds per module but not for one process checking the whole library: a cold
`agda src/Everything.agda` holds onto memory from every module it has checked and ran out of
heap at Integers. So `make check` runs `scripts/check-each.py`, which checks one module per
Agda process in dependency order (cold: about 19 minutes for the whole library, every
module under a minute). `check-each.py` prints each module's time but does not fail on a
slow one, and CI runs with `RAMLIMIT=0`, so neither limit is enforced automatically there.
`make progress` still uses one process, so run it warm, or check modules one at a time.

## Diagnosing

- Use `agda --profile=definitions File.agda` for per-definition timings. It prints only
  when checking finishes, so it is useless if a definition never finishes.
- If checking never finishes, **bisect by truncation**:
  1. Copy the first *n* lines of the module into a scratch module (rename the `module` line).
  2. Time it with `timeout`.
  3. Halve the range until you find the declaration that stalls.
  4. Then test variants of that one declaration in isolation.
  Cheap, and it found both of the big problems below.
- Low CPU use (around 20–35%) during a "hang" is normal for Agda here. It is not a sign of
  lock contention between parallel `agda` processes; it was always a slow declaration.
- Time each module by itself (`agda src/…/X.agda`). `make progress` only shows which
  module it is on.
- Agda 2.7 writes `.agdai` interfaces for WIP modules with unsolved holes, and the batch CLI
  prints nothing about the holes. A few-second, silent run can mean the module was loaded
  from cache, and then the MCP `load_and_goals` may also report no holes. To see real timings
  and holes, delete the module's `.agdai` under `_build/` first.

## Root cause behind almost everything: ℚ normalisation

stdlib's `ℚ` keeps numerator and denominator in lowest terms. So every `_+_`, `_*_`,
`_/_`, `1/_` and so on computes a gcd. Whenever Agda unfolds ℚ arithmetic on open terms,
for conversion checking, unification or the positivity checker, it can grind for a very
long time. Almost every fix below keeps Agda from unfolding ℚ arithmetic.

## Findings

| Problem | Symptom | Fix |
| --- | --- | --- |
| Reflection ring solver (`Tactic.RingSolver`) on ℚ | Stuck on gcd normalisation | Use `Data.Rational.Solver` (`solve n (λ … → lhs := rhs) refl …`). |
| Concrete fractions such as `+ 1 / suc i`, and `ℕ→ℚ` | Every lemma mentioning them unfolds gcd code; Base took over 300s | Make them `opaque`. Only the few lemmas in `Data.Real.Rational` that need the definition say `unfolding`. Everything else uses those lemmas. |
| Untyped `where` binding (`a = #0⇒awayFromZero x#0` in `inv`) | 66s of inference for one definition | Give the binding a type signature: `a : AwayFromZero x`. Base went from 78s to 6s. |
| Implicit arguments under non-injective ℚ operations (`∣_∣`, `_+_`, `_-_`) | Slow or unsolved metas | Pass the implicits explicitly, and give `subst` motives explicitly. |
| `_<_` on ℝ as a plain definition `Positive (y - x)` | Unifying `x < y` with metas unfolds `_-_` on ℝ, then ℚ arithmetic. `IsStrictPartialOrder`'s `trans` field alone ran for minutes; `Properties.Order` (all holes) never finished | Make the relation a **record**. Record type constructors are injective, so `x < y =?= _i < _j` solves the metas directly. |
| A `record`/`data` whose field type mentions our own ℝ operations (even just `Positive (- y)`, or via a helper definition) | **Declaring** the type took minutes. The positivity/occurrence checker walks into `-_`, `_+_` and their regularity proofs. Irrelevant fields and `no-eta-equality` don't help | State fields on the **sequence terms** (`y [ 1 ·⁺ n ] ℚ.- x [ 1 ·⁺ n ]`). Hiding the operation behind `opaque` also works. |
| `_≃_` as a plain definition `∀ n → …` | `≃-isEquivalence` left metas unsolved: `x ≃ x` does not determine `x` | Make it a record (`mk≃`), like `_<_`/`_≤_`. |
| Congruence lemmas over ℝ operations with inferred implicits (`+-cong (*-comm x y) (*-comm x z)` in `*-distribʳ-+`) | 40s+ for one line. Agda solves `_x + _u =?= x * y + x * z` by unfolding ℝ's `_+_` and then ℚ arithmetic, before it looks at the arguments | Pass the implicits explicitly (`+-cong {x * y} {y * x} {x * z} {z * x} …`): 40s → <1s. This is the ℝ-level version of the ℚ rule above. |
| `where`-bound abbreviation of an ℝ term (`y = inv x x#0`, then `x * y` in the statement) | Never finished. `y` is not syntactically `inv x x#0`, so comparing `x * y` with `x * inv x x#0` unfolds `_*_` and then ℚ arithmetic | Write the term out, or use `let` (it is substituted, so the terms stay syntactically equal). |
| ℝ terms that are equal only by unfolding, under `_*_` (stdlib's `x - y` in `IsHeytingCommutativeRing`'s fields vs ours) | Field's bundle never finished, though `x - y ≡ x -ˢᵗᵈ y` by `refl` checks instantly. `z * a =?= z * b` puts both sides in whnf and compares the sequences, where `ℚ._*_` unfolds | Make `*-seq`/`*-regular` **opaque** in Base, so `z * a =?= z * b` stops at `*-seq z a =?= *-seq z b` and compares `a =?= b`. Proofs about products sit in `opaque unfolding *-seq` blocks. Each half alone was not enough (see next row). |
| Passing a lemma whole into a stdlib record field whose type is the "same" up to module copies (`#⇒invertible : … Invertible 1ℝ _*_ (x - y)`) | Still never finished after the opaque fix. The field's `Invertible` and `_-_` come from other module applications, and the whole-type comparison is slow. `subst` with an *inferred* endpoint is just as bad: it solves the meta under `_*_` | Rebuild the value so Agda compares component types (`let (z , l , r) = lemma p in z , l , r`): 5s. Where a `subst` is needed, give the equation as a named lemma, not inline `refl` with a meta endpoint. |
| `where`-bound subsequence `ys j = xs (M j)` in Completeness | Never finished (5 min timeout). Lemmas about `xs (M j)` were used where `ys j` was expected, under `∣ _ - _ ∣` | Write the subsequence as a λ, `λ j → xs (M j)`; it β-reduces to the same term. 300s+ → 4.5s. Same rule as the `inv` alias row. |
| Irrefutable `let (c , q , …) = density⁺ … p` and `<-cotrans (up …) z`, with the implicit `x`, `y` left to inference (Uniqueness `apart`; Density `between-ℕ` as one big `let`) | Over 3 min, or out of heap at 2 GB. `x < y` is `⟨ x , y ⟩ ⊩ <ₛ`, and `⟨_,_⟩` is not injective, so Agda unfolds the pairing to solve `x`, `y` | Pass `{x = …} {y = …}` and destructure in a `where` helper with a written type (`go : Dense⁺ … → …`); split long `let` chains into small typed stages. 200s+ → 5s. |
| One long proof term mixing a ring-hom lemma with the wrong stage (`FH.+-cong _` where `_` had to be inferred; Cauchy `loc`) and nested `<-trans`/`<-resp-≈` with inferred endpoints | Out of heap at 2 GB in 25 s, with no error message; the real type error only showed after stubbing | Bisect with `{!!}` (stub the suspect definition; if the rest is fast, refill it in pieces). Give each step a `where` binding with a written type, and pass the stage object (`FH.+-cong (Γ′ c) …`) and forcing implicits (`{a = …} {φ = …}`) explicitly. Out of heap → 14 s. |

### Categorical layer (internal logic)

| Problem | Symptom | Fix |
| --- | --- | --- |
| agda-categories' `pullback` (products + equaliser) and our `image` left transparent | Conversion checks unfolded the constructions; Lattice stalled for over 300s | Make them `opaque`; use only their universal properties. Don't bind `where pb = pullback …`: refer to the opaque term. |
| Subobject implicits (`{φ ψ}`) left to unification | `_≤ₛ_`, `_≅ₛ_`, `_∨ₛ_`, `⊥ₛ`, `Sub X` unfold, so they are not injective: unsolved metas, or slow solving | Pass the subobjects explicitly: `⊩⇒≤ {φ = …} {ψ}`, `⊩-∨₁ {φ = …}`, `⊥ₛ {Y}`, `≤ₛ-refl {x = …}`. |
| The element `{a}` of `⊩-^*` / `⊩-⊥` left to unification inside `⊩-ext … λ {_} {a} → mk⇔ …` | `^*-⇨` 96s, `^*-⊥` 19s, `^*-∧` 3s | Pass `{a = a}` (bind it with `λ {_} {a} →` in front of `mk⇔`): `^*-⇨` 0.5s, Lattice 32s → 9s. |
| Lambdas passed to `mk⇔` whose type has an implicit Π (`∀ {Δ} (g : Δ ⇒ Γ) → …`) | "implicit function type vs explicit" errors: `mk⇔`'s argument types are not yet known | Bind the implicit by hand: `λ a⊩ {_} g …`, `h {_} g …`. |
| A `where`-bound definition with no type signature inside an `opaque` block (`C = cover c` in Product's `Mul-elim`) | Out of heap at 2 GB after 6+ min; with a smaller heap, "Missing type signature for opaque definition" and unsolved metas. Opaque definitions are never inferred from their uses | Give every local definition in an opaque block a type signature (and pass `{a = w}` to `∧-out`): 400 s → 7 s. |
| `with` on a cotransitivity split inside the small-box lemmas (Bounds) | Out of heap at 2 GB | Match in a `go` helper whose argument type is written out, as for `compare`; Bounds 12 s. |
| Setoids: `x ∈ φ` as a Σ, `pt x : ⋆ ⇒ X`, binders `{φ}` with no type | `Carrier ?X =?= Carrier X` never solves `?X`: unsolved metas everywhere | Make `_∈_` a record; give `pt` its setoid explicitly; annotate `{φ ψ : Sub X}`. |

The internal algebra modules (`Object.CommutativeRing` 0.9s, `Object.OrderedField` 7s cold) needed nothing new: the
rules above (explicit subobject implicits, `{a = …}` on `⊩-^*` / `⊩-∨`, `≤` as a record)
were enough.

Number objects, Recursion (3s) and Arithmetic (3s) also needed nothing new. Element-level laws are proved
through one principle (`by-rec`) whose hypotheses are short `○` chains, and implicit `f`/`g`
of `rec-zero`/`rec-suc` are passed explicitly (`rec` unfolds, so it is not injective).

Number objects, Boolean and Order (7s cold). `compare` was first written with `with split (x <? y)` and
took 10.5s alone; matching in a local `go` whose argument type is written out brings it to
under 0.1s. The `with` abstracts the scrutinee out of a goal full of composites. Passing the
implicit `x`/`y` of `≤⇔∸≈zero` etc. explicitly made no difference on its own.

Number objects, Integers (11s cold, with its `CommutativeRing` dependency). Six `solve` calls with up to six
variables, over `homSemiring Γ` (the solver module is opened per lemma at that `Γ`), cost
little. Ring laws are first proved at generalised elements and converted once by
`fromElementLaws`, so no point-free reasoning is repeated per law.

Number objects, Rationals (17s cold, 1.7 GB). `fromℤ-<⇔` alone never finished (over 150s): Z's `_<_` and
`_<F_` are plain definitions, so solving the implicits of `ℤ.<-resp-≈`, `<F-resp-~` and
`<-cross` against the expected type unfolds Z arithmetic. Passing all their implicits
explicitly brought it to under a second. Same rule as the ℝ rows above.

The Specification module ran out of heap (over 2 GB in 30s) as soon as `IsCut` mentioned ℚ's `_<_`:
ℚ's order is `transport (rationals-unique …) C.isOrderedField`, and checking against it
unfolded the concrete construction of Q. Making `toConcrete` and `isOrderedField` `opaque`
in `Rationals/Ordered` brought the module to 5s and 0.5 GB. Rule: definitions built from a
concrete construction and used abstractly downstream go behind `opaque`.
The same happened with `positivesInvertible F = F.inverse …`: with any body, later uses
unfolded the coequaliser construction inside `inverse` and ran out of heap. An `opaque`
block (and explicit implicits) fixed it; use `proj₂` for the equation.

### Setoids instance (Cauchy.agda, 10 s)

Here the ℝ is Bishop's, so conversion problems end in `mkℝ` and ℚ normalisation, and the
rationals object is the concrete quotient construction, so they can also end in reduced
fractions inside Setoid maps.

- **Comparing ℝ terms that are only convertible.** `B.∣ u B.- v ∣` with u, v given as
  `(E ∘ a) ⟨$⟩ δ` versus a convertible but different spelling unfolds `B.-`/`B.∣_∣` to
  `mkℝ` or exhausts the heap. Fix: helpers whose ℝ values are **variables** (`u v w`),
  with hypotheses `(E ∘ a) ⟨$⟩ δ ≃ u`; equalities between spellings go through `≡.refl`
  on variables (`dist-at`).
- **`R.- b` vs `IsCommutativeRing.- … b`.** In argument position the ring negation and
  subtraction elaborate via the `IsCommutativeRing` field, while signatures keep `R.-_`.
  Compare at the morphism level with a transport lemma (`tr x y ≡.refl`), which is cheap.
- **Generic over the rationals.** Lemmas stated at the concrete rationals object unfold
  its construction and exhaust the heap. State them for any ring R with
  `IsRationals R` and `f : CommutativeRing⇒ R ℝᴿ` (module `Eval`) and instantiate once.
- **Two module copies of a definition.** `PositivesInvertible` is a definition (a Σ) in
  `NumberObjects`, which both Cauchy.agda and Rationals.agda apply. Checking Rationals'
  `positivesInvertible` against Cauchy's `PositivesInvertible Q.ℚ-ring` (identical when
  printed) exhausted the heap: the copies have different names, so Agda reduces both
  sides to whnf, through the Σ into the concrete ring operations. Record types
  (`IsRationals`, `CommutativeRing⇒`) don't have this problem: after unfolding the copy
  they stop, and arguments are compared. Fix: take `IsRationals R` and project
  `invertible` inside the generic module.
- Other slow spots, fixed by small lemmas: `proj₁ (B.dist⇒within …)` at concrete terms,
  a single `mk⇔` (two lemmas instead), and `where`-abbreviations in implicit positions.
- Bisect with holes: replace a body by `{!!}` and time each run under `timeout 40`.

### Dedekind cuts (Cut 15 s, Order 12 s, Rational 20 s, Locate 9 s, Sum 9 s, Properties/Negation 6 s, Addition 30 s, Dedekind/Negation 19 s, SumLaws 6 s, Group 11 s, RingSolver 3 s)

- **`where`-bound abbreviations of formulas.** `T₂ = InhUₛ ∧ₛ T₃` etc. as `where`
  bindings inside `cut-⇔` made it time out: the bound `∧ₛ` terms were unfolded (to
  pullbacks) when compared with the top-level `Cutₛ`. Fix: define the conjuncts at top
  level and build `Cutₛ` from them, so the terms are syntactically equal.
- **Hidden binders in λs.** `λ g q → …` for a field `∀ {Δ} (g : Δ ⇒ Γ) …` creates the
  meta for `Δ` outside the λ ("Cannot instantiate metavariable … not in scope"). Write
  `λ {Δ} g q →`, in both branches of `mk⇔` too.
- **A record whose field mentions a forcing formula.** `record _≤_ x y` with field
  `refute : … → y ∘ g < x ∘ g → IsInitial Δ` (where `_<_` is `⊩ <ₛ`, `<ₛ = ∃ₛ …`) ran
  out of 2 GB on the record declaration alone: the positivity checker unfolds `<ₛ` into its
  image and pullback constructions. In `OrderedField` the same record is fine because
  `<ₛ` is a field there. Fix: make `_≤_` a function (a Π type), or keep the formula abstract.
- **An untyped `where` binding of a cut proof.** `make ic = fromCut n ic′ where ic′ = …`
  with `lower-make` stated about the same `ic′` ran out of 2 GB: the two copies were
  compared by unfolding. Fix: a named top-level (private) definition used everywhere.
- **Elements built by `make`.** Lemmas mentioning `⌜ q ⌝ᴰ ∘ h` and `⌜ q ∘ h ⌝ᴰ` (naturality,
  order embedding) took over 200 s while `⌜_⌝ᴰ` was transparent; making `⌜_⌝ᴰ` `opaque`,
  together with its two membership lemmas, brought the module to 20 s.
- **Addition and negation together** took 44 s in one module; split into
  `Dedekind/Addition` (30 s) and `Dedekind/Negation` (19 s). Split a module once it
  nears 45 s.
- **Associativity of the product** in one module took 56 s and 1.5 GB, mostly in the
  DeadCode and Coverage passes over large nested `where` blocks. Moving the
  lower-witness lemma (`lowPt`) to its own module (`ProductPoints`, 28 s) left
  `ProductAssoc` at 23 s.
- **The stdlib ring solver (`Algebra.Solver.Ring.NonReflective`)** over
  `fromCommutativeRing … (λ _ → nothing)` can't cancel `x − x` (no zero test), so the
  two normal forms differ and the proof fails. Fixed by `Data.Real.Algebra.Solver.Ring`: use ℤ as the
  coefficient ring (n ↦ n × 1), whose equality is decidable; then `solve n (λ … → … := …)
  refl` proves any commutative-ring identity in about a second.
- **Generic cut lemmas with forcing hypotheses.** State laws such as `0 + x ≈ x` once,
  for arbitrary formulas, with hypotheses like `⟨g,r⟩ ⊩ Z ⇔ r < 0`
  (`Properties/SumLaws`), and wrap them in thin modules over ℝᴰ that use `ℝᴰ-ext`
  (`Dedekind/Group`). The generic module never sees ℝᴰ's opaque structure, so both stay fast.
- **Forcing lemmas with formula implicits** (`⊩-∧`, `⊩-^*`, …): pass `{φ = …}`
  explicitly; and use typed local functions instead of `with`.

### Dedekind reals: the field (CommRing 13 s, Positive 8 s, Apart 7 s, Witness 14 s, Properties/Inverse 9 s, Dedekind/Inverse 14 s, Field 7 s, Reals 11 s)

- **Implicit stage-change arguments.** A helper `S< : x₀ ∘ h ≈ x′ → y₀ ∘ h ≈ y′ → x₀ < y₀ →
  x′ < y′` with `x₀ y₀` implicit left them unsolved whenever an equation was `refl` or
  `∘-1`: `_<_` on ℚ is a forcing clause, not injective, so the hypothesis does not fix
  them. Pass `x₀ y₀` explicitly.
- **Box eliminations** stay fast as typed `go` helpers (one per Σ to destructure), as in
  the product laws; no `with`.
- **Generic witness formulas.** The inverse cut is two instances of one formula
  `Witₛ φ ρ` (∃ a witness in φ related by ρ), with roundedness proved once from two
  hypotheses (`shrink`, `closed`) — the same trick as `Properties/SumLaws`.

### Later modules (Ring, Cauchy construction, analysis)

- **Pointwise operations on a concrete carrier** (`Reals.Instance.Setoids.Ring`). With
  `(x + y) ⟨$⟩ γ` defined as Bishop's `+` applied pointwise, one pointwise conversion step
  unfolded `+` down to ℚ normalisation: a minute and the whole heap. The operations are
  now `opaque` copies (`plus`, `times`, `negate`), so the step reduces to `plus a b` and
  stops. `plus-≈` and friends get back to the ring's operations, and the law proofs
  `unfold` the copies in their own opaque block.
- **Specialising a cut value to `π₁`, `π₂` too early** (`Categories.Object.Reals.Properties.MaxDedekind`).
  Computing the value of the max cut directly at `π₁`, `π₂` took 4:42. Proving it for
  variables x, y first and then specialising takes 14 s (Logic.md §4, Gotchas).
- **A local witness used in a type** (`Categories.Object.Reals.Properties.CountableChoice`). `Locally.val
  (near x)` appears in the types of later lemmas. With `near` transparent, Agda unfolded
  it into the proof of `density` and went over 2 GB. With `near` `opaque` the module
  checks in well under the budget.

### Abstract structures (Data.Real.Abstract, all under 2.1 s and 280 MB cold)

- Stdlib-only, with identities proved by hand (no ring solver), so every module checks in
  about 1–2 s. Order/Structures 0.6 s, Lattice/Properties 1.0 s, Field/Properties 2.1 s
  (273 MB), Field/Lattice 1.7 s, Exp/Properties 1.4 s. The Bishop instances
  (`Bishop/Instances/*`) take about 5.5 s and 800 MB, nearly all of it loading Bishop.
- Bishop's `ℝ` is a record with eta, so comparing two terms built from `_+_`, `-_` or `inv`,
  even identical ones, expanded them and normalised the regularity proofs inside. That
  made `Bishop/Instances/Complete` take over 2 minutes and approach 2 GB. Making the proofs
  `+-regular` and `neg-regular` `opaque` in `Bishop/Base`, and adding an `opaque` wrapper
  `inv′` in `Instances/Field`, brought it to 6 s. Only proofs are hidden, so no computation
  is affected, and every dependent still checks (`make check`, 2026-12-12).
- `Reals/Instance/Setoids/Exp` first took 80 s, then 218 s at 2 GB. It and
  `External/CauchyReals` each built a private copy of the same `E = orderedHeytingField R`,
  and instantiating `Analysis.Exp … orderedField IL.max` made Agda compare the two copies
  by unfolding them. Exporting `E` from `External/CauchyReals` and reusing it brought `Exp` to
  9 s. This is the same rule as above: pass one copy of a structure, never two equal ones.
- The internal pseudo-order split (`IsPseudoOrder` inside `IsOrderedField`) changed no
  timings: `OrderedField` 12.8 s, `Rationals` 20.8 s and `Analysis/Series` 17.4 s, both
  before and after, with dependencies already compiled.
- `with` inside a large `where` block cost Field/Lattice 23 s and 1.27 GB: each `with`
  re-abstracts the whole `where` context. Eliminating the sum with `[_,_]′` instead gave
  1.7 s.

## Rules of thumb

- Make arithmetic helpers on ℚ `opaque`, and expose them through lemmas.
- Make internal elements built from formulas (cuts, names) `opaque`, and expose them by
  their forcing clauses.
- Keep the sequence of an ℝ operation that does real ℚ work behind `opaque` (as with
  `*-seq`), so that terms built with that operation compare by their arguments.
- Don't abbreviate ℝ terms, or sequences of reals, with `where` bindings in statements.
- Proof fields that are only carried (never used to build relevant data) can be `.irrelevant`
  or `Prop`: this removed a > 100 s comparison in a ten-proof ℚ record. A field whose proof
  is *used* (Bishop's `ℝ.regular`) cannot be: the projection is rejected without the unsafe
  `--irrelevant-projections`. `Decidable` does not save time on closed ℚ.
  Measurements: "Irrelevance, `Prop` and `Decidable`: measured" below.
  Use `let`, a λ, or write the term out.
- Prefer a local function with a written-out argument type over `with` when the goal is a
  large categorical term.
- When filling a stdlib structure field, if passing the lemma whole is slow, rebuild the
  value (a tuple, or a λ) so that the components' types are compared instead.
- If a whole module stalls, put holes in the suspect fields: when that is fast, the
  stall is in the conversion of the filled terms.
- Give every `where`/`let` binding a type.
- Make relations that will be unified against metas records (or `data`), not definitions.
- Keep our own ℝ operations out of `record`/`data` field types.
- When calling a lemma whose implicits sit under ℝ or ℚ operations (`_+_`, `_*_`, `-_`,
  `∣_∣`), pass those implicits explicitly. Unsolved metas can also hide behind a timeout:
  once the slow part is fixed, check again for "unsolved metas".
- Express estimates for ring laws as `c * 1/[1+ n ]` and let `≃-by-bound` do the
  archimedean step. Each law is then one `≤-Reasoning` chain with a couple of `solve`
  calls, and the whole of Ring checks in under a second.
- Keep a big formula reading (`Cutₛ = ⟦ Cutᶠ ⟧ᶠ`) `opaque`, and specialise a lemma to
  `π₁`, `π₂` only after proving it for variables: see Logic.md §4 (Rollout to the Dedekind
  modules, Gotchas) for the 30 s to 76 s and 4:42 cases.
- **Facts about `SetoidsQ` next to ℝ** (`Reals.Instance.Setoids.DedekindCuts`, M24). The
  proof written directly over `SetoidsQ` exhausted the heap, as did passing a fact about
  it as a `Σ` of an equation. Write the argument in a module generic over the rationals
  object, and hand it instance facts as a **record declared beside their proof**
  (`Rationals.Fraction`), so the types are compared by name. With the same facts a
  definition or an inline `Σ`, Agda unfolded the construction of ℚ to compare them.
- **Inferring points under an embedding** (same module). `lt-of` and `L-down` take
  points `a`, `b` that occur only as `ρ a` in the hypotheses. Leaving them implicit, inside
  `mk⇔`, cost over 100 s; passing them explicitly and stating each direction as a lemma
  with its type brought the module to 17 s. `with` in `L-open` cost 18 s (45 ms without).
- A morphism obtained by descent (`proj₁` of a Σ built from `Locally` binds) should come from
  an `opaque` Σ. In `Categories.Object.Reals.Analysis.Exp`, `exp-converges = proj₂ (limit-descend …)` exhausted
  2 GB in 48 s, because Agda unfolded the whole local construction to compare the two
  sides. With the Σ `opaque` (`exp-sum`) the module checks in 9 s and 1.5 GB. Also pass
  the sequence explicitly (`limit-descend {x = expS}`), so it is not inferred by unification.
- Avoid `rewrite`. `with` is fine but can be slow. Prefer `subst`/`cong` with explicit
  motives, or equational reasoning.
- If a module goes over the budget, split it, or use irrelevance, `abstract` or `opaque`.
- Don't let a definition from a module copy meet the same definition from another copy
  at a concrete instance; pass records (`IsRationals`) instead.
- Categorical layer: keep limit/image constructions `opaque`, and pass subobjects and
  generalised elements explicitly to forcing lemmas.
- Don't declare records whose field types mention concrete formulas (`∃ₛ`, `∧ₛ`, …): the
  positivity check unfolds them. Use a function, or a record over an abstract `Sub`.

### Theory framework (`Categories/Internal/Theory`) and its ordered-field wrappers (`Pilot/Heyting`)

- **Type round-trip components at the composite's exact shape.** In `OrderedFields≃Models`, typing the components of `G∘F≈id` as `OrderedField⇒ (fromModel (toModel F)) F` made Agda unfold `fromElementLaws` while comparing records by eta (about 19 s each way). Typing them as `OrderedField⇒ (Functor.F₀ (FromModels ∘F ToModels) F) F` makes the comparison syntactic: 45 s down to 6 s. Writing `fromModel (F₀ ToModels F)` is not enough.
- **Prove connective cases once, over abstract subobjects.** Lifting a formula along a functor (`⊩-lift`) checked in about 40 s while each case mentioned `⟦ fmᶠ S φ ⟧ᶠ`. Proving the ∧/∨/⇒/≐/rel steps once for arbitrary subobjects and morphisms (`∧-core`, …) and instantiating them took it to about 25 s, with the module split along the terms/forcing seam.
- **A record, not a synonym, for homomorphisms.** `NModel⇒` defined as a synonym for `Model⇒` made `FromModels` take 33 s; a record with the same fields takes 6 s.
- **Match on the formula before the evidence.** A compiler `fmᶠ ev φ` that splits on the fragment evidence first gets stuck on a neutral `ev`; split on `φ` first.

### Proof language (`Categories/Internal/Proof`)

- **Where a lemma is defined can matter as much as its type.** With `sound∃₂` defined in
  `Proof.Soundness` and re-exported by `Proof.Rules`, `let (c ▸ p) = sound∃₂ … in c , p` in the
  Density port took 65 s; defined in `Rules` itself, the whole module takes 9 s. Importing it
  directly from `Soundness` was also fast. Not explained: probably copies of copies made by the
  two parameterised re-exports being unfolded in a comparison. If matching on the result of a
  re-exported name is slow, import it from where it is defined. Seen again (24 s) when a further
  module re-exported it from `Rules`: do not re-export `sound∃₂`.
- `with` on such a result exhausted 2 GB; use `let`.
- **A `refl` that runs a checker: compare data whose types need no computing.** In `Proof.Named`
  the two sides were nested record pairs whose types were computed by running the translation
  again; one proof took 27 s and 2.3 GB. Comparing two trees indexed by the translated proof
  brought it to 6.4 s and 0.85 GB. Removing that index again, once the types were cheap without it,
  helped as much on a larger proof (7.4 s to 0.9 s): an index is a hidden argument of every
  constructor, so a tree indexed by the proof is compared together with the proof at every level.
  A check of something unfinished should have a type that is stuck until it is finished, or Agda
  compares partial results. Pairs as `data` instead of records also helped (records are
  compared field by field). `opaque` on the soundness proof or the compiler did not.

## Splitting the aggregate check

After the trigonometry layer, `src/Everything.agda` peaked at 2.24 GB checked in one process. `make check` and `make progress` now start from three aggregates: `Everything.Abstract` (1.07 GB), `Everything.Categorical` (1.50 GB) and `Everything.Setoids` (1.76 GB). `Everything.agda` imports all three and is only rendered to HTML (`make html RAMLIMIT=0`). A two-way split, with the abstract layer separate from the rest, was not enough: `Reals.Instance.Setoids` pulls in the Bishop side, so the categorical rest alone needed 2.20 GB. After later additions (abstract `exp` and `erf`, reals by universal property, and internal-logic conversions), measured aggregate peaks are 955 MiB (`Everything.Abstract`), 1429–1432 MiB (`Everything.Categorical`), and 1748–1806 MiB (`Everything.Setoids`), with a full `make check` taking about 19 minutes across 258 modules (measured before the logic library was split off).

Trigonometry lesson: applying many abstract module applications directly at Bishop's ℝ made one type comparison (`cos two < 0ℝ`) run for minutes. Doing all the applications abstractly in one module (`Trig/Series/Elementary`) and applying that once at ℝ took 7 s.

## Irrelevance, `Prop` and `Decidable`: measured (2026-12-18)

Benchmark script: `_scratch/IrrelExp/gen.py` (not tracked by git) generates one module per variant and times it on Agda 2.7.0.1 (`+RTS -M2G -c`, 3 runs, median). The baseline is an empty module with the same imports: 4.9 s, 0.72 GB, which is stdlib loading. All workloads use closed rationals (`+ k / (k + 3)`).

| Signature | Variant | Result |
|---|---|---|
| **1.** record with one proof field `∀ m → ∣ seq m ∣ ≤ 1/[1+ m ]`, 300 instances, each compared with a beta-redex copy of its proof | relevant / `.irrelevant` / `Prop` | 5.0 / 5.0 / 5.1 s: no difference, all at baseline |
| **2.** record with ten ℚ proof fields (`+-comm`, `*-distribˡ-+`, `≤` facts); `swp i ≡ i` where `swp` rebuilds the record from its fields | relevant | **> 100 s** with a single instance (declaration and construction: 5 s; the one comparison is the whole cost) |
| | `.irrelevant` | 5.2 s |
| | `Prop` (`Pr A : Prop`) | 5.2 s |
| **3.** closed order facts `a ≤ b`, 1000 of them | hand proof (`*≤*` with the difference computed) | 14.0 s, 1.10 GB |
| | `toWitness (a ≤? b)` | 15.8 s, 1.19 GB |
| | `T ⌊ a ≤? b ⌋` (a `⊤` value, no ℚ-proof) | 19.3 s, 1.53 GB |
| **4.** closed ℚ equations `(a + b) * a ≡ (b + a) * a`, 1000 of them | `refl` | 22.9 s, 1.89 GB |
| | `toWitness (_ ≟ _)` | > 60 s, 2.25 GB |
| | structural `cong (_* a) (+-comm a b)` | 43.1 s, 2.31 GB |

What this says:

- **Irrelevance removes proof comparison, and when it matters it matters enormously.** In 2, one conversion between two instances of a ten-proof record over closed rationals went from over 100 s to nothing. Ordinary `.field` and `Prop` fields behave the same. In 1 there was nothing to save because the compared proofs were syntactically close. So the benefit shows up exactly when two proof terms that are convertible only by evaluation get compared, and it is large then.
- **`Decidable` did not help here.** In 3 the `⊤`-valued form was not cheaper than the hand proof (19.3 s against 14.0 s), because evaluating the decision procedure on closed rationals (gcd normalisation) is itself the cost, as predicted. In 4 `toWitness (_ ≟ _)` was the slowest of the three. The η-on-`⊤` saving is real but is paid for by running the procedure. It does not help with free variables, where the procedure is stuck.
- **Even refl on closed ℚ terms is expensive** (4): 1000 equations cost 18 s over baseline. Avoid closed ℚ literals in proofs; use `opaque` fractions (see the rows above).
- **Irrelevance is not free to adopt.** Making `regular` irrelevant in Bishop's `ℝ` (`.regular : IsRegular seq`) fails at its first use: `+-regular` builds a relevant `≤` proof from `regular x …`, and Agda reports `Projection regular is irrelevant. Turn on option --irrelevant-projections`. That flag is unsafe, so with `--safe` an irrelevant field can only be projected in irrelevant positions. The field has to be a `Prop`, or a type whose elimination is only used irrelevantly (stdlib `_≤_` on ℚ is `Set`-valued, so it is not).

Rule: irrelevance or `Prop` for proof fields that are only *carried* and never *used* to build relevant data; `opaque` for data whose unfolding is the cost; `Decidable` only for closed instances with a cheap procedure.
Caveats: fixed workloads on one machine; 1 and 4 are small, and the 3000-instance runs hit the 2 GB heap or the timeout, so those numbers measure top-level-declaration count more than proofs. The cause of 2's cost was identified by removing the comparison, not by profiling.

## Implicit versus explicit arguments: the convention and its measured cost

**Rule.** An argument is implicit when it is certain from the other arguments, that is, when its
name occurs in the type of a later explicit argument and Agda can solve for it. It stays explicit
in two cases. (1) Inference fails: the name sits under a defined function (`_*_`, `_·⁺_`), a
projection (`e₁ c`) or `⟨_,_⟩`, none of which is injective. No comment is needed; the signature
simply does not typecheck as implicit. (2) The flip typechecks but is slower, because unification
must solve the argument through such an operation. These carry a `-- explicit: <reason>` comment
with the measured times.

**Audit result.** Two passes over every top-level signature (names that are a bare token in a
later explicit type, then names occurring only nested in one), each module timed against a
baseline: 88 definitions in 75 files were flipped, with `make check` passing after each pass
(19.5 and 20.6 min). The only performance exception found is `recentre` in
`Categories/Object/Reals/Analysis/Recentre.agda` (`g` implicit: 6.3 s to 8.1 s). Most other
candidates fail inference outright. Slow flips are therefore rare; the earlier rules in this file
(pass implicits under non-injective operations) concern call sites, not signatures.

**Method.** `scripts/implicit-scan.py` finds candidates, `scripts/implicit-apply.py` rewrites a
signature, its clauses and every call site and keeps the change only if the module and all its
dependents typecheck without slowdown, and `scripts/implicit-run-all.py` runs it over the library
in dependency order. A module that exceeds 150 s counts as a failure.
