# Questions from Chris

Answers are inline, marked **A:**. Where I read the repo it says so. Where it is
my judgement or from memory of the literature and not checked here, it says that too.

## Logic
- What should be exported in the Logic prelude?

  **A:** Today a client opens `Logic` (which already re-exports `Local`, `Cover`,
  `Lattice`, `Heyting`), `Formula` and `Induction` separately (Logic.md §5). A
  prelude should be one module with the same `regular extensive` parameters (plus
  optional `H`, `pnno`) and a *small* export list:
  - Forcing: `_⊩_`, the clauses `⊩-∧ ⊩-∨ ⊩-∃ ⊩-Eq`, intro forms, `⊩-local`, `⊩-stable`, `⊩-resp-≈`.
  - Locality: `Locally`, `Locally-do`, `runᴸ`, `glueᴸ`, `Refute`.
  - Syntax: `Fm`, `⟦_⟧ᶠ`, `_⊨_`, `sound`, and the `⊨-…` helpers.
  - Induction: `N-ind-⊨` (and `N-ind-⊩` for one-off subobjects).

  Not exported: pullback and cover plumbing, and the lattice laws (`∃⊣^*`, Frobenius,
  Beck–Chevalley). Those are for building the logic, not using it. The test is that
  every module of the reals should need only the prelude, apart from `using` lists.

- Need a tutorial: Logic.md isn't really sufficient
  - e.g. what would classical logical connectives correspond to?

    **A:** The connectives are the same ones. What differs is how much the covers
    do. ∨ and ∃ are *local* (a witness only on a cover). Two things make them
    classical:
    1. Take Γ = ⊤ in a category where covers of ⊤ are just inhabitation. Then
       `∃` is "there is an element" and `∨` is "one of the two, on some cover".
       With choice the cover splits, so you recover ordinary Σ/⊎ (squashed).
    2. Excluded middle `φ ∨ ¬φ` holds at every stage exactly when the logic is
       Boolean. Setoids with classical meta-reasoning is that case. Sheaves on a
       non-trivial space is not.

    So "classical" is not a different set of connectives. It is an extra axiom
    (`φ ∨ ¬φ`, or ¬¬-stability), and the reals work avoids needing it.
    I'd put this in the tutorial as a table of "constructive vs classical reading
    of each connective".
  - how does one prove 1 + 1 = 2?

    **A:** There is no forcing in it. `1 + 1 ≈ 2` is an equation of maps `⊤ ⇒ N`.
    Define `add` by PNNO recursion, so that `add ∘ ⟨ a , zero ⟩ ≈ a` and
    `add ∘ ⟨ a , suc n ⟩ ≈ suc ∘ add ∘ ⟨ a , n ⟩`. Then it is two rewrites with
    the β-laws and `refl`. Forcing (`⊩-Eq`) only appears when the equation sits
    inside a *formula*. I'd make this the first worked example of the tutorial,
    followed by one with ∃ (e.g. "∃ n. n + 1 = 2") to show the cover. I haven't
    written it. Say if you want me to.
- Would a syntax help?
  - or just better combinators?

  **A:** `Formula` already is the syntax, for *statements* (`∃ᶠ`, `∧ᶠ`, …, with
  `sound` to read them back). The pain is on the *proof* side: `to`/`from`, explicit
  `{a = …} {φ = …}` (`⟨_,_⟩` is not injective, so these don't infer), and the
  `Locally` threading. A syntax for proofs would need reflection or macros, and the
  Performance notes suggest elaboration cost would hurt. I'd improve combinators
  first (a prelude, do-notation, fewer explicit arguments) and a tutorial, and
  only then reconsider.
- Does (pre)topos imply Regular+Extensive?

  **A:** Yes. A pretopos is a coherent (hence regular) category that is
  effective and extensive, and every elementary topos is a pretopos. The converse
  fails: a pretopos has no power objects. (Standard facts, Johnstone Elephant A1.4
  and A2.4. I haven't checked agda-categories' definitions of these.)
- Would (pre)topos improve logic ergonomics?

  **A:** A pretopos barely does. It adds effective quotients, which help
  constructions (ℚ as a quotient) but give no ∀ or ⇒. Those need *locally cartesian
  closed* structure, which is today's `HeytingSubobjects` parameter. A topos gives
  that for free (`Sub X` is Heyting, and Ω and power objects exist), so `H` stops
  being a parameter. Cuts could then be maps `X ⇒ Ω` instead of subobjects of
  `Γ × ℚ`. The price is that the spec stops applying to regular extensive categories
  that are not toposes. Is that coverage something you want to keep?

## Algebra
- ElementLaws more natural as a collection of smaller records?

  **A:** Probably yes, along the stdlib pattern (`IsMagma → IsSemigroup → IsMonoid …`),
  one record per law group, each extending the last. That avoids restating laws
  across Group/Ring/Field. Caveat from Performance.md: record declarations that
  mention our own operations can be slow, so measure on one pilot before converting.
- More natural to declare the "elementwise" structures first, then the "usual"
  versions are the elementwise instantiated at \top?

  **A:** The idea is right but "instantiated at ⊤" is not quite it. In a category
  without enough points (sheaves), ⊤-elements do not detect equality. What is true is
  a Yoneda statement: a structure on `X` is the same as a *natural family* of
  structures on the sets `Hom(Γ, X)` over all stages Γ. So "elementwise" means
  "at every stage, naturally", not "at ⊤". That is a good design: state laws once on
  elements, with naturality as one generic lemma. The cost is the naturality
  obligations. (My reading of the design, not something I measured.)
- Alternatively, do we have a way to declare a generic algebraic structure
  (Lawvere theories?) that "lifts" more ergonomically?

  **A:** Yes for the *equational* part (monoids, groups, rings): a Lawvere theory, or
  a signature plus equations, with a model in 𝒞 being a finite-product-preserving
  functor. Homs, functoriality and the lifting along product-preserving functors
  then come for free. It does not cover ordered fields: ≤, apartness `#` and
  inverses-where-nonzero are not equational. They need coherent/geometric theories.
  So a generic framework would handle Group→Ring cleanly and then stop. I haven't
  checked whether agda-categories has a usable Lawvere-theory development.
- There is a _lot_ of boilerplate, when a coherent declaration of a generic
  structure could shortcut much of it, e.g. homs, functoriality, naturality,
  etc.
- Would not necessarily remove standard versions, but move them to a parallel
  hierarchy?

  **A:** (Both together.) Keeping the standard records as thin wrappers over the
  generic one is the safe route, since downstream code does not change. The risk is
  two hierarchies drifting apart and generic elaboration being slower than the
  hand-written records. Given the 1-minute/2 GB budget I'd pilot it on one
  equational chain (e.g. Monoid → Group → Ring), compare typecheck time, and only
  then decide.

## Reals
- I am surprised by the definitions of Cauchy and Dedekind Reals at
  Categories.Object.Reals.Specification. Are they textbook-standard?

  **A:** Partly. Per the header, the axioms follow the HoTT book ch. 11: Dedekind
  = Archimedean ordered field with every two-sided cut of ℚ realised (Def. 11.2.1,
  terminal among Archimedean fields). Cauchy = Cauchy complete Archimedean field,
  initial in the HoTT book via the higher inductive definition. The classical
  textbook definition ("complete Archimedean ordered field") collapses these
  because completeness notions coincide under choice or excluded middle. The
  non-textbook part is `IsRationallyApproximable` (see next answer), which is there
  because we have no HIT.
- I did not understand "Without approximability the Dedekind reals would
  qualify, and they need not be initial."

  **A:** The bundle `CauchyReals` is meant to pin down an object that is *initial*
  among Archimedean Cauchy-complete fields. Look at "Cauchy complete + Archimedean"
  alone: the Dedekind reals ℝᴰ satisfy it, since Dedekind complete implies Cauchy
  complete. There is always a unique map ℝᶜ → ℝᴰ. If ℝᴰ also satisfied the spec,
  and ℝᶜ ≠ ℝᴰ (as in some sheaf toposes, without countable choice), then
  `ℝᴰ` and `ℝᶜ` would both be "the Cauchy reals" and the spec would not determine
  an object. Adding "every element is a limit of rationals" kills this. It says the
  field is *generated* by ℚ, which is what gives uniqueness of the map out. In the
  HoTT book the HIT's induction principle supplies that for free.
- Can't we identify CauchyReals with initial Cauchy complete Archimedean ordered
  field and Dedekind with the terminal? And then in Setoids, these are the usual
  Cauchy and Dedekind reals?

  **A:** Yes, that is a theorem and a fine *definition* (matches your
  extrinsic-universal-properties preference). Defined as initial, no approximability
  predicate is needed. It becomes a *consequence*. The predicate form exists
  because it is a property of one object, with no quantification over all other
  fields, so it is easier to state and use. I'd suggest the universal-property
  statement as the headline definition and the predicate bundle as an equivalent
  characterisation.

  Setoids caveats: the initial one is the usual Cauchy reals (regular sequences
  of rationals up to Cauchy equivalence), fine. Terminal Dedekind is the problem.
  Cuts are predicates on ℚ, which live in a bigger universe than Setoids, so ℝᴰ is
  not an object of the same category. It is terminal only among fields in a
  predicative sense, or with cuts of limited size. I haven't checked how the repo's
  Dedekind side handles this.

## General
- When is opaque better than irrelevance, abstract, or decidable?

  **A:** They solve different problems.
  - `opaque`: for *conversion cost*. Use it on a definition whose body is
    expensive to unfold and where only a few lemmas need the body (those say
    `unfolding`). Everything else goes through the lemmas. This is the recurring fix
    in Performance.md (ℚ fractions, `*-seq`, `pullback`/`image`, `⟦_⟧ᶠ`).
  - `abstract`: similar, but all-or-nothing hiding, with no selective `unfolding`.
    `opaque` is preferable now.
  - Irrelevance: conversion skips irrelevant arguments and fields, so it can save
    time when equating records or terms that carry large proofs. It does not stop
    Agda unfolding *data* (the usual cost here), and the proof is still checked once
    where written. Performance.md line 55 records a case where it did not help.
  - `Decidable`: swaps constructing a proof for running a decision procedure at
    check time. `T (isYes d)` reduces to `⊤`, which has η, so comparing two such
    proofs is free and no proof body is unfolded. The cost moves to evaluating the
    procedure whenever the type is normalised: small if cheap, large if it unfolds
    expensive arithmetic (gcd-based ℚ). It only works on closed, concrete
    instances. With free variables (a stage Γ, `x : ℝ`) the procedure is stuck and
    the type never becomes `⊤`. It doesn't help comparing *data*.
  - Rule of thumb: irrelevance for proof comparison, `opaque` for data unfolding,
    `Decidable` only when the procedure is cheap to run.
  - Measured (2026-12-18, Performance.md): irrelevance and `Prop` turned a > 100 s
    proof comparison into 0.2 s; `Decidable` gave no saving on closed ℚ; irrelevant
    `ℝ.regular` is rejected under `--safe`.
- What's the best way to remove milestones from documentation?

  **A:** Keep milestone numbers only in PLAN.md and commit messages. In module
  headers and docs, replace "M18c"-style labels with the module name or topic. I'd do it as a
  mechanical pass: `grep -rnE '\bM[0-9]+[a-z]?\b'` over `src` and the `.md` files,
  rewrite each hit by hand (many are cross-references that need the target module's
  name), and review the diff. I can do it if you like.
- Which (pre)topoi have real number objects? All with PNNOs?

  **A:** Toposes with an NNO: yes. Both the Dedekind reals (via power objects)
  and the Cauchy reals (via exponentials and quotients) exist, and in a topos
  NNO implies PNNO. They can differ (Johnstone Elephant D4.7). For a *pretopos* with
  PNNO it is not automatic, since the constructions need exponential or power-like
  structure. Our spec only *states* the axioms in regular extensive categories with a
  PNNO, and says nothing about existence there. (Literature claim, from memory.
  Not verified here.)
- Should be careful about explicit vs implicit arguments
  - seem to be several places where implicit is easily inferred but explicit is
    used
  - should have a note why (e.g. performance) when this is the case

  **A:** Agreed. Proposed convention: implicit when inferable from a later
  argument or the result type. Explicit only where inference demonstrably fails
  (like `⊩-∨`'s `{a} {φ} {ψ}`, which is not injective in `⟨_,_⟩`) or for performance,
  with a one-line `-- explicit: …` comment saying which. Then audit existing
  signatures and flip those without a reason. I haven't done the audit. It is a
  mechanical pass (flip, typecheck, keep if it breaks or slows).
