# The internal logic

How the logical connectives (`agda-internal-logic/src/Categories/Internal/`) work, how the rest of the library uses them,
and what it is like to prove things with them.

New to this? Start with [Tutorial.md](Tutorial.md): two worked examples and a table of
constructive versus classical readings. This file is the reference.

## 1. The picture

We work in a category 𝒞 that is **regular** (images, covers that are stable under
pullback) and **extensive** (well-behaved coproducts). There is no Ω and no exponentials.

- A **predicate** on an object X is a subobject `φ : Sub X`: a mono `ιₛ φ : domₛ φ ↣ X`.
- An **element** of X is a *generalised* element `a : Γ ⇒ X` at some **stage** Γ.
  In Setoids, Γ = ⊤ gives ordinary elements. In sheaves, Γ ranges over open sets,
  and "an element at stage U" is a section over U.
- `a ⊩ φ` ("a forces φ") means that a factors through φ:

  ```agda
  record _⊩_ (a : Γ ⇒ X) (φ : Sub X) where
    field witness : Γ ⇒ domₛ φ
          factors : ιₛ φ ∘ witness ≈ a
  ```

This is **Kripke–Joyal semantics**. Forcing is the bridge: formulas are built as
subobjects, and each one is *used* through an Agda type (a Σ, a ×, a function) given by a
forcing clause.

Two facts underpin everything:

| Lemma | Meaning |
|---|---|
| `⊩-stable g : a ⊩ φ → a ∘ g ⊩ φ` | Truth is stable under moving to a later stage Δ → Γ (restriction). |
| `⊩-local c : a ∘ cover c ⊩ φ → a ⊩ φ` | Truth is **local**: to prove φ at Γ, prove it on a cover of Γ. |

A `Cover Γ` is a regular epi `cover : Γ′ ⇒ Γ` (Base). A `BinaryCover Γ` is two maps
`e₁ : Γ₁ ⇒ Γ`, `e₂ : Γ₂ ⇒ Γ` that jointly cover (`[ e₁ , e₂ ]` is regular epi). Covers
compose (`c ⊙ d`, Logic) and pull back along any map (`pullback-cover`).

## 2. The connectives

Each connective is a construction on subobjects (Lattice, Heyting) together with a
forcing clause, a `⇔` between "a forces the formula" and an Agda statement.

| Formula | Built as | Forcing clause: `a ⊩ …` iff |
|---|---|---|
| `⊤ₛ` | `id` | always (`⊩-⊤`) |
| `φ ∧ₛ ψ` | pullback | `a ⊩ φ × a ⊩ ψ` (`⊩-∧`) |
| `f ^* φ` (substitution) | pullback along f | `f ∘ a ⊩ φ` (`⊩-^*`) |
| `⊥ₛ` | initial object | Γ is initial (`⊩-⊥`): "false" means the stage is empty |
| `φ ∨ₛ ψ` | image of `[ ιₛ φ , ιₛ ψ ]` | there is a binary cover with `a ∘ e₁ ⊩ φ` and `a ∘ e₂ ⊩ ψ` (`⊩-∨`) |
| `∃ₛ f φ` | image of `f ∘ ιₛ φ` | there are a cover c and `b : Γ′ ⇒ X` with `f ∘ b ≈ a ∘ cover c` and `b ⊩ φ` (`⊩-∃`) |
| `∀ₛ f φ` | right adjoint to `f ^*` (only when `HeytingSubobjects` is given) | for every `g : Δ ⇒ Γ` and `b` with `f ∘ b ≈ a ∘ g`, `b ⊩ φ` (`⊩-∀`) |
| `φ ⇨ₛ ψ` | `∀ₛ (ιₛ φ) (ιₛ φ ^* ψ)` | at every later stage, φ implies ψ |
| `Eqₛ X` | diagonal `⟨ id , id ⟩` | `⟨ a , b ⟩ ⊩ Eqₛ X ⇔ a ≈ b` (`⊩-Eq`) |

The pattern is that ∨ and ∃ are **local**: they do not give a single witness at Γ, only a
witness on some cover of Γ. In sheaves this is exactly "locally, one of the two holds".
This is why the theory is constructive: `x < y ∨ y < x`-style choices cannot be made
globally.

There are also introduction forms (`⊩-∨₁`, `⊩-∨₂`, `⊩-∃-intro`), and `glue`/`⊩-[]` for
assembling a proof from the two halves of a binary cover. `⊩-ext` shows two subobjects
are equal when they are forced by the same elements, so lattice laws (`∃⊣^*`, Frobenius,
Beck–Chevalley, distributivity) can be proved by forcing.

### Derived notions used in the reals

- **Falsity** is `IsInitial Γ`. Negation of a statement P at stage Γ is "P at a later
  stage Δ implies Δ is initial". Descent: `initial-local`, `initial-glue`.
- **Order**: an ordered field carries `<ₛ : Sub (R × R)`, and `x < y = ⟨ x , y ⟩ ⊩ <ₛ`.
  `x ≤ y` is a record (`mk≤`) saying that `y ∘ g < x ∘ g` only happens at initial stages
  Δ, i.e. `¬ (y < x)` stated by hand; `≤⇔Refute : x ≤ y ⇔ Refute (λ k → y ∘ k < x ∘ k)`
  relates it to the general refutation.
- **Axioms are stated unpacked.** Fields are not written as subobject inequalities but as
  the forcing clause already unfolded, e.g.

  ```agda
  <-cotrans : x < y → ∀ z → Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < z ∘ e₁ c × z ∘ e₂ c < y ∘ e₂ c)
  archimedean : ∀ x → Locally (λ k → Σ[ n ∈ _ ⇒ N ] x ∘ k < ⌜ n ⌝ℕ)
  ```

  "∀" is quantification over the stage Γ and over elements `x : Γ ⇒ R`. "∃" is
  `Locally (λ k → Σ[ w ∈ _ ⇒ X ] P k w)`: on some cover, a witness at stage k. This form is
  used by `archimedean`, `#⇒invertible`, the completeness fields, the cut fields
  `inhabitedL/U` and `roundedL/U`, and `Dense`, `Dense⁺`, `Dense⁺⁺`. "∨" (`<-cotrans`,
  `#-cotrans`, `located`) stays a `BinaryCover`: the two halves carry different
  properties, and a binary cover is the case split consumers want. So the algebra, number-object and specification modules use the
  formulas `∨ₛ`, `∃ₛ` only where a *predicate* must be an object: the cuts `L, U : Sub (Γ × ℚ)` in Dedekind completeness.

## 3. What a proof looks like

A typical step: "x < y, so pick a rational q between them; then …".

```agda
go (density isRationals F arch x<y)
  where
  go : Dense isRationals F x y → …
  go (c , q , l , u) = …   -- l : x ∘ cover c < ⌜ q ⌝, u : ⌜ q ⌝ < y ∘ cover c
```

The result lives on the cover `Γ′ c`, so everything else must be restricted to it
(`<-stable (cover c)`, `x ∘ cover c`), and the conclusion must be brought back down with
`⊩-local c` (for a forcing statement) or `initial-local c` (for a contradiction). Two
nested steps use `c ⊙ d`. A case split on `<-cotrans` gives a `BinaryCover`, closed with
`⊩-glue` (`glue⟨⟩` for a pair) or `initial-glue`.

The same step through the `Locally` modality (`Categories.Internal.Local`), from
`rL→` in `Categories/Object/Reals/Properties/Cauchy.agda`: unpack a cut witness, pick a rational, and the covers compose
themselves:

```agda
rL→ g q p = L-elim g q p >>=ᴸ step
  where
  step : ∀ {D} (k : D ⇒ Δ) → LAt g q k → Locally (λ j → RL g q (k ∘ j))
  step k (n , w) = mapᴸ (fin k n) (density isRationals F arch (shiftR F w))
```

`Locally P` holds P on some cover; P is indexed by the restriction map k into Γ, so
`cover (c ⊙ d) = cover c ∘ cover d` makes `_>>=ᴸ_` need no equations.

A case split (∨, cotransitivity) gives a `BinaryCover` and evidence on each piece. To
continue with one `Locally P` on the whole stage, `glueᴸ` takes the two local results
and a proof that P `Glues` over coproducts of stages, P k₁ → P k₂ → P [ k₁ , k₂ ]; the
combined cover is `glue-cover`, [ e₁ ∘ c₁ , e₂ ∘ c₂ ], a regular epi because coproducts
of regular epis are (`RegularEpi-+₁`). This is the single-cover form of the covering
families of sheaf semantics (Mac Lane–Moerdijk VI.7; Elephant D1.6): in an extensive
category a finite family {Γᵢ → Γ} is one cover ∐ Γᵢ → Γ, and `Glues` is P being a
sheaf for the coproduct part. Forcing glues by `⊩-[]`; refutations, hence ≤ and
`Within`, glue by `refute-+` (`≤-split`, `within-split`), which splits any later stage
along the injections (`split-+`, extensivity). A result is
brought down with `runᴸ` and a `Descends` proof: `⊩-descends`, `⊩⟨⟩-descends`,
`initial-descends`, `Locally-descends`, `Refute-descends`.

Turning a formula-as-subobject into something usable means going through the forcing
clauses with `Equivalence.to`/`from`, e.g. for a cut `L = ∃ₛ π₁ (⟨…⟩ ^* <ₛ)`:

```agda
to (⊩-∃ π₁ {φL}) p   -- : Σ c b (π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ cover c × b ⊩ φL)
to (⊩-^* _ {<ₛ}) bφ  -- : ⟨…⟩ ∘ b ⊩ <ₛ, then ⟨⟩∘ to get an actual _<_
```

## 4. Are they ergonomic?

**Partly.** The *semantics* is the right one and the *statements* read well; the *proofs*
carry a lot of plumbing. Rough measure: the proofs in `src/Categories/Object/Reals/Properties/` (about
2100 lines) contain ~210 uses of `assoc`, 18 of `⟨⟩∘`, 64 typed `go` helpers to
destructure cover-Σs, and 17 explicit `{φ = …}` annotations. Only 3 mention `∃ₛ`/`∨ₛ`
directly.

What works well:

- **Statements look like the maths.** Unpacked axioms (`<-cotrans`, `archimedean`,
  `density`) read as "locally, …" and are pleasant to apply: pattern-match the Σ.
- **One idea, no Ω.** Everything is a mono and a factorisation, so the logic runs in any
  regular extensive category, and the same proofs specialise to Setoids and to sheaves.
- **The ⇔ clauses are complete.** Every connective has an iff, so there is never a need
  to reason about images or pullbacks directly once the clause exists.

Where it hurts:

1. **Restriction is manual.** Terms are morphisms, so "substitution" is composition, and
   every restriction needs an equation: `(x ∘ ⟨ a , n ⟩) ∘ k ≈ x ∘ ⟨ a ∘ k , n ∘ k ⟩`,
   `(⌜q⌝ + ε n) ∘ k ≈ ⌜ q ∘ k ⌝ + ε (n ∘ k)`, and so on (`rx`, `r+`, `rq+` in Cauchy.agda).
   This is the bulk of the `assoc`/`⟨⟩∘`/`∘-+` traffic. In type theory it would be
   definitional.
2. **Cover bookkeeping is manual.** Each ∃ or ∨ produces a cover; chaining them needs
   `⊙`, restriction of every earlier hypothesis, and `⊩-local`/`initial-local` at the end.
   This is a monad (the "locally" modality) that we thread by hand, with ad-hoc
   Σ-types for each shape (`Dense`, `Dense⁺⁺`, `Lw`, `Uw`).
3. **Implicit arguments do not infer.** `x < y` is `⟨ x , y ⟩ ⊩ <ₛ`, and `⟨_,_⟩` is not
   injective, so Agda cannot recover x, y (or φ, a) from a goal. Unannotated terms are
   slow or run out of heap (see Performance.md), hence `{x = …} {y = …}`, `{φ = …}`, and
   typed `where go` helpers instead of `let`.
4. **Building predicates is de Bruijn-style.** A formula on `(Γ × ℚ) × N` is written with
   `π₁ ∘ π₁`, `π₂ ∘ π₁`, `π₂`, then each needs a hand-written forcing lemma (`φL-⇔`) to
   bring it back to readable form.
5. **Negation and ≤ are encoded.** Falsity as `IsInitial`, `≤` as a refutation record;
   fine, but every contradiction ends in `initial-local` bookkeeping.

### Improvements made

- **Consolidation.** The cover algebra lives in `Categories.Internal.Cover` (`idᶜ`, `_⊙_`,
  `_⊙ᵇ_`, `swapᵇ`, `pullback-cover`, `descend`, `cover-epi`); the gluing lemmas
  (`⊩-glue`, `glue⟨⟩`, `⊩-later`, `⊩-local⟨⟩`, `initial-local`, `initial-glue`) are
  defined once, in `Categories.Internal.Local`, instead of six private copies.
- **The `Locally` modality** (pain point 2). A record `Locally P` with fields `cov` and
  `val`, constructor `c ▸ x`, and `pureᴸ`, `mapᴸ`, `_>>=ᴸ_`, `joinᴸ`, `restrictᴸ` (for
  `Stable` P). It is a record, not a Σ alias, so P is inferred from its type. It is
  eliminated, like propositional truncation (HoTT book §3.7), only into statements that
  descend along covers (`Descends P S`), with `runᴸ`/`recᴸ`; `unpackᴸ` gives the Σ form
  the axioms use. `⊩-∃-elim` and `⊩-∃-introᴸ` state the ∃ clause through it, and
  `density` (Density.agda) returns `Dense x y = Locally (Btw x y)`. Compare the modalities of HoTT §7.7
  and Rijke–Shulman–Spitters, *Modalities in HoTT*.
- **`Stable P`** (pain point 1, in part): P is preserved by restriction along any k,
  given up to ≈. `⊩-Stable` and `⊩⟨⟩-Stable` are the instances for forcing.
- **Negation as refutation** (pain point 5). `Refute P`: P holds only at initial stages,
  with `absurdᴿ`, `refute-later`, `refute-Locally` and `refute-local`. `⊩-¬` (in Logic)
  proves `a ⊩ ¬ₛ φ ⇔ Refute (λ k → a ∘ k ⊩ φ)`, as in Shulman's *Stack semantics* §7.

- **Terms as syntax** (pain point 1). `Categories.Internal.Term` has a type `Tm Δ X` of
  terms over a stage (generalised elements `‵ m`, constants `‵! c`, morphism application
  `f ⊚ t`, pairs `‵⟨ s , t ⟩`), with interpretation `⟦_⟧`, restriction `t [ k ]`, and one
  substitution lemma `⟦⟧-∘ : ⟦ t ⟧ ∘ k ≈ ⟦ t [ k ] ⟧` (and `[]-∘`). CommutativeRing has the
  ring formers `_‵+_ _‵·_ _‵-_ ‵-_ ‵0 ‵1`, which interpret definitionally as `_+_` and so
  on; OrderedField re-exports Term and adds `<-restrict s t k : ⟦ s ⟧ < ⟦ t ⟧ →
  ⟦ s [ k ] ⟧ < ⟦ t [ k ] ⟧`. A leaf restricts to `m ⊚ ‵ k`, so composites come out
  right-nested (`g ∘ k ∘ j`), matching covers and `Locally`; the `⟨⟩-cong₂ assoc …`
  re-association steps disappear.

Pilot: the cut proofs of `Categories/Object/Reals/Properties/Cauchy.agda` (`L-elim`, `U-elim`, `rL→`, `rL←`, `rU→`, `rU←`,
`disj`) use `Locally` now. The ad hoc `Lw`/`Uw` Σ types became stage families
`LAt`/`UAt`, and the manual `c ⊙ d` and nested `⊩-glue` calls are gone. The module is 11
lines shorter and typechecks in the same time and memory (14.7 s, 1.6 GB cold). (Since
then the `Dense*` types and the axioms have moved to `Locally` too; see §2.)

Term pilot: Cauchy.agda's bespoke restriction lemmas `rx`, `r+`, `r-`, `rq+` are gone;
each restriction is one `⟦⟧-∘` or `F.<-restrict` on the term written out (`x ⊚ ‵⟨ g ⊚ ‵ k ,
‵ n ⟩ F.‵+ ‵ε (‵ n)`). Uses of `assoc` drop from 66 to 48, `⟨⟩-cong₂` from 23 to 15, and
two `⊩-resp-≈ (⟨⟩-cong₂ assoc assoc)` wrappers go. The module is 8 lines shorter, same
time and memory (15.2 s, 1.55 GB cold). Call sites are not much shorter: the term must
be written out, since `⟨_,_⟩` is not injective and Agda cannot recover it from a goal.

- **Formulas as syntax** (pain point 4). `Categories.Internal.Formula` covers the coherent
  fragment. A context `Γ : Ctx` is a list of objects. Terms `Tmᶠ Γ X = Term (Γ ∋_)` have
  typed de Bruijn variables (`v₀ v₁ v₂`), and a formula `Fm Γ` is built from `t ∈ᶠ R`,
  `s ≐ t`, `⊤ᶠ ⊥ᶠ ∧ᶠ ∨ᶠ` and `∃ᶠ`. A formula has two readings:
  - `⟦ φ ⟧ᶠ : Sub ⟦ Γ ⟧ᶜ`, a subobject built from `^*`, `∧ₛ`, `∨ₛ` and `∃ₛ`;
  - `ρ ⊨ φ`, an Agda type for an environment ρ of generalised elements. It is `×` for ∧, a
    binary cover for ∨ and `Locally Σ` for ∃.

  One theorem relates them for every formula: `sound φ ρ : ⟦ ρ ⟧ᵉ ⊩ ⟦ φ ⟧ᶠ ⇔ ρ ⊨ φ`.
  `⊨` computes, so an atom at a concrete environment is the forcing statement as one
  would write it, such as `⌜ q ⌝ + ε n < x ∘ ⟨ g , n ⟩`, with no equations. Every formula
  is stable and local (`⊨-stable`, `⊨-local`). Contexts are arranged so that `∙ ▹ A ▹ B`
  is `A × B`, and the environment `((_ , a) , b)` is `⟨ a , b ⟩`, definitionally.
- **do-notation for `Locally`.** `open Locally-do` gives a bind that hands the stage and
  the value over together, so `do (k , n , w) ← L-elim g q p ; …` reads like eliminating
  an existential.

Formula pilot: in Cauchy.agda the cuts are formulas,
`Lᶠ = ∃ᶠ N (‵⌜ v₁ ⌝F ‵+ ‵ε v₀ ‵< x ⊚ ‵⟨ v₂ , v₀ ⟩)` (and dually `Uᶠ`), with `L = ⟦ Lᶠ ⟧ᶠ`.
`L-elim` is `to (sound Lᶠ ((_ , g) , q))` and `L-intro` is `from (sound …)` with
`⊨-∃-intro`. Its result type, `Locally (LAt g q)`, matches definitionally. The
hand-written `φL`, `φU`, `φL-⇔`, `φU-⇔` and the component lemmas (`eqx`, `eqq`, `pg`, `pq`,
`p₁`) are gone. `disj` is written in `do` style. The module is 46 lines shorter (626 to
580) and faster, at 11.8 s and 1.48 GB against 15.2 s and 1.55 GB. `Formula.agda` itself
was about 300 lines then; with the Heyting fragment and named variables it is about 560.

What did not get easier:
- Variables are de Bruijn (`v₂` for g, `v₀` for n). Named binders would need automatic
  weakening, which the usual trick does with instance arguments.
- `pureᴸ` needs the value at stage `id`. So `do` blocks are clean when the conclusion does
  not depend on the stage (initiality, as in `disj`), and need an `identityʳ` step otherwise.

- **The Heyting fragment.** Given `H : HeytingSubobjects`, a formula `Fmᴴ H Γ` may also
  use `⇒ᶠ`, `¬ᶠ` and `∀ᶠ`. `Formula` is indexed by its fragment (`coherent`, or `heyting H`),
  and the index carries H, so `⟦_⟧ᶠ`, `_⊨_` and `sound` are the same functions for both
  fragments and take no extra argument. `Fm = Formula coherent`, so coherent users are
  unaffected. ⊨ reads ⇒ and ∀ as Agda functions over later stages (Kripke):
  - `ρ ⊨ φ ⇒ᶠ ψ = ∀ k → ρ ∘ᵉ k ⊨ φ → ρ ∘ᵉ k ⊨ ψ`;
  - `ρ ⊨ ∀ᶠ X φ = ∀ k b → (ρ ∘ᵉ k , b) ⊨ φ`.

  `⊨-⇒-now` and `⊨-∀-now` use them at the current stage. `⊨-resp` moves a reading along
  componentwise-equal environments (`≈ᵉ`, with `∘ᵉ-identity` and `∘ᵉ-assoc`).

Heyting pilot: in Dedekind/Cut.agda the six cut axioms are one formula in the context
`c : PQ × PQ`:

```agda
Cutᶠ = ∃ᶠ Qᶜ Lᶠ ∧ᶠ ∃ᶠ Qᶜ Uᶠ
    ∧ᶠ ∀ᶠ Qᶜ ((Lᶠ ⇒ᶠ ExLᶠ) ∧ᶠ (ExLᶠ ⇒ᶠ Lᶠ))
    ∧ᶠ ∀ᶠ Qᶜ ((Uᶠ ⇒ᶠ ExUᶠ) ∧ᶠ (ExUᶠ ⇒ᶠ Uᶠ))
    ∧ᶠ ∀ᶠ Qᶜ (¬ᶠ (Lᶠ ∧ᶠ Uᶠ))
    ∧ᶠ ∀ᶠ Qᶜ (∀ᶠ Qᶜ (v₁ ‵< v₀ ⇒ᶠ LUᶠ))
```

Here `Lᶠ = v₀ ∈L v₁` and `ExLᶠ = ∃ᶠ Qᶜ (v₁ ‵< v₀ ∧ᶠ v₀ ∈L v₂)`. `Cutₛ` is `⟦ Cutᶠ ⟧ᶠ`, and
`cut-⇔` composes `sound Cutᶠ` with a bridge from ⊨ to `IsCut`. One generic helper (`iff`)
handles both roundedness axioms. The hand-built subobjects (`Mem`, `Lt`, `L₁ … r<q`, `ExL`,
`T₂ … T₅`), their point lemmas (`pL₁ … pExU`, `⇨-at₁/₂`, `⊩-∀ℚ`, `⊩-∃ℚ`, `⇨-now`) and the
`re-*` rewiring helpers are gone. The module went from 504 to 295 lines, and checking it
from 14.5 s to 7.2 s (0.88 GB).

Two Agda snags, each with a local workaround:
- Agda inserts an implicit lambda when a term is checked against a reading that starts
  with `∀ {Δ′}`. So `proj₁ (h g q)` and `mk⇔ (λ h g q → …)` fail with "cannot instantiate
  the metavariable". The workaround is to destructure with `let (a , b) = h g q`, or to
  give the two directions of `mk⇔` signatures in a `where`.
- `_≈ᵉ_` is defined by projections, not by pattern matching on pairs, so that it reduces
  on environments still containing metavariables.

- **Named contexts with hypotheses.** `⟪ φ ⟫` (Formula) is the object of environments
  satisfying φ, the domain of `⟦ φ ⟧ᶠ`. A map `k` into it is a named context with a
  hypothesis:
  - each variable is the term at `ρ⟪ φ ⟫ ∘ᵉ k`, which computes to a map composed with k;
  - `⟪⟫-holds φ k` gives φ there, read through `⊨`;
  - `⟪⟫-intro φ ρ p` maps a satisfying environment in, and `⟪⟫-β` says each variable
    restricts along it to its value in ρ.

  Pilot: Locate's walk runs over `A = ⟪ a₀ ∈ L ∧ σ < δ ⟫` in the context (γ, δ, σ, a₀),
  and its induction formula `PGᶠ ∨ᶠ PMᶠ` is in the context (k : A) (n : N). The
  hand-built `Hyp`/`Pₛ` subobjects, the `π₁ ∘ π₁` projections and the ten `⟨⟩∘`/`project`
  equations (`eq₁`, `eq₂`, `eqG`, `eqM`, `eL`, `eS`, `on`, …) are gone; `P-elim` is
  `to (sound Pᶠ ρ)`. The module is 49 lines shorter and checks in 6.5 s (0.88 GB). Product
  keeps one `Q⁴` witness with named projections: four `∃` binders would put four nested
  covers in `Mul-elim`.

- **Shared atoms.** `Categories.Object.Reals.Specification` provides the term formers `‵⌜_⌝` (ℚ ⇒ F),
  `‵⌜_⌝ℕ` and `‵1/[1+_]` beside `⌜_⌝`, `⌜_⌝ℕ` and `1/[1+_]`; each interprets
  definitionally as its map. Cauchy's `‵ε` and `‵⌜_⌝F` are short names for them.

- **Named variables, without instance arguments.** `∃ᶠ[ x ∶ X ] φ`, `∀ᶠ[ x ∶ X ] φ`
  and `Λᶠ[ x ∶ X ] φ` take the body as an Agda function of the bound variable.
  - The variable is numbered from the outside of the context (a de Bruijn level), so it
    keeps its number under further binders. It is one term, `Var n = ∀ {Δ} → Tmᶠ Δ …`,
    valid in every larger context.
  - At each use, unification finds Δ from the expected type, and the variable's type
    computes to the bound one. Nothing has to search for a weakening, so no instances are
    needed.
  - A named formula elaborates to the de Bruijn one definitionally: `q` under `Λᶠ[ c ]`
    and `∀ᶠ[ q ]` is `v₀`. So named and numbered pieces mix freely in proofs.
  - `var n` names a fixed level directly; the Cut proofs use this for their open pieces.
  - The limit is that it needs a concrete context. Over an abstract Ξ, `len Ξ` is stuck,
    so generic helpers (`_∈L_`) take terms instead.

  Dedekind cuts now read:
  ```agda
  Cutᶠ = Λᶠ[ c ∶ PP ]
       (∃ᶠ[ q ∶ Qᶜ ] q ∈L c)
    ∧ᶠ (∃ᶠ[ r ∶ Qᶜ ] r ∈U c)
    ∧ᶠ (∀ᶠ[ q ∶ Qᶜ ] (q ∈L c ⇔ᶠ (∃ᶠ[ r ∶ Qᶜ ] q ‵< r ∧ᶠ r ∈L c)))
    ∧ᶠ (∀ᶠ[ r ∶ Qᶜ ] (r ∈U c ⇔ᶠ (∃ᶠ[ q ∶ Qᶜ ] q ‵< r ∧ᶠ q ∈U c)))
    ∧ᶠ (∀ᶠ[ q ∶ Qᶜ ] ¬ᶠ (q ∈L c ∧ᶠ q ∈U c))
    ∧ᶠ (∀ᶠ[ q ∶ Qᶜ ] ∀ᶠ[ r ∶ Qᶜ ] (q ‵< r ⇒ᶠ q ∈L c ∨ᶠ r ∈U c))
  ```
  Checking the module takes the same time as the de Bruijn version (4.0 s against 3.97 s
  with dependencies cached). A quantifier's body extends as far right as it can, so each
  conjunct needs its own parentheses.

- **Rollout to the Dedekind modules.** The hand-built subobjects (pullbacks, `∧ₛ` and
  `∃ₛ π₁`, with their intro/elim proofs) are now formulas:

  | module  | formula | net lines |
  |---------|---------|----------------------|
  | Order   | `<ᶠ = ∃ᶠ[ q ∶ Qᶜ ] q ∈U ι ⊚ x ∧ᶠ q ∈L ι ⊚ y` | −21 (Cut −20 more) |
  | Sum     | `∃ᶠ[ r ∶ Qᶜ ] ‵⟨ γ , r ⟩ ∈ᶠ φ ∧ᶠ ‵⟨ γ , q ℚ.‵- r ⟩ ∈ᶠ ψ` | −25 |
  | Witness | `∃ᶠ[ u ∶ Qᶜ ] ‵⟨ γ , u ⟩ ∈ᶠ φ ∧ᶠ ‵⟨ q , u ⟩ ∈ᶠ ρ` | −16 |
  | Locate  | `∃ᶠ[ a ∶ Qᶜ ] ‵⟨ γ , a ⟩ ∈ᶠ L ∧ᶠ ‵⟨ γ , a ℚ.‵+ d ⟩ ∈ᶠ U` | −24 |
  | Product | `∃ᶠ[ w ∶ Q⁴ ]` box ∧ four corners | −37 |

  - The atom `s ‵< t` now lives in `IsOrderedField`, shared by Cut, Order and Cauchy.
  - Each public interface (`Sumₛ`, `Sum-intro`, `Sum-elim`, …) is unchanged and still
    opaque. Intro is `from (sound φ ((tt , g) , q)) (pureᴸ …)`, with `identityʳ` fixes
    for the stage `id`. Elim is a one-line `let (c ▸ …) = to (sound φ …) h`, with no
    proof at all, because the reading at `cover c` is the wanted type definitionally.
  - Product binds one variable of type `Q⁴` instead of four of type `Qᶜ`. One `∃` gives
    one cover, so elim stays definitional. Four nested `∃`s would give four covers and
    associativity proofs at every use. Its comparison (`<` for the lower cut, `>` for the
    upper) is a parameter on terms, `relᵗ`, with `rel-sound` linking it to the morphism
    version; both instances prove `rel-sound` by `refl`.
  - Times are unchanged or better (Sum 8.4 s, Locate 8.0 s, Witness 4.0 s, Product 5.2 s
    standalone).
  - Left as they are: `Locₛ` in Witness and the `ρ⁻` relations, which live over `Γ × (ℚ × ℚ)`
    and `ℚ × ℚ` rather than a snoc context, and `Negₛ`, a single pullback.
  - Gotchas:
    - A `with` on `to (sound …) h` exhausted the 2 GB heap in Sum, but a `let` with a
      pattern is fast.
    - Fixed-level variables need one signature each (`x : Var 0`, `y : Var 1`); writing
      `x y : Var 0` gives a "2 != 1" error far from the cause.
    - A variable name can clash with an exported name (`δ` in Logic).
    - **Keep big formula readings opaque.** After 4c, `Cutₛ = ⟦ Cutᶠ ⟧ᶠ` was transparent,
      and `ℝᴰ = domₛ Cutₛ` let conversion checks unfold the whole Heyting reading.
      Addition grew from 30 s to 76 s and Negation from 18 s to 60 s. Making `Cutₛ` opaque,
      with only `cut-⇔` unfolding it, brings them to 22 s and 14 s.
    - **Specialise after the formula, not before.** In `MaxDedekind`, taking the value of
      the max cut at x = π₁, y = π₂ and then applying `value-max π₁ π₂ k v cv` took
      4:42 (and 17 min under profiling). The same application at variables x, y takes no
      time. The cut `Lmax x y = Witₛ (Lₓ x ∨ₛ Lₓ y) <ₛ` is an eta record, and at π₁, π₂ the
      check unfolded it. The fix is to prove `max-at x y : Locally (Σ v. IsMaxOf …)` for
      variables x, y, and then instantiate at π₁, π₂, where only the small `IsMaxOf` type
      is compared. 14 s. An opaque `Lmax`/`Umax` (with an `unfolding` block for the cut
      lemmas) was worse: it exhausted the 2 GB heap.

- **Analysis by induction on N.** Two patterns recur.
  - *Search by walking.* "Some grid point has |f| small" is not a subobject one can
    search, but the disjunction "found one so far ∨ the current value is still negative"
    is. `IVT.walk` proves it at every n by `N-ind-⊩`, splitting each step by
    cotransitivity of <; at the end, "still negative" contradicts f b > 0 (`⊩-initial`
    via `<-irrefl`). No choice is used, and the found point exists locally.
  - *Inequalities through equations.* `≤` is not a subobject, so `N-ind-⊩` does not apply
    to it directly. With `Max`, x ≤ y iff max x y = y, an equation, i.e. the pullback of
    `Eqₛ`. `Series.≤-ind` proves u ≤ v at every n this way; Bernoulli's inequality and the
    comparison test are instances.

- **Sequences as evaluators** (pain point 1, for sequences). A sequence is a morphism
  `Γ × N ⇒ C`, and its value at stage g, index n is `u ∘ ⟨ g , n ⟩`, which Agda cannot
  compute. So every evaluation step (`pullʳ`, `project₁/₂`, `⟨⟩∘`, `∘-·`, `pow-at`) is
  cited by hand, usually in a `U-at`/`V-at` helper per proof. `Categories.Object.Reals.Analysis.Seq` makes
  evaluation Agda function application:
  ```agda
  record Seq (Γ : Obj) : Set _ where
    field
      mor  : Γ ×ᶜ N ⇒ C
      at   : ∀ {Δ} → Δ ⇒ Γ → Δ ⇒ N → Δ ⇒ C
      spec : ∀ {Δ} (g : Δ ⇒ Γ) (n : Δ ⇒ N) → mor ∘ ⟨ g , n ⟩ ≈ at g n
  ```
  - Combinators (`⌜_⌝ +ˢ ·ˢ -ˢ ∣_∣ˢ maxˢ constˢ idxˢ _^ˢ powˢ psumˢ`) have a
    β-reducing `at` and a one- or two-line `spec`. Their `mor` is the morphism-level term
    by definition (`⌜ f ⌝ .mor = f`, `psumˢ s .mor = psum (s .mor)`), so existing lemmas
    apply to `s .mor` with no adapter. Naturality (`at-∘`) and congruence (`at-cong`) are
    derived once from `spec`.
  - `≈-indˢ` and `≤-indˢ` state base and step at `.at g n`, so the goals Agda shows are
    the mathematics (`term ∘ ⟨ x ∘ g , suc m ⟩ ≈ ifact ∘ suc m · (x ∘ g) ^ suc m`).
    `ev` reads a Seq-form equation `u ≈ˢ v` back at the morphism level. `_≈ˢ_` and `_≤ˢ_`
    are records (field `pt`), so `u` and `v` are inferable; Seq-form lemmas are written
    `foo .pt g n = …`.
  - `Tm A B X` is the same for families over `((A × B) × N)`, with the components as
    separate arguments: `var₁ var₂ var₃`, `_∘ᵗ_`, `_∸ᵗ_`, `_·ᵗ_`, `_^ᵗ_`, `sub`
    (substitute components), `ptermᵗ`, `psumᵗ`, `psumᵗ-cong`, and `bind` back to `Seq`.
    A function defined by such a term has its `-at` lemma as its `specᵗ`.

  Trials (branches `dev/seq-trial`, `dev/seq2-trial`), lines per proof including helpers:

  | proof | original | Seq |
  |---|---|---|
  | `term-pow` (Binom) | 19 | 11 (−42%) |
  | `cs-bound` (Elementary) | 28 | 19 (−32%) |
  | `T-at`/`T₂-at` cluster (RecentreTriangle) | 21 | 13 (−38%) |
  | `At-κ` (Elementary) | 7 | 6 (−14%) |
  | `y-eq` in `geo-sum` (Elementary) | 7 | 10 (+43%) |

  It pays off for inductions on n over arithmetic summands and for clusters of `-at`
  helpers. It does not shorten point algebra (pushing `∘ d` through hypotheses with
  `∘-1`, `∘-−`, then `solve`) or estimate reasoning, and each library lemma used inside a
  Seq proof needs a Seq-form restatement (as `geo-closedˢ`, `psumˢ-cong`). So it is an
  optional style for new proofs of the first kind, not a rewrite of existing ones.
  Two earlier attempts were dropped: a syntactic term language for real expressions
  (`dev/expr-dsl-trial`; proofs ~18% longer, since one has to predict what the
  interpretation reduces to), and a `Seq` without the `mor` field (`dev/seq-trial`;
  `⌊ ⌜ f ⌝ ⌋` was only provably `f`, so every statement mentioning a morphism paid a
  conversion).

## 5. How to use the four modules

All four are parameterised by `regular : Regular 𝒞` and `extensive : Extensive 𝒞`
(`Induction` also by `pnno`). They are not re-exported by `Categories.Internal`, so a
module opens them itself:

```agda
open import Categories.Internal.Logic regular extensive          -- also re-exports Local, Cover, Lattice, Heyting
open import Categories.Internal.Formula regular extensive        -- needs Logic's Sub/⊩; open it for Fm, ⟦_⟧ᶠ, _⊨_, sound
open import Categories.Internal.Induction regular extensive pnno using (N-ind-⊩; N-ind-⊩₀; N-ind-⊨)
```

`Local` is already included by `Logic` (`open import Categories.Internal.Local …` is only
needed for `using` lists or `Locally-do`). Heyting structure (`∀`, `⇨`, `¬`) is a
separate parameter `H : HeytingSubobjects`; without it only the coherent fragment is
available.

### 5.0 Which one to open

Open **`Logic`** and nothing else, unless you need one of the two cases below. It is the
entry point: 81 of the library's modules open `Logic regular extensive` (111 import it in
total), 18 open `Formula` (29 import it in total, including qualified `import … as Formula`),
and 8 import `Induction`. One `open import` gives you:

| Comes with `Logic` | What it contains |
|---|---|
| forcing | `_⊩_`, `⊩-resp-≈`, `⊩-stable`, `⊩-≤`, `⊩-≅`, `⊩-witness-unique`, `⊩-local` |
| connective clauses | `⊩-^*`, `⊩-⊤`, `⊩-∧`, `⊩-⊥`, `⊩-∨`, `⊩-∃`, `⊩-ext`, and with `H`: `⊩-⇨`, `⊩-∀` |
| covers | `Cover`, `BinaryCover`, `idᶜ`, `_⊙_`, `_⊙ᵇ_`, `swapᵇ`, `pullback-cover`, `descend` |
| locality | `Locally` with `pureᴸ mapᴸ _>>=ᴸ_ restrictᴸ joinᴸ zipᴸ bothᴸ`, `Descends` with `runᴸ recᴸ`, `Refute`, `glue⟨⟩`, `⊩-glue`, `Stable` |
| defined in `Logic` itself | equality (`⊩-Eq`), the clause for `¬`, `⊩-⁂` (reindexing along `k ⁂ id` at a pair) |

(The authoritative list is the header comment of
`agda-internal-logic/src/Categories/Internal/Logic.agda`; this table is a summary of it.)

Open the others only when you need them:

- **`Formula`** when you define a predicate with several quantifiers or `∨` as syntax
  (5.3). It needs `Logic`'s `Sub` and `⊩`, so open both.
- **`Induction`** when you induct on `N`. It takes the extra argument `pnno`, which is why
  it is not folded into `Logic`.
- A `using` list on `Logic` is fine for a module that needs a handful of names, but for
  most modules the whole of `Logic` is what is wanted.

### 5.1 `Logic`: forcing and the connective clauses

Use it when a statement is a subobject `φ : Sub X` and you must prove or use `a ⊩ φ`.

- Go **into** a connective with `from (⊩-∧ …)`, `⊩-∨₁/₂`, `⊩-∃-intro`; go **out** with
  `to (⊩-∨ {a = …} {φ} {ψ}) p`, which gives `(c , l , r)`, a `BinaryCover` and evidence on
  each half. `to`/`from` come from `open Equivalence using (to; from)`.
- Pass `{a = …} {φ = …}` explicitly: `⟨_,_⟩` is not injective, so they do not infer.
- Equality: `⊩-Eq : ⟨ a , b ⟩ ⊩ Eqₛ X ⇔ a ≈ b`. Negation (with `H`): `⊩-¬ H`.
- Move along a cover with `⊩-local c`; restrict with `⊩-stable g`; transport along `≈`
  with `⊩-resp-≈ {φ = φ}`.

Use this layer directly only for a one-off subobject (a pullback `f ^* φ`). If the
predicate has quantifiers or ∨, write a formula (5.3).

### 5.2 `Local`: covers as a monad

Use it whenever a proof produces a cover (∃, ∨, `density`, `archimedean`) and you must
carry on under it.

- `Locally P` = P holds on some cover; `P : ∀ {Δ} → Δ ⇒ Γ → Set` is indexed by the
  restriction map. Build with `pureᴸ`, `c ▸ x`; combine with `mapᴸ`, `_>>=ᴸ_`, `zipᴸ`,
  `bothᴸ`, `joinᴸ`; restrict with `restrictᴸ` (needs `Stable P`).
- `open Locally-do` for `do (k , n , w) ← …` blocks.
- **Exit** a `Locally` only into something that descends: `runᴸ (⊩-descends …) m`,
  `initial-descends`, `Refute-descends`, `Locally-descends`; or `unpackᴸ` for the Σ form.
- Case splits: `glueᴸ` with a `Glues P` proof over a `BinaryCover`. For forcing use
  `⊩-glue`/`glue⟨⟩`, for contradictions `initial-glue`, for ≤ `refute-+`.
- Negation: `Refute P`, with `absurdᴿ`, `refute-later`, `refute-local`, `refute-Locally`.
- Write a new property `P` with a `Stable` proof first; most of the library's families
  (`LAt`, `Btw`, …) need one.

### 5.3 `Formula`: writing predicates as syntax

Use it to *define* a predicate with ∃, ∨, ∧, ∀, ⇒, ¬ over several variables, instead of
building pullbacks by hand.

1. **Context.** `∙ ▹ A ▹ B` is the context of two variables; environments `((tt , a) , b)`
   are `⟨ a , b ⟩` definitionally.
2. **Formula.** In the coherent fragment `Fm Γ`: `∃ᶠ[ q ∶ Qᶜ ] …`, `∧ᶠ`, `∨ᶠ`, atoms
   `t ∈ᶠ S` and `s ≐ t`, with terms such as `x ⊚ ‵⟨ v₂ , v₀ ⟩`. With `H`, `Fmᴴ H Γ` also
   has `⇒ᶠ`, `⇔ᶠ`, `¬ᶠ`, `∀ᶠ[ … ]`. Open the context with `Λᶠ[ c ∶ X ]` and name
   variables with `var n` (`x : Var 0`, `y : Var 1`, one signature each).
3. **Subobject.** `S = ⟦ φ ⟧ᶠ`. Make it `opaque` if the formula is large (see the
   performance notes in §4); expose it only through a `S-⇔` lemma built from `sound`.
4. **Use.** `sound φ ρ : ⟦ ρ ⟧ᵉ ⊩ ⟦ φ ⟧ᶠ ⇔ ρ ⊨ φ`. `to (sound φ ρ) p` eliminates,
   `from (sound φ ρ) q` introduces. `ρ ⊨ φ` computes to plain Agda types (Σ, ×,
   functions, `Locally`), so after `to` you pattern-match with `let (c ▸ …) = …`
   (not `with`: it is slow). Helpers: `⊨-∃-intro`, `⊨-⇒-now`, `⊨-∀-now`, `⊨-stable`,
   `⊨-local`, `⊨-resp`.
5. **Hypotheses.** `⟪ φ ⟫` is the object of environments satisfying φ; a map `k` into it
   is a named context carrying the hypothesis (`⟪⟫-holds`, `⟪⟫-intro`, `⟪⟫-β`).

### 5.4 `Induction`: induction on N

- `N-ind-⊩ φ hz hs a n` for `φ : Sub (A × N)`: `hz a : ⟨ a , zero ⟩ ⊩ φ`, and
  `hs a n : ⟨ a , n ⟩ ⊩ φ → ⟨ a , suc n ⟩ ⊩ φ`, both at every stage. Result is at every `a`, `n`.
- `N-ind-⊩₀` is the same with no parameter.
- `N-ind-⊨ φ hz hs ρ n` for a formula whose last variable is in N: the same, read through
  `⊨`, so base and step are stated as plain Agda types.
- Only subobjects can be inducted on. For `≤` or `Within`, rephrase as an equation or as a
  disjunction first (see the analysis patterns in §4).
- For a "search" use a disjunction "found ∨ not yet" as `φ` and split each step by
  cotransitivity.

### 5.5 A recipe

To define and use a new predicate over the reals: write the formula in `Formula`; set
`S = ⟦ φ ⟧ᶠ` (opaque); get its reading from `sound`; prove consumers in `do` over
`Locally`; leave through `runᴸ`/`⊩-local` once, at the end.

### `do`-notation

`Categories.Internal.Do.Coherent` writes ∃ and ∨ elimination as one `do`-block, with the
goal's formula and environment inferred:

```agda
∨-comm : {ρ : Env Γ Ξ} {φ ψ : Formula fr Ξ} → ρ ⊪ φ ∨ᶠ ψ → ρ ⊪ ψ ∨ᶠ φ
∨-comm d = do
  k , h ← split d
  case h of λ where
    (inj₁ p) → inr p
    (inj₂ q) → inl q
```

Give a type to anything a block binds that does not already have one. Where it helps and where
it does not: [LogicDSL.md](LogicDSL.md) §6. `Categories.Internal.Proof.Named`, in
which lemmas are applied to terms inside `do`-blocks, variables have names and no stages appear,
is described in §§14–17 there.

## 6. Audit: is the machinery used for ℚ and ℝ?

Snapshot of `src/` after closing the six gaps found in the earlier audit. All six are
resolved without changing any public exported type, and every touched module stays well
under the 1 min / 2 GB budget (in fact, every touched module checks faster than before).

**Where it is used as intended.**
- `OrderedField.Relations` exports `#⇔`, so every ordered-field builder (`Rationals`,
  `Rationals/Ordered`, `Dedekind/Inverse`, `Cauchy/Order`, `Universal/Subfield`) eliminates
  apartness through `#⇔` rather than unpacking `swap ^* <ₛ` and `⊩-∨`.
- `Integers` defines `<ₛ`, `≤ₛ′`, and `#ₛ` as formulas (`<ᶠ`, `≤ᶠ`, `#ᶠ`), with `<-diff`,
  `≤-diff`, `#-intro`, `#-elim`, `#-inl`, and `#-inr` going through `sound`, `⊨-∨₁`, and
  `⊨-∨₂`. `Rationals` defines `<ₛ` as `<ᶠ = (cross ⊚ ‵⟨ v₁ , v₀ ⟩) ∈ᶠ ℤ.<ₛ`, proves
  `<-cross` and `<?-correct` via `sound`, simplifies `#-split` via `QR.#⇔`, and proves
  `≟-split′` via the disjunction formula `(v₁ ≐ v₀) ∨ᶠ (‵⟨ v₁ , v₀ ⟩ ∈ᶠ QR.#ₛ)`.
  `Rationals/Ordered` defines `<ₛᴿ` as `‵⟨ f ⊚ v₁ , f ⊚ v₀ ⟩ ∈ᶠ S.<ₛ` (keeping
  `toConcrete` and `isOrderedField` `opaque`) and simplifies `#-up` via `Rel.#⇔`.
- `Dedekind/Order` proves `<-cotrans` via a `∨ᶠ` formula and `⊨-local`, removing the
  hand-built `φ₁`, `φ₂`, `into`, `outof`, and `⊩-∨` boilerplate.
- `Properties/Cauchy` proves `loc` (the Dedekind located axiom) via a `∨ᶠ` formula and
  `⊨-local`, removing the hand-built `φ₁`, `φ₂`, `into`, `outof`, `⊩-local′`, `⊩-[]`,
  and `⊩-∨₁/₂` calls.
- `Cauchy/Order` defines `<ℝₛ` as an `opaque` formula (`<ℝᶠ = ∃ᶠ (R ×ᶜ R) (((q ⁂ q) ⊚ v₀ ≐ ‵⟨ v₂ , v₁ ⟩) ∧ᶠ (v₀ ∈ᶠ Ltₛ))`)
  exposed by `<ℝ-⇔`, proves `lt-intro` and `lt-elim` via `<ℝ-⇔`, proves `<ℝ-cotrans` via
  a `∨ᶠ` formula and `⊨-descends`, and simplifies `#⇒sq` via `ℝR.#⇔`.
- `Dedekind/Rational` defines `Lᵠ` and `Uᵠ` as formulas (`‵⟨ v₀ , q ⊚ v₁ ⟩ ∈ᶠ ℚo.<ₛ` and
  `‵⟨ q ⊚ v₁ , v₀ ⟩ ∈ᶠ ℚo.<ₛ`) with `⊩-Lᵠ` and `⊩-Uᵠ` proved directly by `sound`;
  `Dedekind/Inverse` simplifies `#⇒invertibleᴰ` via `Relations.#⇔`;
  `Dedekind/Multiplication` and `Dedekind/CommRing` already consume `Properties/Product`'s
  formula-based cuts (with no remaining `^*`, `∃ₛ`, `∨ₛ`, `⊩-∨`, or `⊩-∃`); `Negₛ` is left
  untouched as a single pullback.
- `Universal/Subfield` simplifies `#ₐ⇔` via `Rel.#⇔`.
- `Analysis/Extreme` proves both `sweep` (via `Walkᶠ`) and `hit` (via `Hitᶠ`) directly
  with `N-ind-⊨`, and `Analysis/Bridge` proves both `climb` and `≈-ind` directly with
  `N-ind-⊨`.

**Measurements (fresh check, `+RTS -M2G -c -s -RTS --safe`).**

| module | lines (before → after) | elapsed s (before → after) | peak MiB (before → after) |
|---|---|---|---|
| `Categories/Object/OrderedField.agda` | 360 → 360 | 12.55 → 12.40 | 1311 → 1288 |
| `Categories/Object/Integers.agda` | 1073 → 1074 | 16.52 → 14.79 | 1227 → 1311 |
| `Categories/Object/Rationals.agda` | 1128 → 1144 | 17.11 → 14.71 | 1259 → 1464 |
| `Categories/Object/Rationals/Ordered.agda` | 284 → 288 | 7.85 → 6.70 | 850 → 660 |
| `Reals/Construction/Dedekind/Order.agda` | 309 → 300 | 13.15 → 12.36 | 986 → 925 |
| `Reals/Properties/Cauchy.agda` | 568 → 559 | 13.54 → 13.13 | 1138 → 1138 |
| `Reals/Construction/Cauchy/Order.agda` | 398 → 393 | 14.47 → 12.45 | 1239 → 1251 |
| `Reals/Construction/Dedekind/Rational.agda` | 207 → 203 | 14.22 → 12.07 | 904 → 760 |
| `Reals/Construction/Dedekind/Inverse.agda` | 270 → 269 | 14.84 → 13.50 | 1289 → 1267 |
| `Reals/Universal/Subfield.agda` | 460 → 458 | 14.50 → 14.37 | 1186 → 1212 |
| `Reals/Analysis/Extreme.agda` | 650 → 622 | 17.06 → 16.00 | 1419 → 1287 |
| `Reals/Analysis/Bridge.agda` | 339 → 326 | 9.04 → 8.64 | 938 → 865 |

(The `Reals/` rows live under `src/Categories/Object/`.)

**Not gaps.**
- `Data/Real/Rational.agda` and `Rational/Represent.agda` are stdlib-ℚ facts (unit fractions,
  estimates on ∣ p - q ∣), with no internal logic to use.
- Integer/ℚ arithmetic proofs are equations between morphisms; Term/`⟦⟧-∘` is the tool
  there, not Formula.
- `Dedekind/Negation`, `Addition`, `Ring`, `Group` use only `Locally` and re-exported
  lemmas, and are small.

No open gaps remain in this audit.

## 7. Where to look

`Categories/Internal` paths are under `agda-internal-logic/src/`.

| Module | Contents |
|---|---|
| `Categories/Internal/Image.agda` | images and covers (regular epis): `RegularEpi-∘`, `IsIso⇒RegularEpi`, `id-RegularEpi`, `cover-lift` |
| `Categories/Internal/Subobject/Base.agda` | `Sub`, `_⊩_`, `⊩-stable`, `Cover`, `BinaryCover`, `⊩-local` |
| `Categories/Internal/Subobject/Lattice.agda` | `⊤ₛ ∧ₛ ⊥ₛ ∨ₛ ^* ∃ₛ` and their clauses; lattice laws; Beck–Chevalley |
| `Categories/Internal/Subobject/Heyting.agda` | `∀ₛ`, `⇨ₛ`, `¬ₛ` (given right adjoints) |
| `Categories/Internal/Cover.agda` | `idᶜ`, `_⊙_`, `_⊙ᵇ_`, `swapᵇ`, `pullback-cover`, `descend`, `cover-epi`, `RegularEpi-+₁`, `glue-cover` |
| `Categories/Internal/Local.agda` | gluing (`⊩-glue`, `glue⟨⟩`, `⊩-later`, `⊩-local⟨⟩`, `initial-local`, `initial-glue`, `split-+`); `Stable`; `Locally` (`Glues`, `glueᴸ`); `Descends`; `Refute` (`refute-+`) |
| `Categories/Internal/Term.agda` | terms `Term V X` with variables `V`; over a stage: `Tm`, `⟦_⟧`, `_[_]`, `⟦⟧-∘`, `[]-∘` |
| `Categories/Internal/Formula.agda` | contexts, `Formula`/`Fm`/`Fmᴴ`, `⟦_⟧ᶠ`, `_⊨_`, `sound`, `⊨-stable`, `⊨-local`, `⊨-resp`, `⊨-∃-intro`, `⊨-⇒-now`, `⊨-∀-now`; comprehension `⟪_⟫`, `ρ⟪_⟫`, `⟪⟫-holds`, `⟪⟫-intro`, `⟪⟫-β` |
| `Categories/Internal/Logic.agda` | re-exports all of the above; `Eqₛ`; `⊩-Eq`; `⊩-¬`; `⊩-⁂` |
| `Categories/Internal/Do/{Base,Regular,Coherent,Heyting,Induction}.agda` | `do`-notation over formulas, one level per amount of structure ([LogicDSL.md](LogicDSL.md) §6) |
| `Categories/Internal/Proof/{Substitution,Syntax,Soundness,Rules}.agda` | proof language for coherent logic, with one soundness theorem ([LogicDSL.md](LogicDSL.md) §§7–13) |
| `Categories/Internal/Proof/Named.agda`, `Named/Core.agda` | front end to it with named variables ([LogicDSL.md](LogicDSL.md) §§14–16) |
| `Categories/Internal/Induction.agda` | induction on subobjects of N (`N-ind-⊩`, `N-ind-⊩₀`) and formulas (`N-ind-⊨`) |
| `Categories/Internal/PowerObject.agda` | power objects `PX`, `∈ₚ`, comprehension; the Heyting structure they give |
| `Categories/Internal/Sequence.agda` | sequence objects `X^N`, effective quotients, `CountableChoice` |
| `Categories/Internal/Instance/Setoids.agda` | the Setoids model: forcing is membership (`⊩⇔∈`), discrete covers, `Setoids-Heyting` |
| `Categories/Internal/NaturalNumbers/{Recursion,Arithmetic}.agda` | parametrised recursion over a PNNO; `add mul pred monus` |
| `Categories/Internal/Tutorial.agda` | checked examples accompanying [Tutorial.md](Tutorial.md) |
| `Categories/Internal.agda` | index of the modules above (they are parameterised, so it does not re-export) |
| `Categories/Object/OrderedField.agda` | `<ₛ`, `_<_`, `_≤_`, `#`, `#⇔` (in `Relations`), axioms in unpacked form |
| `Categories/Object/Reals/Universal/Subfield{,/Base}.agda` | `Approxₛ` via `Formula`, `#ₐ⇔` via `OrderedField.Relations.#⇔`, Route B universal-property converses |
| `Categories/Internal/Theory/*` | first-order theories over a signature, compiled into `Formula` (`fmᶠ`); coherent and Heyting fragments map to `coherent`/`heyting H`; negated hypotheses read stage-wise as `Refute`; `soundₕ` is `sound` |
| `Categories/Object/Reals/Analysis/Seq.agda` | sequences as evaluators: `Seq` (`mor`/`at`/`spec`), `_≈ˢ_`, `_≤ˢ_`, combinators, `≈-indˢ`, `≤-indˢ`, `ev`; ternary families `Tm` with `sub`, `bind` |

References: Johnstone, *Elephant* A1.4 and D1.2; Mac Lane–Moerdijk, *Sheaves in Geometry
and Logic* VI.6–7.
