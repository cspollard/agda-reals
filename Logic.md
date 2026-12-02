# The internal logic

How the logical connectives of M2 (`src/Categories/Internal/`) work, how M3–M5 use them,
and what it is like to prove things with them.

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
  Δ, i.e. `¬ (y < x)` stated by hand.
- **Axioms are stated unpacked.** Fields are not written as subobject inequalities but as
  the forcing clause already unfolded, e.g.

  ```agda
  <-cotrans : x < y → ∀ z → Σ[ c ∈ BinaryCover Γ ] (x ∘ e₁ c < z ∘ e₁ c × z ∘ e₂ c < y ∘ e₂ c)
  archimedean : ∀ x → Σ[ c ∈ Cover Γ ] Σ[ n ∈ Γ′ c ⇒ N ] x ∘ cover c < ⌜ n ⌝ℕ
  ```

  "∀" is quantification over the stage Γ and over elements `x : Γ ⇒ R`; "∃"/"∨" are the
  cover-Σ. So most of M3–M5 uses the formulas `∨ₛ`, `∃ₛ` only where a *predicate* must
  be an object: the cuts `L, U : Sub (Γ × ℚ)` in Dedekind completeness.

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
`glue` or `initial-glue`.

Turning a formula-as-subobject into something usable means going through the forcing
clauses with `Equivalence.to`/`from`, e.g. for a cut `L = ∃ₛ π₁ (⟨…⟩ ^* <ₛ)`:

```agda
to (⊩-∃ π₁ {φL}) p   -- : Σ c b (π₁ ∘ b ≈ ⟨ g , q ⟩ ∘ cover c × b ⊩ φL)
to (⊩-^* _ {<ₛ}) bφ  -- : ⟨…⟩ ∘ b ⊩ <ₛ, then ⟨⟩∘ to get an actual _<_
```

## 4. Are they ergonomic?

**Partly.** The *semantics* is the right one and the *statements* read well; the *proofs*
carry a lot of plumbing. Rough measure: the M5 proofs (`src/Reals/Properties/`, about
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

### Possible improvements (not done)

- **A `Local` modality:** `Local Γ P = Σ[ c ∈ Cover Γ ] P (cover c)` for stable P, with
  `return`, `_>>=_` (using `⊙` and restriction) and `run : Local Γ (a ⊩ φ) → a ⊩ φ`.
  This would absorb the `go` helpers and the `⊙`/`⊩-local` chains.
- **A restriction class of lemmas, packaged by type**: a record `Stable P` with
  `restrict : (k : Δ ⇒ Γ) → P Γ → P Δ` for `_<_`, `_≤_`, `Within`, cut membership, so
  restriction is one call instead of a `<-resp-≈` with hand-made equations.
- **Formulas as syntax**: a small inductive type of formulas over a context with one
  interpretation into `Sub` and one generic forcing lemma, replacing per-predicate lemmas
  like `φL-⇔`.
- **Named contexts** instead of `π₁ ∘ π₁` chains.

None of these change the semantics; they are layers on top of M2. The first two would
remove most of the noise seen in Cauchy.agda.

## 5. Where to look

| Module | Contents |
|---|---|
| `Categories/Internal/Subobject/Base.agda` | `Sub`, `_⊩_`, `⊩-stable`, `Cover`, `BinaryCover`, `⊩-local` |
| `Categories/Internal/Subobject/Lattice.agda` | `⊤ₛ ∧ₛ ⊥ₛ ∨ₛ ^* ∃ₛ` and their clauses; lattice laws; Beck–Chevalley |
| `Categories/Internal/Subobject/Heyting.agda` | `∀ₛ`, `⇨ₛ`, `¬ₛ` (given right adjoints) |
| `Categories/Internal/Logic.agda` | re-exports; `Eqₛ`; `_⊙_`; `initial-local`, `initial-glue`; `descend`; `pullback-cover` |
| `Categories/Internal/Induction.agda` | induction on subobjects of N |
| `Categories/Object/OrderedField.agda` | `<ₛ`, `_<_`, `_≤_`, `#`, axioms in unpacked form, `glue` |

References: Johnstone, *Elephant* A1.4 and D1.2; Mac Lane–Moerdijk, *Sheaves in Geometry
and Logic* VI.6–7.
