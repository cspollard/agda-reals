# A tutorial on the internal logic

Two worked examples, then a table of what each connective means constructively and
classically. Every code block is quoted from
[`agda-internal-logic/src/Categories/Internal/Tutorial.agda`](agda-internal-logic/src/Categories/Internal/Tutorial.agda), which is
typechecked (`--safe`) as part of `make check`, so the text cannot drift from working
code. [Logic.md](Logic.md) is the reference; this file is the way in.

## 0. What you need to know first

We work in a category 𝒞 that is regular and extensive, with a parametrised natural numbers
object `N`. There is no set of "points". An **element** of `X` is a map `a : Γ ⇒ X` from
some **stage** Γ (Logic.md §1). In Setoids, Γ = ⊤ gives ordinary elements; in sheaves, a
stage is an open set. Equality of elements is `≈`, equality of maps.

Two kinds of statement behave differently:

- **An equation** `f ≈ g` between maps. Proved by rewriting with the laws of the category
  and of `N`. No logic is involved.
- **A formula** with `∃`, `∨`, `⇒`, `∀`. Its meaning at a stage Δ is a **forcing clause**:
  an ordinary Agda type. Proved with the `⊨-…` lemmas.

The module header (what every example sits inside):

```agda
module Categories.Internal.Tutorial
  {o ℓ e} {𝒞 : Category o ℓ e} (regular : Regular 𝒞) (extensive : Extensive 𝒞)
  (pnno : ParametrizedNNO 𝒞 (FinitelyComplete.cartesian (Regular.finitely-complete regular)))
  where
```

Open `Logic` and, because the second example uses a formula, `Formula`
(Logic.md §5.0 says when to open which).

## 1. Example 1: 1 + 1 = 2

`N` has `zero` and `suc`; `one` is `suc zero`; `_+_` is defined by recursion on the second
argument, so it satisfies

```
x + zero  ≈ x                 (+-zeroʳ)
x + suc y ≈ suc (x + y)       (+-sucʳ)
```

The statement is an equation of elements of `N` at any stage Γ:

```agda
one+one : one + one {Γ} ≈ suc one
one+one = +-sucʳ one zero ○ suc-cong (+-zeroʳ one)
```

Read the proof left to right. `one + one` is, by the definition of `one`, `one + suc zero`.
The first step, `+-sucʳ one zero`, rewrites it to `suc (one + zero)`. The second,
`suc-cong (+-zeroʳ one)`, rewrites `one + zero` to `one` under `suc`. The chain ends at
`suc one`. `_○_` is composition of equalities.

**Nothing in this proof is logical.** There is no cover, no forcing and no formula. 1 + 1 = 2
is an equation, and equations are proved by rewriting. This is the case to remember: most of
the arithmetic in the library looks like this.

## 2. Example 2: ∃ n. n + 1 = 2

Now a statement with a quantifier. The existence of a number is not an equation, so it is a
**formula**. Formulas are syntax over a context of variable types; here the context is
empty (`∙`) and the only variable, `n : N`, is bound by the `∃`.

```agda
body : Fm (∙ ▹ N)
body = (add ⊚ ‵⟨ v₀ , ‵! one ⟩) ≐ ‵! two

φ : Fm ∙
φ = ∃ᶠ N body
```

- `v₀` is the innermost variable, here `n`.
- `‵⟨ s , t ⟩` is the pair of two terms, `add ⊚ …` applies the map `add : N × N ⇒ N`, and
  `‵! c` is the global constant `c : ⊤ ⇒ N`. So `body` says `add (n , 1) ≐ 2`.
- `∃ᶠ N body` binds `n`.

To **prove** `φ`, use `⊨-∃-intro` with a witness (`one`) and a proof of the body at that
witness:

```agda
φ-holds : ∀ {Δ} (ρ : Env Δ ∙) → _⊨_ {Δ = Δ} ρ φ
φ-holds ρ = ⊨-∃-intro body one proof
  where
  one∘! : one ∘ ! ≈ one {Δ}
  one∘! = ∘-suc zero ! ○ suc-cong (∘-zero !)
  proof : add ∘ ⟨ one , one ∘ ! ⟩ ≈ two ∘ !
  proof = (refl⟩∘⟨ ⟨⟩-cong₂ refl one∘!) ○ one+one ○ ⟺ (∘-suc one ! ○ suc-cong one∘!)
```

Four things to notice.

1. **`ρ ⊨ φ` is an ordinary Agda type**, computed from the formula. Here, for an `∃`, it
   is "a witness on a cover" (next paragraph). `sound` relates it to the subobject
   reading `⟦ φ ⟧ᶠ`, so a predicate is written once.
2. **The statement at the witness is an equation.** `proof` is the body with `n := one`
   unfolded: `add ∘ ⟨ one , one ∘ ! ⟩ ≈ two ∘ !`. The `!` (the map to ⊤) comes from the constants. The proof
   is Example 1, plus bookkeeping to move `one` and `two` across `!` (`∘-suc`, `∘-zero`).
   This is typical: once the logic has been peeled off, what is left is an equation.
3. **`_⊨_ {Δ = Δ}` is written out** because the environment for the empty context carries
   no information about the stage Δ, so Agda cannot infer it from `ρ`. Expect to write
   this whenever the context is `∙`.
4. **The statement holds at every stage Δ**, not only at ⊤. We never used anything about Δ.

### What a proof of an ∃ gives back

```agda
φ-reading : ∀ {Δ} (ρ : Env Δ ∙) → _⊨_ {Δ = Δ} ρ φ →
            Locally (λ {Δ′} (k : Δ′ ⇒ Δ) → Σ[ b ∈ Δ′ ⇒ N ] (add ∘ ⟨ b , one ∘ ! ⟩ ≈ two ∘ !))
φ-reading ρ p = p
```

This type is the definition of `⊨` for `∃`, unfolded; the proof is `p` itself. It says: a
proof of an `∃` is a **cover** of the stage, `Locally`, and on each piece Δ′ of the cover
a witness `b : Δ′ ⇒ N` with the equation. It is *not* a single witness at Δ. In Example 2
the witness happens to be a constant, so it is available everywhere, but in general (an
`∃` whose witness depends on a choice) it is only available locally. To use an `∃` you work
under `Locally` (Logic.md §5.2: `do`-blocks over `Locally-do`, and leave with `runᴸ` or
`⊩-local` when the goal descends).

## 3. Constructive and classical readings

Each row gives the forcing clause (what `ρ ⊨ …` is at a stage Δ) and what the connective
says classically.

| Connective | Reading here, at stage Δ | Classical reading |
|---|---|---|
| `⊤ᶠ` | always true | true |
| `⊥ᶠ` | Δ is an initial object: the stage is empty | false |
| `φ ∧ᶠ ψ` | both hold at Δ (a pair) | both true |
| `φ ∨ᶠ ψ` | **a binary cover** of Δ, φ holds on one piece and ψ on the other | one of the two is true |
| `∃ᶠ X φ` | **a cover** of Δ and a witness `b : Δ′ ⇒ X` on each piece | there is an element with φ |
| `φ ⇒ᶠ ψ` | at every later stage Δ′ → Δ, φ implies ψ | not φ or ψ |
| `¬ᶠ φ` | `φ ⇒ᶠ ⊥ᶠ`: φ holds at no non-empty later stage | φ is false |
| `∀ᶠ X φ` | at every later stage and every element of X, φ holds | for all elements |
| `s ≐ t` | `s ≈ t` as maps out of Δ | equal |

How "classical" relates to this:

- **The connectives are the same.** What differs is how much the covers do. `∨` and `∃` are
  *local*: they promise a witness only on a cover of the stage. At a stage whose covers
  split, they collapse to the classical statement. For example, in Setoids at Δ = ⊤ a
  cover of ⊤ is a non-empty setoid, so `∃` gives an actual witness and `∨` an actual
  choice of one disjunct.
- **Excluded middle `φ ∨ ¬φ` is an extra axiom.** It is not provable from the structure
  above. It holds at every stage exactly when the logic is Boolean. We never assume it,
  and the spec of the reals is stated so that it does not need it. In sheaves on a space,
  `φ ∨ ¬φ` at an open U asks for U to be covered by opens where φ holds and opens where φ
  fails, and that is false for general φ and U.
- **Where it matters.** Without excluded middle or countable choice, Cauchy and Dedekind
  completeness can differ (PLAN.md §3.3). The reals are specified through cuts and
  sequences on covers precisely so that nothing depends on a global choice.
- **Reading a classical proof.** If a textbook argument says "either x < y or x ≥ y", here
  you must either use the constructive replacement (cotransitivity: for `x < y` and any
  `z`, `x < z ∨ z < y`) or restrict to a cover on which one case is available.

## 4. Where to go from here

- [Logic.md](Logic.md) §5 is the how-to for each module (`Logic`, `Local`, `Formula`,
  `Induction`) and §5.5 a recipe for a new predicate.
- For an induction on `N`, `Induction.N-ind-⊨` takes a formula whose last variable is in
  `N`, and base and step as plain Agda types.
- To see the same shapes at scale, `src/Categories/Object/Reals/Properties/` uses exactly
  the pieces above: equations by rewriting, formulas for the order and the cuts.
