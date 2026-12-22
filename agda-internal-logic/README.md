# agda-internal-logic

The internal logic of a category, on top of agda-categories: subobjects,
covers, ∃ ∨ ∀ ⇒ with their forcing clauses, formulas and soundness,
`do`-notation, parametrised natural numbers and induction, and first-order
theories with their models.  Everything is under `Categories.Internal`
(index: `src/Categories/Internal.agda`).

Requires Agda 2.7.0.1, `standard-library-2.3` and `agda-categories` 0.3.0.
To use it, add the path of `agda-internal-logic.agda-lib` to
`~/.agda/libraries` and put `agda-internal-logic` in your `depend:` line.

It currently lives in the [agda-reals](https://github.com/cspollard/agda-reals)
repository, whose `make check` checks it.  Its documentation is there:
[Tutorial.md](../Tutorial.md), [Logic.md](../Logic.md), and
[LogicDSL.md](../LogicDSL.md) on the `do`-notation.
