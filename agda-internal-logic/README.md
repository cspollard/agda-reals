# agda-internal-logic

The internal logic of a category, on top of agda-categories: subobjects,
covers, ∃ ∨ ∀ ⇒ with their forcing clauses, formulas and soundness,
`do`-notation, parametrised natural numbers and induction, and first-order
theories with their models.  Everything is under `Categories.Internal`
(index: `src/Categories/Internal.agda`).

Requires Agda 2.7.0.1, `standard-library-2.3` and `agda-categories` 0.3.0.
It is not yet a library of its own: it is part of
[agda-reals](https://github.com/cspollard/agda-reals), whose `.agda-lib` includes
`agda-internal-logic/src` and whose `make check` checks it.  It is kept separable:
`make layout` fails if a module here imports anything from agda-reals' `src/`.
Its documentation is at the repository root:
[Tutorial.md](../Tutorial.md), [Logic.md](../Logic.md), and
[LogicDSL.md](../LogicDSL.md) on the `do`-notation.
