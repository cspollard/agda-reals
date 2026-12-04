# agda-reals

Constructive real numbers objects in a category, in Agda.

For a regular, extensive category `𝒞` with a parametrised natural numbers object, the
library states what it means for an object of `𝒞` to be an object of real numbers. It
proves that such objects are unique up to isomorphism. All of this is phrased in `𝒞`'s
internal logic, using Kripke–Joyal forcing over generalised elements. The integers,
rationals and reals are each specified by a universal property; concrete constructions
are instances of it.

## Status

| Milestone | Content | State |
|---|---|---|
| M1 | Bishop reals over stdlib (`Reals.Bishop`) | done |
| M2 | Internal logic of a regular extensive category (`Categories.Internal`) | done |
| M3 | Commutative ring and ordered field objects | done |
| M4 | Natural numbers, integers and rationals objects, with universal properties | done |
| M5 | Specification of the reals; uniqueness theorems | done |
| M6 | Setoids model: Bishop reals are `CauchyReals` (`Reals.Instance.Setoids.Cauchy`) | done |
| M7 | Dedekind reals in a regular extensive category with ∀, ⇒ and a power object of ℚ: `DedekindReals` (`Reals.Construction.Dedekind.Reals.dedekindReals`) | done (deriving the assumptions from `Topos` is a stretch goal) |
| M8 | Cauchy reals beyond Setoids (Π-pretopos); the comparison `R_C ⇒ R_D` is already M5's `compare` (stretch) | planned |
| M9 | Analysis in any ordered field object (`Reals.Analysis.*`): limits, Cauchy moduli, continuity, approximate IVT and extreme values, series and the ratio test, `exp`, its continuity and exp (x + y) = exp x · exp y; max for both constructions, sups of the Dedekind reals | done, except exact sups of continuous functions |

In M5, the following are proved:

- the three predicates `IsArchimedean`, `IsCauchyComplete` and `IsDedekindComplete`;
- density of ℚ in an Archimedean field;
- uniqueness of maps into an Archimedean field;
- **Dedekind reals are terminal among Archimedean ordered fields**
  (`Reals.Properties.Dedekind.toDedekind`), so any two are isomorphic;
- **Cauchy reals are initial among Archimedean, Cauchy-complete ordered fields**
  (`Reals.Properties.Cauchy.fromCauchy`), so any two are isomorphic;
- **Archimedean + Dedekind complete ⇒ Cauchy complete**
  (`Reals.Properties.Cauchy.dedekind⇒cauchy`), so the Dedekind reals are Cauchy complete;
- the comparison map from the Cauchy to the Dedekind reals
  (`Reals.Properties.Uniqueness.compare`).

See [PLAN.md](PLAN.md) for the design, the module layout and milestone details,
[Performance.md](Performance.md) for typechecking-speed notes, and
[Logic.md](Logic.md) for how the internal logic (forcing, covers, connectives) works.

## Building

Requires Agda 2.7.0.1, `standard-library-2.3` and `agda-categories`.

```bash
make progress   # check src/Everything.agda; allows modules with open holes
make check      # every module, one process each, hole-free and --safe (about 10 minutes)
make html       # browsable HTML in ./html
```

Typechecking is capped at 2 GB of RAM (`+RTS -M2G`). Each module checks in under a
minute.

## Conventions

- Universal properties first: `IsIntegers`, `IsRationals`, `DedekindReals`, … are
  predicates; downstream code takes any object satisfying them.
- Reuse agda-categories and stdlib; follow their naming and record layout.
- No instance arguments in our own APIs; no `rewrite`.
