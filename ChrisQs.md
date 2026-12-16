# Questions from Chris

## Logic
- What should be exported in the Logic prelude?
- Need a tutorial: Logic.md isn't really sufficient
  - e.g. what would classical logical connectives correspond to?
  - how does one proove 1 + 1 = 2?
- Would a syntax help?
  - or just better combiators?
- Does (pre)topos imply Regular+Extensive?
- Would (pre)topos improve logic ergonomics?

## Algebra
- ElementLaws more natural as a collection of smaller records?
- More natural to declare the "elementwise" structures first, then the "usual"
  versions are the elementwise instantiated at \top?
- Alterntively, do we have a way to declare a generic algebraic structure
  (Lawvere theories?) that "lifts" more ergonomically?
- There is a _lot_ of boilerplate, when a coherent declaration of a generic
  structure could shortcut much of it, e.g. homs, functoriality, naturality,
  etc.
- Would not necessarily remove standard versions, but move them to a parallel
  hierarchy?

## Reals
- I am surprised by the definitions of Cauchy and Dedekind Reals at
  Categories.Object.Reals.Specification. Are they textbook-standard?
- I did not understand "Without approximability the Dedekind reals would
  qualify, and they need not be initial."
- Can't we identify CauchyReals with initial Cauchy complete Archimedean ordered
  field and Dedekind with the terminal? And then in Setoids, these are the usual
  Cauchy and Dedekind reals?


## General
- When is opaque better than irrelevance, abstract, or decidable?
- What's the best way to remove milestones from documentation?
- Which (pre)topoi have real number objects? All with PNNOs?
- Should be careful about explicit vs implicit arguments
  - seem to be several places where implicit is easily inferred but explicit is
    used
  - should have a note why (e.g. performance) when this is the case
