# Submission preparation changes

Base commit: `be189d85172381e377acf0ee8afd7ccfa54c0a16`.
Audit date: 13 December 2026.

The principal change is the submission interface. Five anonymous expanded targets now have stable theorem names. Three additional named targets expose the full ordinary classification, the intrinsic Laurent classification, and the ordinary simultaneous-witness equivalence. They are proved from the existing formal development and compiled with explicit axiom reports.

The manuscript's incorrect reference to `Target.lean` is corrected to `SpacingTarget.lean`. Its scope section describes the named interface. The source and rebuilt PDF agree. `certxiv.json` explicitly selects the root Lean project. CLAIM_MAP.md and this note make the formal boundary, exceptions and provenance easy to inspect.

Fresh compilation and sequential kernel replay passed for both project modules. The checks use the pinned Mathlib source checkout and matching cached objects. They do not constitute a fresh rebuild of all Mathlib proofs or an independent proof-assistant implementation.

```sh
lake exe cache get
lake build
lake env leanchecker -v SpacedPolynomials
lake env leanchecker -v SpacingTarget
tectonic source.tex
```

Use the explicit module arguments: the project's package name differs from these top-level Lean module names. A saved build log alone is not a proof certificate; replay the exact source revision.

No mathematical claim was broadened in this revision. The external applications, exterior-root refinement and examples retain their written-proof status. This branch is preparation for a possible version update, not a separate duplicate submission of the published paper.
