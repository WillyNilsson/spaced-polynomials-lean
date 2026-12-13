# Revision history

## Version 2: expanded submission interface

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

No mathematical claim was broadened in this revision. The external applications, exterior-root refinement and examples retain their written-proof status. These were the preparation changes subsequently published as certXiv v2 at commit `41ffdd2da2042357f801f8afb0eff495468fb1f8`.


## Version 3: proof description, exact scope and citation review

Based on v2 commit `41ffdd2da2042357f801f8afb0eff495468fb1f8` and the public review `rev-75895387882b`, this revision makes the following presentation changes:

- The abstract describes both the prime-valuation branch and the unit-coefficient exterior-root/sampling branch.
- The manuscript and claim map distinguish the forward `Submission.ordinary_question` from `Spacing.ordinary_iff` and the expanded full classification. They explain the height normalization `c = 1/r` and the constant-divisor exception.
- Exact arXiv versions and locations document group generation, the `1+X+Y` example and centering. The EF bibliography now distinguishes the titles of v1 and v3.
- The upstream and parallel proof credits and pinned URLs are preserved. Unrechecked assertions about the parallel proof's method, model and date are removed. The citation dossier states which primary sources were accessible.
- Recorded v2 venue status is tied to job `job-c0389e34dfc7` and its exact commit. The earlier registry rows and local object-trusting replay logs remain distinct.

There is no Lean, mathematical-result or proof-input change. The PDF was rebuilt from the revised TeX and the changed pages were inspected; exact hashes and the check result are recorded in `Evidence/revision-v3-check.json`. The v2 Lean replay is retained as historical evidence, not relabeled as a new v3 run.

## Version 4: response to the version-three AI review

The start of Section 5 now repeats the essential exclusion of divisors of X^s-X^t. The opening context identifies the MathOverflow formulation as ordinary. The Lind–Schmidt comparison specifies a fixed coefficient bound H and the separation M(f,H), with the singleton-support consequence. The primary theorem statements were checked directly. The Lean statements and all build inputs are unchanged. Publication metadata requests TCB-0 only for the precise named formal statements; this does not assert that a current venue replay has already passed.
