# Claim and evidence map

Prose and provenance revision for v4, 13 December 2026. Project direction: Willy Nilsson. Mathematical, formal and audit work: ChatGPT/Codex.

| Manuscript claim | Main declaration | Expanded submission target |
|---|---|---|
| Forward ordinary implication: irreducible and noncyclotomic implies spaced | `OMA.S_mo_466903.main` | `Submission.ordinary_question` (one implication) |
| Full ordinary irreducible equivalence | `Spacing.ordinary_iff` | Included in `Submission.ordinary_classification`, specialized to an irreducible divisor |
| Ordinary uniform exponential coefficient growth | `Spacing.exponential`, `Spacing.ordinary_growth` | `Submission.ordinary_height` |
| Laurent irreducible equivalence | `Spacing.laurent_iff` | `Submission.laurent_irreducible` |
| Laurent uniform exponential coefficient growth | `Spacing.laurent_growth` | `Submission.laurent_height` |
| Classification of every nonzero ordinary divisor, including reducibles | `Spacing.classification` | `Submission.ordinary_classification` |
| Intrinsic classification of every nonzero Laurent divisor | `Spacing.laurent_intrinsic` | `Submission.laurent_classification` |
| Single ordinary flat witness for all positive dilations when spacing fails | `Spacing.dichotomy` | `Submission.ordinary_simultaneous` |
| Single Laurent flat witness for all positive dilations when spacing fails | `Spacing.simultaneous_witness` | `Submission.laurent_simultaneous` |

The expanded classification targets spell out the coefficient restrictions, divisibility, nonzero conditions and quantifier order. They do not replace the spacing property by a weaker finite test. The Laurent target uses the integer group algebra on `Fin k → ℤ` and its actual dilation homomorphism.

The height statements have genuine exceptions: ordinary height excludes constants; Laurent height excludes divisors of nonzero constants. Classification statements assume the divisor is nonzero. The ordinary height target writes `1 < |q_s| * r^N` for `0 < r < 1`. Taking `c = 1/r > 1` gives `c^N < |q_s|`; `Spacing.ordinary_growth` exposes that coefficient formulation directly. An ordinary divisor of a nonzero integer constant is constant, by additivity of degree over the integral domain. Thus the ordinary nonconstant hypothesis supplies the constant-divisor exclusion in the manuscript. No claim is made for all irreducibles without these hypotheses.

The refinement at a specified exterior root, the explicit 1/N refinement, examples, Mahler-measure interpretation and external random-walk applications remain written deductions. The imported results of Erschler, Frisch and Rychnovsky are not formalized by this project. The parallel ordinary-target submission and the origin of the formal statement remain credited in the manuscript and NOTICE.

## Recorded local evidence and current venue replay

Both `SpacedPolynomials` and `SpacingTarget` compiled using Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each module then passed a separate `leanchecker` replay. The 26 named axiom reports in `SpacingTarget.lean` use only `propext`, `Classical.choice` and `Quot.sound`. The build used pinned Mathlib cached objects; the module replays trust those imported objects. Evidence files contain the actual output and source hashes.

The eight named submission targets expose already-proved results; they do not represent eight new mathematical discoveries. The venue's observed v2 record reports **TCB-0** for commit `41ffdd2da2042357f801f8afb0eff495468fb1f8`, job `job-c0389e34dfc7`. The numerical server's earlier scan-only job is a distinct job and is not the kernel receipt. `Evidence/venue-v2-record.json` records the public fields used for this status statement. The registry's older auxiliary claim rows at `be189d8517` and the reviewer's partial direct-source packet should not be confused with that later kernel replay.

This v3 preparation changes prose, bibliography and evidence presentation only. Both Lean files, the toolchain, Lake configuration and dependency manifest are byte-for-byte identical to v2. `Evidence/revision-v3-check.json` binds those unchanged inputs and the rebuilt manuscript. This is not a claim that the venue has already replayed the v3 repository commit.

## External-source review boundary

`Evidence/PRIMARY_SOURCE_CHECK.md` identifies the checked primary passages for EFR's group-generation convention, Theorem B and the plus-sign example, and the centering clauses in both EF versions. The broader linear-group discussion remains restricted to symmetric laws. The MathOverflow and pinned upstream/parallel GitHub URLs are retained as provenance credits; their online bodies could not be retrieved during this revision. The parallel-proof method, model and date assertions have therefore been removed from the manuscript. This bounded citation review is separate from Lean proof verification.

Version 4 addresses the public v3 review: the standing binomial exclusion is repeated in Section 5, the ordinary/Laurent historical distinction is explicit, and the Lind–Schmidt comparison states the fixed coefficient bound and support separation and explains the singleton case. No Lean or build input changes.
