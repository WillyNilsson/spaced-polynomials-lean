# Claim and evidence map

Preparation revision, 13 December 2026. Project direction: Willy Nilsson. Mathematical, formal and audit work: ChatGPT/Codex.

| Manuscript claim | Main declaration | Expanded submission target |
|---|---|---|
| Ordinary irreducible spaced-polynomial question | `OMA.S_mo_466903.main`, `Spacing.ordinary_iff` | `Submission.ordinary_question` |
| Ordinary uniform exponential coefficient growth | `Spacing.exponential`, `Spacing.ordinary_growth` | `Submission.ordinary_height` |
| Laurent irreducible equivalence | `Spacing.laurent_iff` | `Submission.laurent_irreducible` |
| Laurent uniform exponential coefficient growth | `Spacing.laurent_growth` | `Submission.laurent_height` |
| Classification of every nonzero ordinary divisor, including reducibles | `Spacing.classification` | `Submission.ordinary_classification` |
| Intrinsic classification of every nonzero Laurent divisor | `Spacing.laurent_intrinsic` | `Submission.laurent_classification` |
| Single ordinary flat witness for all positive dilations when spacing fails | `Spacing.dichotomy` | `Submission.ordinary_simultaneous` |
| Single Laurent flat witness for all positive dilations when spacing fails | `Spacing.simultaneous_witness` | `Submission.laurent_simultaneous` |

The expanded classification targets spell out the coefficient restrictions, divisibility, nonzero conditions and quantifier order. They do not replace the spacing property by a weaker finite test. The Laurent target uses the integer group algebra on `Fin k → ℤ` and its actual dilation homomorphism.

The height statements have genuine exceptions: ordinary height excludes constants; Laurent height excludes divisors of nonzero constants. Classification statements assume the divisor is nonzero. The ordinary height target writes the exponential estimate using a real number r with 0 < r < 1; `Spacing.ordinary_growth` gives the equivalent coefficient formulation with c > 1. No claim is made for all irreducibles without these hypotheses.

The refinement at a specified exterior root, the explicit 1/N refinement, examples, Mahler-measure interpretation and external random-walk applications remain written deductions. The imported results of Erschler, Frisch and Rychnovsky are not formalized by this project. The parallel ordinary-target submission and the origin of the formal statement remain credited in the manuscript and NOTICE.

## Fresh local evidence

Both `SpacedPolynomials` and `SpacingTarget` compiled using Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Each module then passed a separate `leanchecker` replay. The 26 named axiom reports in `SpacingTarget.lean` use only `propext`, `Classical.choice` and `Quot.sound`. The build used pinned Mathlib cached objects; the module replays trust those imported objects. Evidence files contain the actual output and source hashes.

The eight new theorem names expose already-proved results; they do not represent eight new mathematical discoveries. The existing certXiv version-one TCB-0 record remains tied to its own source revision. This branch has not received a new public replay.
