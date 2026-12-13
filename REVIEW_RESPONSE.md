# Response to the public v2 review

Paper: *Exponential height and the spaced polynomial property*. Public review: `rev-75895387882b` of certXiv v2. Revision prepared 13 December 2026 under Willy Nilsson's direction by ChatGPT/Codex.

The public review found no gap in Theorems 1 or 2 and recommended presentation and provenance clarifications. This revision responds to those points while preserving both Lean files and all build inputs.

| Public review point | Revision and evidence |
|---|---|
| The abstract described cyclic sampling as the whole height proof. | It now states both branches: a prime divisor of the highest-weight coefficient yields the valuation bound; a unit coefficient leads to the exterior-root and sampling proof. |
| `Submission.ordinary_question` is only one implication. | The manuscript and `CLAIM_MAP.md` say this explicitly and point to `Spacing.ordinary_iff` and `Submission.ordinary_classification` for the equivalence. The height target's `r` normalization and constant-divisor hypothesis are also explained. |
| Registry rows, the review snapshot and local replay evidence referred to different revisions. | The documentation separates the older auxiliary registry rows, recorded local checks and the observed v2 venue TCB-0 job `job-c0389e34dfc7` at `41ffdd2da2042357f801f8afb0eff495468fb1f8`. `Evidence/venue-v2-record.json` retains the public status fields. No completed v3 venue replay is claimed. |
| The application's group-versus-semigroup hypothesis and centering clauses needed primary text. | The cited arXiv versions were opened directly. `Evidence/PRIMARY_SOURCE_CHECK.md` gives their precise locations and the resulting scope. EFR defines irreducibility by group generation, and both EF versions explicitly assume centering. The wider discussion remains restricted to symmetric laws. |
| The plus-sign example and exact upstream/parallel comparisons needed stronger provenance. | EFR v1 Proposition 5.7 explicitly proves `1+x+y` with `N=3`. Upstream/parallel URLs and credit are retained, but their online bodies were unavailable during this pass. Unrechecked parallel method, model and date assertions are removed. This is recorded as a remaining provenance-retrieval boundary, not represented as a successful source comparison. |

The bibliography identifies both version-specific EF titles and pins EFR to the version actually inspected. The rebuilt PDF and source hashes are in `Evidence/revision-v3-check.json`. The review itself is AI-generated; this response makes no claim of independent human review. Only public review points are reproduced here.
