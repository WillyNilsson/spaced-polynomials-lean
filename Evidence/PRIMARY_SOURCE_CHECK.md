# Bounded primary-source check for the v3 prose revision

Review date: 13 December 2026. Project direction: Willy Nilsson; source review and manuscript work: ChatGPT/Codex. This checks selected statements against primary text. It is not a review of every proof in the cited papers, a priority determination, or independent human verification.

## Primary passages retrieved and checked

| Source and exact location | Checked consequence for this manuscript |
|---|---|
| [Erschler–Frisch–Rychnovsky, arXiv:2305.13231v1](https://arxiv.org/html/2305.13231v1), §2.2 and Theorem B | Irreducibility is defined by support generating the group as a group. Theorem B assumes spacing and finite entropy with this convention; no semigroup-generation hypothesis is added in our application. |
| Same v1, §5.1 Lemma 5.5 and §5.2 Proposition 5.7 | The paper discusses the univariate case and explicitly proves the plus-sign polynomial `1+x+y` at dilation `N=3`. Our proof does not depend on Lemma 5.5's argument. |
| Same v1, Theorem C, final alternative | The displayed alternative does not state centering. Our broader discussion remains restricted to symmetric laws and does not invoke an unrestricted finite-second-moment conclusion. |
| [Erschler–Frisch, arXiv:2206.11111v1](https://arxiv.org/html/2206.11111v1), Corollary 7.15(2) | The torsion-free metabelian clause explicitly requires a centered measure of finite second moment. |
| [Erschler–Frisch, arXiv:2206.11111v3](https://arxiv.org/html/2206.11111v3), Corollary 8.15 | The later corollary also explicitly requires centering. Its displayed title is *Poisson boundary of nilpotent-by-abelian groups*; v1 is *Poisson boundary of group extensions*. |

Short checked extracts: EFR §2.2 uses “its support generates G as a group.” EF v1 uses “a centered measure” and “of finite second moment”; EF v3 uses “centered finite second moment measure”. These limited extracts identify the hypotheses; the linked complete theorem statements retain their other assumptions.

## Retained provenance and the retrieval boundary

The manuscript keeps [Helfgott's MathOverflow question 466903](https://mathoverflow.net/questions/466903), the [upstream ordinary statement at commit 818fd5a81e0e2b4848b2125e621a6a5e545b21f3](https://github.com/lefttosolve2/open-math-agents/blob/818fd5a81e0e2b4848b2125e621a6a5e545b21f3/statements/mo-466903.lean), and the [parallel PR 257713](https://github.com/lefttosolve2/open-math-agents/pull/257713) with its [pinned proof revision d48bb1b622ecbc8df7aa55acd14c32d629b861b6](https://github.com/alinamuliak/open-math-agents/blob/d48bb1b622ecbc8df7aa55acd14c32d629b861b6/proofs/mo-466903.lean).

Those URLs and credits are inherited from v2 and `NOTICE`. Their bodies were not newly authenticated in this bounded review: the web service could not open MO or the PR, and pinned GitHub file reads returned HTTP 429. No local independent copy of the parallel proof was available. The earlier `NOTICE` records its own upstream inspection; this revision does not relabel that as a new inspection. We remove the manuscript's parallel-proof method, model and date assertions and preserve credit and the explicit absence of a priority claim for the ordinary qualitative result. The two submitted Lean files expose the ordinary target directly regardless of that provenance-retrieval limitation.

The Boyd and Lind–Schmidt citations were not re-audited here. The public v2 review found their stated uses accurate; this revision leaves those uses unchanged. The Mahler and random-walk applications remain written consequences of external theorems, outside this repository's Lean coverage.

## Version-four Lind–Schmidt follow-up

Read [arXiv:2403.20111v1](https://arxiv.org/html/2403.20111v1), Theorem 1.5 and Corollary 1.6. For fixed H and irreducible atoral f they provide M(f,H); coefficients are bounded by H and distinct supports have sup-norm distance at least M. Divisibility then separates into the individual summands. Taking singleton supports yields the qualitative spacing consequence for a nonconstant divisor. The revised paragraph states these quantifiers and retains the broader quantitative/toral distinction. The MO/upstream retrieval boundary above remains unchanged.
