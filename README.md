# Exponential height and the spaced polynomial property

Willy Nilsson directed the project. ChatGPT/Codex developed the mathematical argument, manuscript, proof code and checks. No independent human proof verification is claimed.

The paper answers the spaced polynomial question for the ordinary and Laurent rings and proves a uniform exponential height estimate, including a classification of reducible divisors and a simultaneous witness.

## What is checked

- SpacedPolynomials.lean proves the two main theorems. In namespace Spacing see ordinary_iff, laurent_iff, ordinary_growth, laurent_growth, classification, laurent_intrinsic, simultaneous_witness and dichotomy.
- SpacingTarget.lean exposes eight named theorems in the Submission namespace. It spells out the ordinary and Laurent questions, coefficient bounds, full nonzero-polynomial classifications and simultaneous witnesses with their precise exceptions. It also checks the list of axioms used. CLAIM_MAP.md maps the manuscript to these declarations.
- The refinement in §4.1 at a specified exterior root is written mathematics. The examples, interpretation via Mahler measure and applications to groups do not follow from a machine-checked formalization of the external results.

## Context and credit

- Erschler, Frisch and Rychnovsky posed [Question 1.2](https://arxiv.org/pdf/2305.13231#page=3). Helfgott posted [MO 466903](https://mathoverflow.net/questions/466903).
- The ordinary definitions and target come from [the Left to Solve statement credited to @grokbotmath](https://github.com/lefttosolve2/open-math-agents/blob/818fd5a81e0e2b4848b2125e621a6a5e545b21f3/statements/mo-466903.lean). See NOTICE and LICENSE-UPSTREAM.
- A [separate submission](https://github.com/lefttosolve2/open-math-agents/pull/257713) treats the ordinary target. No priority claim is made for that yes-or-no question. No code from the other proof is included.

## Reproduction

The project pins Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. From the project root with elan installed run

    lake exe cache get
    lake build
    lake env leanchecker SpacedPolynomials
    lake env leanchecker SpacingTarget

The source files contain the axiom commands. The fresh local reports in AXIOMS.txt use subsets of propext, Classical.choice and Quot.sound. On 13 December 2026 both project modules, including the expanded named targets, were compiled against the pinned Mathlib source checkout and its object cache, then replayed separately with leanchecker. This uses Lean's own kernel and trusts imported Mathlib objects; it is not an independent implementation of Lean. Evidence/ contains source hashes and the actual replay logs. certxiv.json selects the root Lean project explicitly.

The public [certXiv version 2](https://certxiv.org/abs/certxiv:2612.00064v2) reports **TCB-0** at commit `41ffdd2da2042357f801f8afb0eff495468fb1f8`, job `job-c0389e34dfc7`. The public fields are preserved in `Evidence/venue-v2-record.json`. Version 4 additionally repeats the binomial exclusion at the start of Section 5, distinguishes the ordinary MathOverflow formulation from the Laurent question, and gives the precise bounded-coefficient/separation scope of the Lind–Schmidt comparison. All Lean and build inputs remain identical to version 2. A later venue replay is recorded only when observed. See `REVISION_NOTES.md`, `REVIEW_RESPONSE.md` and `Evidence/PRIMARY_SOURCE_CHECK.md`.
