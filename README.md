# Exponential height and the spaced polynomial property

Willy Nilsson directed the project. ChatGPT/Codex developed the mathematical argument, manuscript, proof code and checks. No independent human proof verification is claimed.

The paper answers the spaced polynomial question for the ordinary and Laurent rings and proves a uniform exponential height estimate, including a classification of reducible divisors and a simultaneous witness.

## What is checked

- SpacedPolynomials.lean proves the two main theorems. In namespace Spacing see ordinary_iff, laurent_iff, ordinary_growth, laurent_growth, classification, laurent_intrinsic, simultaneous_witness and dichotomy.
- SpacingTarget.lean spells out the ordinary question and the Laurent height statement with their precise exceptions. It also checks the list of axioms used.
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

The source files contain the axiom commands. The local reports are collected in AXIOMS.txt. They use subsets of propext, Classical.choice and Quot.sound. The local build reused the pinned Mathlib and dependency checkouts. It did not download and rebuild Mathlib from scratch. A separate local kernel replay with --fresh also checked the modules in a combined development against an initially empty environment. This uses the same Lean kernel.
