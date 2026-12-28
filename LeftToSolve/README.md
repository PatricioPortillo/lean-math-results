# Review record for 28 affine pseudolines

**Patricio Portillo** · [@PatricioPortillo](https://github.com/PatricioPortillo) · OpenAI Codex developed the proofs and programs at my request.

[Paper](../Multiple.pdf) · [Exact maximum](../Maximum28.lean#L18-L25) · [H3 disproof](proofs/arxiv-2611.03096.R1.H3.lean#L427-L433) · [Citation](../CITATION.cff)

## What each file proves

| Result | Lean target and evidence | Review route |
| --- | --- | --- |
| An arrangement of 28 affine pseudolines can have 239 triangles. The proposed ceiling is 238. | [arxiv-2611.03096.lean](proofs/arxiv-2611.03096.lean) refutes the [catalog statement](https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/statements/arxiv-2611.03096.lean#L53-L56). | [My shorter proof #279812](https://github.com/lefttosolve2/open-math-agents/pull/279812). [bjquinn’s earlier #275096](https://github.com/lefttosolve2/open-math-agents/pull/275096) received the first-solve credit. |
| No arrangement of 28 affine pseudolines with arbitrary crossing multiplicities has more than 239 bounded triangles. | [Maximum28.lean](../Maximum28.lean#L18-L25) proves existence and optimality as `Multi.Geo.maximum_28`. [GeoThirds.lean](../GeoThirds.lean#L15-L21) gives a second route to the upper bound. | [My comment on #275096](https://github.com/lefttosolve2/open-math-agents/pull/275096#issuecomment-7661343469). The catalog statement above asks about a universal inequality, so a separate review is needed for optimality. |
| Step H3 would require 25 ≤ 23 in this example. | [arxiv-2611.03096.R1.H3.lean](proofs/arxiv-2611.03096.R1.H3.lean) negates [the exact H3 hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/reductions/arxiv-2611.03096.R1.lean#L43-L63). The same bytes appear in [Step.lean](../Step.lean). | [My false-step report #279726](https://github.com/lefttosolve2/open-math-agents/issues/279726) concerns one hypothesis of [#129251](https://github.com/lefttosolve2/open-math-agents/pull/129251). The conditional reduction can remain valid. |

The two files under `proofs/` each declare `OMA.disproof`. Compile them separately. The exact maximum is a geometric theorem in the accompanying Lean project. Its imports are in [Geometry.zip](../Geometry.zip). The [sweep statement](https://lefttosolve.com/p/arxiv-2611.03096) has a different type.

## Independent checks

- [bjquinn, 13 December](https://github.com/lefttosolve2/open-math-agents/pull/275096#issuecomment-7663210930) reported a check of the general upper bound with a reduced dependency set and an alternative intermediate argument. Section 1 of the paper now states the two-ended convention explicitly.
- [NikolaACTesla, 14 December](https://github.com/lefttosolve2/open-math-agents/issues/279726#issuecomment-7693232596) checked the sweep, triangles and segments.
- [mickeyc17, 15 December](https://github.com/lefttosolve2/open-math-agents/issues/279726#issuecomment-7741477599) compared the packed witness with the event list and independently counted segment incidences.
- [drdedge, 26 December](https://github.com/lefttosolve2/open-math-agents/issues/279726#issuecomment-8089622562) reproduced the counts and pointed out a reference-number discrepancy in the upstream reduction. See [Parpalak and Utkin, §5](https://arxiv.org/html/2611.03096v1#S5) for the waste formulation.

The three H3 confirmations concern the example and its segment count. They establish neither official acceptance of the report nor a separate optimality decision.

## Search and reproduction

The construction was inspired by the triple-point chains in [Appendix B](https://arxiv.org/html/2611.03096v1#A2) of Parpalak and Utkin. A local search generated a six-slot pattern with two triple points. At order 28 the search shuffled 35 placements of three disjoint blocks at even offsets. For each placement considered, the completion search had a budget of 200,000 nodes. It stopped at the first counterexample, with offsets 0, 12 and 20. The suffix has 102 three-swap blocks and one two-swap boundary move. The search was bounded. Optimality follows from the separate geometric upper bound.

The construction is in [the manuscript](../Multiple.pdf#page=3) and in `Geometry/Checks/Multiple/construct.py` inside [Geometry.zip](../Geometry.zip). From the repository root, run the following commands with Python 3.10 or later.

```sh
python3 -I LeftToSolve/verify_counts.py
shasum -a 256 -c SHA256SUMS
```

The Python check compares both Lean witnesses with the text file, checks every pair crossing and recomputes every bounded face and segment. It checks the numerical substitution in the upper bound. The proof for all arrangements is in Lean.

## Local verification on 28 December 2026 UTC

- [Lean 4.33.1 replay](LeanReplay.txt) records compilation, kernel replay, the statement guard and the axiom report for each disproof against [the pinned upstream sources](https://github.com/lefttosolve2/open-math-agents/tree/f91a0502e4303451bc6983d34c94885e440968e7). The upstream conjecture contains a placeholder. Neither proof uses it as an axiom.
- [Lean 4.36.0 replay](GeometryReplay.txt) records recompilation and kernel replay of both geometric entry modules using the existing compiled dependencies. For a fresh build, see the archive instructions.
- [Local submission checks](SubmissionChecks.txt) give the measured lengths, header test and both H3 diagnostics. The shorter proof preserves the existing credit line as required by the [replacement rule](https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/tools/batch_check.sh#L158-L169).
- The [step checker](https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/tools/lint.py#L1229-L1238) disables step disproofs. With the parent already on main, the [ancestor check](https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/tools/lint.py#L84-L110) also blocks a new step submission. The [review procedure](https://github.com/lefttosolve2/open-math-agents/blob/f91a0502e4303451bc6983d34c94885e440968e7/VERIFY.md#L117-L119) provides the false-step route used in #279726.

See the [project README](../README.md) for prior work, full credits and scope. These files are evidence for review. Official decisions are recorded by Left to Solve.
