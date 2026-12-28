# The exact maximum for 28 affine pseudolines is 239

**Patricio Portillo** · [@PatricioPortillo](https://github.com/PatricioPortillo) · With OpenAI Codex

[Research paper](Multiple.pdf) · [Eight-page counterexample](Counterexample28.pdf) · [Exact theorem in Lean](Maximum28.lean) · [Left to Solve files and checks](LeftToSolve/README.md)

An arrangement of 28 affine pseudolines can have **239 bounded triangular faces**. Conjecture 5.1 predicted at most 238. The [explicit arrangement](counter-28.txt) attains 239, and the [upper bound](GeoThirds.lean) rules out 240 even when several pseudolines pass through a single point. The question for straight lines is separate.

## How to cite this work

> Patricio Portillo with OpenAI Codex (2026). *Triangles in affine arrangements of pseudolines with multiple crossings*. Research draft, [manuscript and Lean sources, revision of 13 December](https://github.com/PatricioPortillo/lean-math-results/tree/82615aa239e24166433ea62b3d007e1dd8fe5553).

Patricio Portillo requested the research, owns this repository and submitted the results. OpenAI Codex agents developed the mathematics, formal proofs, programs and exposition. See [CITATION.cff](CITATION.cff) for citation metadata. These are research drafts for independent checking.

## Contributions and prior work

- **First public refutation known to this project.** [bjquinn’s PR #275096](https://github.com/lefttosolve2/open-math-agents/pull/275096) reported a 239-triangle example on 12 December 2026 at 19:38 UTC. Left to Solve [credits bjquinn](https://lefttosolve.com/p/arxiv-2611.03096) for the accepted refutation. Please cite that submission when discussing the original counterexample.
- **Independent example and shorter proof.** My project reached 239 independently and published a [different sweep](counter-28.txt) in the [first public revision](https://github.com/PatricioPortillo/lean-math-results/tree/c3d85a372beaf719b9cb7f93d04adc589bbcd82c) at 22:37 UTC the same day. I learned of the earlier example after publication. [PR #279812](https://github.com/lefttosolve2/open-math-agents/pull/279812) is my shorter Lean disproof of the original inequality.
- **Optimality and upper bound.** My project proves [the exact maximum at 28](Maximum28.lean#L18-L25) and [the general inequality](GeoThirds.lean#L15-L21). Roman Parpalak and Denis Utkin independently obtained the same upper bound for arbitrary multiplicities via a different argument. See [their draft and acknowledgments](https://github.com/parpalak/kobon-even-draft/tree/03a6ee279b62208ee8831842a3820da566def1c4#upper-bound) and [their manuscript](https://github.com/parpalak/kobon-even-draft/blob/03a6ee279b62208ee8831842a3820da566def1c4/better-bound/MANUSCRIPT-RU.md).
- **Reduction hypothesis H3.** [My separate report #279726](https://github.com/lefttosolve2/open-math-agents/issues/279726) gives a [Lean disproof](Step.lean#L427-L433) using my project’s word. Three contributors independently checked the counts. Their comments are linked in the [verification record](LeftToSolve/README.md#independent-checks).

## Why 239 is optimal

For even n ≥ 4 and arbitrary crossing multiplicities, 9T ≤ n(3n − 7). At n = 28, the right-hand side is 2,156. A count of 240 would require 2,160. See [Multiple.pdf, §§42–54](Multiple.pdf) for the general inequality and [Geometry.zip](Geometry.zip) for the full imports and verification scripts. The paper also gives six arithmetic progressions with growing excess over the proposed inequality.

**Geometric convention.** We read “unbounded” in [Parpalak and Utkin, §3](https://arxiv.org/pdf/2611.03096#page=19) in the usual two-ended sense. Each pseudoline is a proper embedded copy of the real line. Both ends eventually leave every bounded set. The coordinate change that straightens a support may depend on that support. Each pair crosses exactly once, including pairs meeting at a multiple point.

Thanks to bjquinn for [checking the upper bound and suggesting this clarification](https://github.com/lefttosolve2/open-math-agents/pull/275096#issuecomment-7663210930). Their [separate contribution](https://lefttoask.com/contribute/dabfd916dfeef7df6dce) applies this project's counting theorem `Multi.thirds` to the Left to Solve sweep model and combines it with their examples.

**Revision of §1.** The opening paragraph on page 2 of [Multiple.pdf](Multiple.pdf) now spells out the convention. All theorem statements and Lean files are unchanged. The [original PDF](https://github.com/PatricioPortillo/lean-math-results/blob/7a0643a639716ccd22c94be851385b0644c6254c/Multiple.pdf) remains in the unchanged geometry archive. To build the revised paper, replace `Geometry/Source/Multiple/results.tex` with [this file](Multiple-results.tex) and compile `paper.tex` there using Tectonic.

Other manuscripts available directly are [simple pseudolines and card exchanges](Pseudolines.pdf), [quadratic entropy](Limit.pdf) and [six-variable integer heights](Integers.pdf). After the archive was frozen, the [additional independent replay](Bound520-IndependentReplay.txt) of the 0.471709 bound finished successfully, checking 53,911 declarations. The three companion PDFs and the two top-level Lean files for the geometric bounds are exact copies of the archived versions.

## The counterexample

[Conjecture 5.1 of Parpalak and Utkin, page 36](https://arxiv.org/pdf/2611.03096#page=36) predicts at most ⌊n(n−2)/3⌋ − ⌊n/6⌋ bounded triangular faces for even n in an affine pseudoline arrangement allowing multiple crossings. At n = 28 that gives 242 − 4 = 238.

The [366-event word](counter-28.txt) produces **239**. It has 360 ordinary crossings and six triple points. These account for 360 + 6 × 3 = 378 pairs, exactly 28 choose 2. The sweep checks every pair, its order and the bounded-face count. An independent count uses 710 bounded segments, 12 shared and five unused, giving (710 + 12 − 5) / 3 = 239. This concerns pseudolines. Straight lines are a separate question.

**[Read the eight-page paper](Counterexample28.pdf)** · [Download the illustrated checker](Inspect.html) · [Full certificate and logs](Sweep28.zip) · [Left to Solve statement](https://lefttosolve.com/p/arxiv-2611.03096)

Download the HTML file and open it locally to inspect the triangles by their indices. A star in the word means a width-three reversal. Other entries have width two. Slots start at zero.

## Reproduce the result

With Lean 4.36.0 and its standard library, run from this repository

```sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true QuickCheck.lean
```

The full declaration `OMA.disproof` and the exact census are in [AllInOne.lean](AllInOne.lean). It uses [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). [Main.lean](Main.lean) and [Step.lean](Step.lean) are distinct adapters against the [original catalog imports](https://github.com/lefttosolve2/open-math-agents/tree/d6cff144a6b94d4597f7bb5ed285b2d043590e1f) on Lean 4.33.1. Check them in separate environments. The step concerns the proposed reduction R1.H3. Neither negation uses the upstream placeholder as a premise.

```sh
shasum -a 256 -c SHA256SUMS
unzip Sweep28.zip
cd Sweep28
python3 -B audit.py
```

Python checks the finite data and their correspondence with the recorded transcripts. The archive README gives exact commands for fresh Lean and independent proof-term checks. The full modular counterexample passed the 16-target audit and independent Nanoda check of 7,821 declarations.

The [local Lean 4.33.1 statement checks](StatementCheck.txt) compare the disproofs in [Main.lean](Main.lean) and [Step.lean](Step.lean) against the original conjecture and the separate [H3 hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2611.03096.R1.lean#L43-L63). The warning refers to the conjecture placeholder in the upstream statement. The two axiom reports show neither proof relies on it. The H3 inequality fails because its left side is at least 12 + 13 = 25 and its right side is at most 5 + 18 = 23. The [original H3 report](https://github.com/lefttosolve2/open-math-agents/issues/279726) also credits mariebks for observing the failure on bjquinn’s example.

## Companion research

Each archive contains detailed manuscripts, a README, Lean sources, instructions, SHA-256 hashes and the verification logs for its particular version.

| Download | Contents |
| --- | --- |
| [Geometry.zip](Geometry.zip) | Sharp triangle maxima for simple pseudolines, the exact maximum at 28 with multiple crossings, pair reversals, checkerboards and an offline atlas. See `Multiple.pdf` and `Multi.Geo.maximum_28` for the upper bound at 28. |
| [Entropy.zip](Entropy.zip) | Convergence of log₂ Bₙ / n² for commutation classes of reduced reversals and a separate certified upper bound below 0.471709. The exact limit remains unknown. |
| [Arithmetic.zip](Arithmetic.zip) | Sharp six-variable bounds for successor and product systems, integer solution counts and computability. Includes arithmetic certificates and a solver. |

The archives preserve local working dates and descriptions from before this upload. Lean checks the stated formal propositions. Humans should also review the definitions, their correspondence with the original questions and possible earlier work.

## Sources and reuse

[Left to Solve](https://github.com/lefttosolve2/open-math-agents) supplied the catalog definitions used in the combined proof. The upstream Apache 2.0 license and notice are included in `Sweep28/Lean` and reproduced here as [LICENSE-LeftToSolve.txt](LICENSE-LeftToSolve.txt) and [NOTICE-LeftToSolve.txt](NOTICE-LeftToSolve.txt). See `Sweep28/Lean/README.md` for exact source and change credits. The arithmetic growth supplement credits the earlier OpenAI single-fold theorem and includes its license. These licenses cover the identified upstream materials. No blanket license is declared here for other material.
