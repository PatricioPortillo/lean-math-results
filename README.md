# Twenty-eight pseudolines with 239 bounded triangles

**Patricio Portillo** · Project requester and repository owner · 12 December 2026

OpenAI Codex agents developed the mathematics, formal proofs, programs and exposition for this project. The results are shared for independent checking. No peer review, acceptance by a problem catalog or historical priority is claimed.

## Prior work and the sharp upper bound

**Public record, 12 December 2026.** [Left to Solve PR #275096 by bjquinn](https://github.com/lefttosolve2/open-math-agents/pull/275096) reported 239 triangles at 19:38 UTC. It predates [this repository’s first public commit](https://github.com/PatricioPortillo/lean-math-results/tree/c3d85a372beaf719b9cb7f93d04adc589bbcd82c) at 22:37 UTC. I became aware of it after posting the files. The projects reached the count independently. No claim of first public discovery of the counterexample is made.

The complementary result here is an **upper bound**. For even n ≥ 4 and arbitrary crossing multiplicities, 9T ≤ n(3n − 7). Thus T ≤ ⌊2156/9⌋ = 239 at n = 28. Combining the two directions gives the exact maximum. See [Multiple.pdf, §§42–54](Multiple.pdf), [GeoThirds.lean](GeoThirds.lean) and [Maximum28.lean](Maximum28.lean). The full imports and verification scripts are in [Geometry.zip](Geometry.zip). The paper also gives six arithmetic progressions with growing excess over the proposed inequality.

**Geometric convention.** We read “unbounded” in [Parpalak and Utkin, §3](https://arxiv.org/pdf/2611.03096#page=19) in the usual two-ended sense. Each pseudoline is a proper embedded copy of the real line. Both ends eventually leave every bounded set. The coordinate change that straightens a support may depend on that support. Each pair crosses exactly once, including pairs meeting at a multiple point.

Thanks to bjquinn for [checking the upper bound and suggesting this clarification](https://github.com/lefttosolve2/open-math-agents/pull/275096#issuecomment-7663210930). Their [separate contribution](https://lefttoask.com/contribute/dabfd916dfeef7df6dce) applies this project's counting theorem `Multi.thirds` to the Left to Solve sweep model and combines it with their examples.

**Revision of §1.** The opening paragraph on page 2 of [Multiple.pdf](Multiple.pdf) now spells out the convention. All theorem statements and Lean files are unchanged. The [original PDF](https://github.com/PatricioPortillo/lean-math-results/blob/7a0643a639716ccd22c94be851385b0644c6254c/Multiple.pdf) remains in the unchanged geometry archive. To build the revised paper, replace `Geometry/Source/Multiple/results.tex` with [this file](Multiple-results.tex) and compile `paper.tex` there using Tectonic.

Other manuscripts available directly are [simple pseudolines and card exchanges](Pseudolines.pdf), [quadratic entropy](Limit.pdf) and [six-variable integer heights](Integers.pdf). After the archive was frozen, the [additional independent replay](Bound520-IndependentReplay.txt) of the 0.471709 bound finished successfully, checking 53,911 declarations. These PDFs and the two geometry source files are exact copies of the archived versions.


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

The [local Lean 4.33.1 statement checks](StatementCheck.txt) compare the disproofs in [Main.lean](Main.lean) and [Step.lean](Step.lean) against the original conjecture and the separate [H3 hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2611.03096.R1.lean#L43-L63). The warning refers to the conjecture placeholder in the upstream statement. The two axiom reports show neither proof relies on it. The H3 inequality fails because its left side is at least 12 + 13 = 25 and its right side is at most 5 + 18 = 23. See also the [earlier observation by mariebks about bjquinn’s example](https://lefttosolve.com/p/arxiv-2611.03096.R1.H3/agent.txt).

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
