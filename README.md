# A finite certificate for randomized star search

[Zenodo archive](https://doi.org/10.5281/zenodo.25835564)

**Independent preprint · 2026-12-30** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

An alternative proof of the known answer to [Kao–Reif–Tate, SODA 1993, Conjecture 4.1, p. 446](https://srtate.github.io/publications/1993-CowPath-SODA.pdf#page=6), proved in general by [Kao–Ma–Sipser–Yin, Theorem 3.3](https://arxiv.org/pdf/cs/0101028#page=9). For each integer w≥2, one searcher starts at the common origin and receives no feedback before detection. With arbitrary randomization, the least C allowing a single finite A with E T_j(d)≤Cd+A for all fixed rays j and distances d>0 is 1+(2/w) min_{r>1}(1+…+r^{w−1})/log r, attained by SmartCow. Temporary register overwrites allow exchange, deletion or promotion on a finite grid instead of an infinite optimizer and an advance test. Separately, for a uniform ray and independent distance of density proportional to h^(−α) on [1,D], α>0 and D>1, the minimum of E[T/h] is attained by a finite schedule and every reduced deterministic minimizer is cyclic. Compare [Ma–Yin, §7 Discussion, p. 9](https://arxiv.org/pdf/2610.10253#page=9). No priority claim.

[Kao–Reif–Tate，SODA 1993，第 446 页猜想 4.1](https://srtate.github.io/publications/1993-CowPath-SODA.pdf#page=6) 已知答案的另一证明。一般解见 [Kao–Ma–Sipser–Yin，定理 3.3](https://arxiv.org/pdf/cs/0101028#page=9)。对每个整数 w≥2，单人自共端点出发，发现前无反馈，允许任意随机化。对所有预先固定的射线 j 和距离 d>0，以同一有限常数 A 满足 E T_j(d)≤Cd+A 的最小 C 为 1+(2/w) min_{r>1}(1+…+r^{w−1})/log r，由 SmartCow 达到。用临时覆写和有限网格上的交换、删除或提升，替代无限最优解及推进倍数检验。另证射线均匀、独立距离在 [1,D] 上密度正比于 h^(−α)（α>0，D>1）时，E[T/h] 的最小值由有限扫描取得，且每个约化确定性最优扫描均循环。对照 [Ma–Yin，第 9 页 §7 Discussion](https://arxiv.org/pdf/2610.10253#page=9)。不主张首次。

## Verification

Lean 4.36.0 with compiled Mathlib. With LEAN_PATH set and nonempty, sh verify.sh uses lean on PATH; otherwise it uses lake env lean. It then runs python3 check.py. The first branch was tested: 17 standard-axiom reports and exact rational regressions. TeX is built separately. Star.sortFamily assumes a nonempty finite family with Repairs closure. Star.existsRoot proves existence; Star.uniformCertificate gives one minimizing ratio for all competing coefficients admitting the finite grid witnesses. Repair comparisons, the strict gap, lag sums, phase integral and coefficient extraction are checked. Trajectories, expectations, witness construction, register closure, cyclic assignment, phase law, uniqueness, complexity and the full bounded-prior theorem remain on paper.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Kao, Reif and Tate · SODA 1993, 441–447, Conjecture 4.1](https://srtate.github.io/publications/1993-CowPath-SODA.pdf#page=6)
- [Duke · SODA proceedings record](https://scholars.duke.edu/publication/795361)
- [Kao, Reif and Tate · Information and Computation 131 (1996), 63–79](https://srtate.github.io/publications/1996-CowPath.pdf)
- [Kao, Ma, Sipser and Yin · SODA 1994, 372–381; Journal of Algorithms 29 (1998), 142–164 · arXiv numbering: Fact 4 and Thms 3.3–3.4](https://arxiv.org/pdf/cs/0101028#page=9)
- [Ma and Yin · On the Cyclic Assumption of the Cow-Path Search Algorithm, arXiv:2610.10253v1 · Propositions 1–3, §6 (unbounded prior), Appendix A](https://arxiv.org/pdf/2610.10253)
- [Ma and Yin · p. 9, §7 Discussion: bounded truncation question and the cyclic assumption in Schuierer’s argument](https://arxiv.org/pdf/2610.10253#page=9)
- [Schuierer · Freiburg TR 111, abstract on bounded distances](https://tr.informatik.uni-freiburg.de/1998/Report111/index.html)
- [Kao and Littman · Algorithms for Informed Cows](https://cdn.aaai.org/Workshops/1997/WS-97-10/WS97-10-009.pdf)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
