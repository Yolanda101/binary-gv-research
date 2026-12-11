# Binary Gilbert–Varshamov tightness

Does the largest asymptotic rate of a binary code with fixed relative distance $0<\delta<1/2$ equal $1-h_2(\delta)$? The unrestricted conjecture is **open**. The [research note](01-binary-gv/paper/Binary-GV-Research-Note.pdf) studies binary images of outer codes and gives finite examples, limits on specific construction guarantees, and results for random binary bases. The [LaTeX source](01-binary-gv/paper/Binary-GV-Research-Note.tex) contains the proofs and references.

[Download the complete research package](Binary-GV-Research.zip)

**Full English paper (11 December 2026):** [Projection Collisions and Distance Spectra in the Binary Gilbert–Varshamov Problem](01-binary-gv/paper/Binary-GV-Research-Note.pdf). The revised manuscript combines the full concatenation and random-ensemble proofs, the classification of simultaneously balanced lists, and the distance-layer, three-point, and Walsh-positivity results.

## Results to reproduce

| Binary length | Dimension | Minimum binary distance | Evidence |
|---:|---:|---:|---|
| 64 | 16 | 18 | The script enumerates all 65,535 nonzero words of an explicitly scaled Reed–Solomon code. Exactly one has weight 18. |
| 384 | 78 | At least 96 | The exact expected number of nonzero words below weight 96 is less than one. |
| 2048 | 392 | At least 512 | The exact expected number of nonzero words below weight 512 is less than one. |

For linear MDS outer codes over fields of size $q=2^m$, with $m,N\to\infty$, $N\le q$, and $K/N\to R\in(0,1)$, the paper computes the asymptotic mean low-weight count under independent coordinate scaling. Under independent uniform binary bases, the count divided by its expectation converges in probability to one above GV. When $N=q$, the proportion of bases meeting a fixed distance at rates strictly above GV is exponentially small. These estimates leave the existence of exceptional codes open.

## Simultaneous projection optima / 所有坐标投影同时最优

Appendix A of the [research note](01-binary-gv/paper/Binary-GV-Research-Note.pdf) gives the exact Walsh-square expansion for the weighted collision bound. It classifies all reduced balanced lists in dimension four and higher. The five four-bit words **1000, 0100, 0010, 0001, 1111** attain the individual collision minimum on every coordinate mask. This solution is unique up to coordinate flips and permutations. Four four-bit words cannot do this; for a fair mask their sharp optimum is 7/16.

附录给出 Walsh 精确分解、四比特五词构造及其唯一性，并说明为什么四词不能同时取等。运行 `make simultaneous` 可用纯整数穷举复算。这是有限结果，不解决渐近 GV 逆命题；附录的新结果尚未写入 Lean。

## Research update / 阶段进展

[Three-point and sphere-moment benchmarks](notes/GV-Converse-Benchmarks.md) gives the occupied-layer triple bound, a rate-0.18 construction that rules out a rate-blind counting cap, and a mutual-information refinement relative to the random spectrum. The exact 64-bit fixture has **569,344 ordered triples** of type `(24,24,30)`; run `make sphere-moments` to reproduce it.

阶段笔记梳理了三元组计数的局限、相对随机距离谱的互信息增量，以及固定阶球面矩的指数基准。二元 GV 的一般逆命题仍然开放。

## Reproduction

Run the commands from the repository root. The experiments use Make, Python 3.10 or later with the standard library, and a C++20 compiler.

```sh
make check
python3 -I -S GVWeightSpectrum.py --exact
```

The `spectrum` target runs [GVWeightSpectrum.py](GVWeightSpectrum.py) for the finite Reed–Solomon and elliptic-code experiments and compares the output with [expected.txt](expected.txt). The [C++ projection check](projection_check.cpp) runs under `make projection` and enumerates all binary codes of lengths 0 through 4. It checks projection collisions for 1,050,698 code–mask pairs and weighted collisions in 329,070 cases. Both checks run under `make check`.

To rebuild the paper, install pdfLaTeX and latexmk, then run `make paper`. The rebuilt PDF is written to `build/paper/Binary-GV-Research-Note.pdf`.

## Formal companion

[BinaryGV.lean](BinaryGV.lean) uses Lean's standard library. It contains proofs for the finite covering argument, projection-collision bounds with integer mask weights, a large projection fiber, arithmetic comparisons for the 64-symbol case, and the finite elliptic example's spectrum and minimum distance. The article supplies the proofs of the asymptotic random-ensemble results. The unrestricted asymptotic converse appears as the proposition `BinaryGilbert.AsymptoticGVTightness` and remains unproved.

The [toolchain pin](lean-toolchain) selects Lean 4.19.0. With that toolchain available through elan, run the kernel check locally with the command below.

```sh
make lean
```
