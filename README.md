# From Directed Fixed-Length Cycles to Independent Set in Circle Graphs

**[Read the English paper (PDF)](paper.pdf)** · [LaTeX source](paper.tex) · [Lean 4 results](lean_proof/CF1399F/Top.lean) · [Cite this work](CITATION.cff)

[![DOI v1.0.1](https://zenodo.org/badge/DOI/10.5281/zenodo.25541346.svg)](https://doi.org/10.5281/zenodo.25541346) · [GitHub release v1.0.1](https://github.com/codexpaw/circle-graph-mis-fine-grained-complexity/releases/tag/v1.0.1) · [All archived versions](https://doi.org/10.5281/zenodo.25540503)

**Complexity:** the ordered DAG reduction takes O(n+m+q) time and space. Standard exact interval DP for N chords with distinct endpoints uses O(N²) time and O(N²) space; the paper gives a conditional near-quadratic time lower bound under the directed k-Cycle Hypothesis.

Research artifact for **maximum independent set in circle graphs**, also called the maximum noncrossing chord subset problem. The distinct-endpoint model is the one underlying [Codeforces 1399F, *Yet Another Segments Subset*](https://codeforces.com/contest/1399/problem/F).

An ordered DAG with (n) vertices, (m) edges and (q) reachability queries becomes an unweighted circle graph with (2n+m+8q) chords and an independent set of (n+2q) anchors. The optimum exceeds the anchor count by exactly one if and only if a query is reachable. A maximum set in a positive instance gives an original path. A port-split variant supplies a maximal independent set; each anchor crosses at most five nonanchors, and each nonanchor crosses at most two anchors.

Each color-coded round of **exact directed fixed-length cycle detection** reduces to one such instance. Under the directed (k)-Cycle Hypothesis, exact maximum independent set in the chord representation has no truly subquadratic algorithm, including on the port-split instances. The [paper](paper.pdf) states the computational model and gives the complete argument; the [corresponding Lean theorem](lean_proof/CF1399F/Top.lean) checks the finite constructions without assuming the hypothesis.

## Reproduce

Python 3.10+ and Lean 4.37.1 suffice. Lean uses its standard distribution only; the exact toolchain is in [lean-toolchain](lean_proof/lean-toolchain).

```sh
bash verify.sh
```

The script checks both chord layouts and runs the kernel audit. You can run the parts separately:

```sh
(cd lean_proof && lake build)
python3 -B cycle_reduction_check.py
python3 -B cycle_reduction_check.py --compact
```

Each Python mode checks 18,725 ordered-DAG/query instances and 210 colored-cycle cases. The compact mode also replays 120 port-split cases and both anchor-incidence bounds. The checks use a direct graph oracle on a subset and an exact interval oracle on every instance.

| Guarantee | Lean entry point |
|---|---|
| Integer endpoints, uniqueness, and alternating-endpoint geometry | [FiniteLayout.lean](lean_proof/CF1399F/FiniteLayout.lean) |
| Both exact optimum cases and original path witness | [Result.lean](lean_proof/CF1399F/Result.lean) |
| Actual colored rounds, splitting, linear size, and anchor bounds | [Top.lean](lean_proof/CF1399F/Top.lean) |

The audited theorems use `propext`, `Classical.choice`, and `Quot.sound`. The paper supplies the word-RAM cost analysis and the color-coding overhead; Python is a reference implementation and replay suite. Build the PDF locally with `tectonic --untrusted paper.tex`, or run `pdflatex -no-shell-escape paper.tex` twice.

## 中文摘要

有向无环图的任意一对指定点可达，当且仅当构造圆图的最大独立集比给定锚弦集恰好多 1。可从该独立集恢复原图的路径。线性规模归约把有向定长环判定的条件下界转到 **CF1399F／Yet Another Segments Subset／最大不相交线段子集** 的一般圆图模型。整数端点构造、路径见证、规模和锚弦交叉度已用 Lean 4 核验。

## Citation

Circle Graph MIS Research Project. (2026). *From Directed Fixed-Length Cycles to Independent Set in Circle Graphs* (v1.0.1). Zenodo. [DOI 10.5281/zenodo.25541346](https://doi.org/10.5281/zenodo.25541346).

Original archive:

Circle Graph MIS Research Project. (2026). *From Directed Fixed-Length Cycles to Independent Set in Circle Graphs* (v1.0.0). Zenodo. [DOI 10.5281/zenodo.25540504](https://doi.org/10.5281/zenodo.25540504).

## Credit and license

Research and artifacts: **Circle Graph MIS Research Project**, published by [codexpaw](https://github.com/codexpaw). OpenAI Codex, including Astra, assisted with algorithmic exploration, implementation, Lean proofs, and manuscript preparation. This preprint has not been peer reviewed.

Code (Lean, Python, and build/verification scripts) is [MIT](LICENSE). The paper, LaTeX source, schematic, and documentation are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSES.md](LICENSES.md) for the boundary.
