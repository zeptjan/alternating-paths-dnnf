# Paper V · DNNF size for alternating simple paths at exact feedback number

**zeptjan · Revision 3 · 24 December 2026 · Research manuscript**

[Read Paper V](paper/Paper-V.pdf) · [LaTeX source](paper/Paper-V.tex) · [Proof guide](docs/VERIFICATION.md) · [Verification transcript](evidence/replay.txt) · [Literature review](docs/Priority.pdf)

A directed graph has two terminals and arcs coloured zero or one. Some arcs can be switched on and off independently. Which settings leave a path between the terminals that alternates colours and never visits a vertex twice?

Paper V asks how many wires a decomposable negation normal form (DNNF) circuit needs to represent the answer for **all settings**. The parameter $k$ is the smallest number of vertices whose deletion breaks every directed cycle in the full graph, ignoring colours. Prescribing this minimum is different from giving a deletion budget.

## Main results

Write $N$ for the number of vertices and $M$ for the number of arcs. For the circuit results, $M < 2N$. Let $W(N,k)$ be the largest minimum DNNF wire count over the allowed graphs.

| Result | Statement | Where to read |
| --- | --- | --- |
| Theorem 1 | For $k \ge 1$ and sufficiently large $N/k$, some graphs require $(N/k)^{\Omega(k)}$ wires. | Sections 2–7 |
| Theorem 2 | For each fixed $0 < \varepsilon < 2/3$ and feasible $k \ge \varepsilon N$, the quantity $\log(2+W(N,k))$ has order $2N-3k$. | Sections 8–9 |
| Theorem 3 | A sharp inequality bounds the number of vertices outside isolated bidirected triangles. It holds at every arc density and characterises all equality cases. | Section 8, pages 8–11 |

The structural theorem can be read independently. If $B$ counts those outside vertices, then

$$B + 6(2N-M) \le 14(2N-3k).$$

A single new arc can join two isolated bidirected triangles. All six vertices then contribute to $B$, even though the minimum feedback number stays the same. Section 9 uses the inequality to bound how many arc variables can matter to a fixed terminal pair.

The general intermediate regime, including $k$ near $N/\log N$, remains open here. The circuit results concern DNNFs. They do not establish any separation of unrestricted complexity classes. Independent human review and publication priority remain open.

## Reproduce the checks

Use Linux with Lean 4.26.0 and its standard library, Python 3 with assertions enabled, g++ with C++17, sha256sum and diff. No Mathlib or third-party Python packages are required. From the repository root run

    sh verify.sh

This checks the distribution, compiles the Lean modules in a temporary directory, audits 84 named theorems and compares the computational results and axiom report with the saved logs. The 58 structural theorems include both directions of the equality classification. The circuit bounds and asymptotics rely on written proofs.

[Lean source](lean/) · [Axiom dependencies](evidence/axioms.txt) · [Python and C++ checks](checks/) · [Search records](search/)

To rebuild the manuscript without changing the distributed files, use pdfLaTeX with Latin Modern, TikZ and the other packages in the preamble.

    mkdir -p build
    pdflatex -halt-on-error -output-directory=build paper/Paper-V.tex
    pdflatex -halt-on-error -output-directory=build paper/Paper-V.tex

## Citation and licences

zeptjan (2026). *DNNF size for alternating simple paths at exact feedback number*. Paper V, Revision 3. Research manuscript. Please include the commit identifier used for verification.

[How to cite](CITATION.cff) · [Author and AI contributions](CONTRIBUTORS.md)

Copyright © 2026 zeptjan. The original manuscript, figures, LaTeX sources and review text are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0). Credit zeptjan, link to the [licence](https://creativecommons.org/licenses/by/4.0/) and indicate changes. The Lean, Python, C++ and shell code is covered by the [MIT licence](LICENSE-MIT). Third-party bibliographic material retains its own terms.
