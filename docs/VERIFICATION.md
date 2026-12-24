# Verification guide for Paper V

Run `sh verify.sh` from the repository root. To check only the distributed files, run `sha256sum -c SHA256SUMS`. The manifest covers every tracked file except itself.

## Guide to the Lean proofs

The structural layer has 58 named theorems in Base, Sets, Degree, Forward, Sharp, Components, Extremal and Boundary. The finite vertex set is a duplicate-free list. Simple requires zero diagonal and zero or one arc per ordered pair. Acyclicity uses a topological ordering. Maximum gives the largest induced acyclic order a, so the minimum feedback number is N minus a. Trim removes all isolated bidirected triangles, recording their number q and the remainder R. Tiles describes a disjoint union of digons and pairs of bidirected triangles joined by exactly one arc.

* Sharp.full proves 9N ≤ 14a + 2M + q without an arc cap. Equality holds exactly when Tiles holds on R.
* Sharp.capped gives the deficit inequality and equality criterion under M ≤ 2N.
* Sharp.boundary supplies the maximum and the exhaustive trim, with the feasible deficit bounds.
* Sharp.Examples.attain constructs equality examples for all nonnegative D and L with L ≤ 2D when the order is free. Here D = 2N − 3k and L = 2N − M.

Blocks contains the four recovered original block lemmas. Arithmetic retains eleven earlier lemmas, and Extension retains eleven referee lemmas. Audit.lean prints axiom dependencies. The only permitted dependencies are propext, Quot.sound and Classical.choice. See evidence/axioms.txt for each declaration.

The representation bounds, the asymptotic arguments and the correspondence between the concrete graph and the abstract block equations rely on written proofs. The audit applies to the Lean statements. It does not establish priority or certify the whole manuscript.

## Finite checks

The C++ programs independent.cpp and finite.cpp check the structural claims and earlier arguments on small digraphs. The Python checks cover block and path constructions, packing, budget inequalities and variants. See evidence/replay.txt for totals, including the 65-vertex example. These tests supplement the proofs. The original and reviewer checks are included for reproducibility. No external papers or referee PDFs are redistributed.

