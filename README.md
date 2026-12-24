# Knot Remanence

Three results on inscribed polygons in regular real-analytic knots in three-dimensional space: the analytic Intrexagon theorem, the 4d-vertex theorem, and the comparator theorem.

**Authors**

- Gabriel Galileo Aiden
- Aviva Presser Aiden
- Erez Lieberman Aiden
- Jessica Alsing
- Jason Cantarella
- Vinícius Contessoto
- Gabrielle S. Dewson
- Olga Dudchenko
- Victoria Flores
- Dreyanah Fox
- Dimos Gkountaroulis
- Isha Kalpaguri
- Angel Mendieta
- Guy Nir
- Ronaldo J. Oliveira
- José N. Onuchic
- Ashna Shrestha
- Aditi Singh
- De Witt L. Sumners
- Yu-Hsiu Wang
- David Weisz
- Katharine Yao

## Theorems

1. **Analytic Intrexagon.** Every nontrivial regular real-analytic knot contains six points in cyclic order whose consecutive chords form an embedded trefoil of either handedness.

2. **4d-vertex theorem.** If a finite-type invariant of order at most d, with d ≥ 1, distinguishes a regular real-analytic knot from the unknot, there is an embedded inscribed polygon with at most 4d vertices distinguished from the unknot by that same invariant. Successive insertions of one original point give embedded polygons of the same oriented knot type for every larger vertex count.

3. **Comparator theorem.** Given two regular real-analytic knots not contained in affine planes, a fixed orientation-preserving homeomorphism of their parameter circles, and a finite-type invariant of order at most d, with d ≥ 1, distinguishing them, there are exactly 4d corresponding vertices on each knot whose inscribed polygons are embedded and are distinguished by the same invariant.

The finite-type invariants take values in arbitrary abelian groups and use the oriented singular-knot resolution convention in the Lean statements.

[Challenge.lean](Challenge.lean) contains the three statements and their definitions, importing only Mathlib. [Solution.lean](Solution.lean) proves them.

## Development and use of AI

The initial concept came from a biological collaboration in which we investigated
how frequently inscribed hexagonal trefoils appear in knots, with the goal of
developing methods to identify knotting in cellular genomes. As part of this
work, we searched online knot databases and found that every nontrivial knot
we examined contained an inscribed hexagonal trefoil. We then used Claude
Fable, ChatGPT Astra 6.2, and ChatGPT Astra 6.3 to develop proofs and formalize
them in Lean. Early versions combined arguments by the authors and ChatGPT.
In later work, we used ChatGPT to develop substantive mathematical proofs
and formalize them. OpenAI Codex assisted with this submission package.
The comparator proof was completed using ChatGPT with the existing 4d formalization.
