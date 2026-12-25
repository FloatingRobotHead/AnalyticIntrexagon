# Knot Remanence

Three theorems about inscribed polygons in real-analytic knots in ℝ³. A regular real-analytic knot here is an embedded, real-analytic parametrization of a circle with nowhere-vanishing derivative.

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

### Analytic Intrexagon theorem

Every nontrivial regular real-analytic knot K in ℝ³ contains six distinct points in cyclic order such that joining consecutive points, including the last to the first, gives an embedded hexagonal trefoil of either handedness. Nontrivial means that K is not ambient isotopic to a round circle.

### 4d-vertex theorem

Let d ≥ 1 be an integer and v be a finite-type (Vassiliev) invariant of oriented knots of order at most d, taking values in an arbitrary abelian group. If K is a regular real-analytic oriented knot in ℝ³ with v(K) ≠ v(unknot), then K contains an embedded inscribed polygon P with n vertices, where 3 ≤ n ≤ 4d, such that v(P) ≠ v(unknot). Moreover, one can successively insert one new point of K into P in cyclic order to obtain an embedded inscribed polygon with every larger number of vertices. All of these polygons have the same oriented ambient-isotopy type as P and remain distinguished from the unknot by v.

### Comparator theorem

Let d ≥ 1 be an integer and v be a finite-type (Vassiliev) invariant of oriented knots of order at most d, taking values in an arbitrary abelian group. Let K and L be regular real-analytic oriented knots in ℝ³, neither contained in an affine plane, with v(K) ≠ v(L). For any fixed orientation-preserving homeomorphism from the parameter circle of K to that of L, one can choose exactly 4d distinct points on K in cyclic order. Joining consecutive points on K, and separately joining their prescribed partners on L, including both closing edges, produces embedded polygons P and Q satisfying v(P) ≠ v(Q). The correspondence is fixed before the points are chosen.

The Vassiliev order condition used in the last two theorems is the vanishing of the alternating sum of the invariant over all 2^(d+1) signed resolutions of a smooth periodic immersion with exactly d+1 ordinary transverse double points, for sufficiently small support widths and then sufficiently small transverse displacements, whenever all the resolved curves are embeddings. Oriented knot invariants are invariant under ambient isotopy and orientation-preserving changes of parametrization.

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
