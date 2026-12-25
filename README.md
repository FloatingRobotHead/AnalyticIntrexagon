# Knot Remanence

## Theorems

### Analytic Intrexagon theorem

Every nontrivial regular real-analytic knot in ℝ³ contains six distinct points in cyclic order whose consecutive straight chords form an embedded hexagonal trefoil of either handedness.

### 4d-vertex theorem

If a regular real-analytic knot is distinguishable from the unknot by a Vassiliev invariant of order at most d, where d ≥ 1, then one can choose at most 4d points on the knot whose consecutive straight chords form an embedded polygon distinguishable from the unknot by that same invariant. Successive insertions of original knot points preserve the polygon’s oriented knot type for every larger vertex count.

### Comparator theorem

If two nonplanar, regular real-analytic knots are distinguishable by a Vassiliev invariant of order at most d, where d ≥ 1, then, for any fixed orientation-preserving homeomorphism between their parameter circles, one can choose exactly 4d corresponding points on each knot whose consecutive straight chords form embedded polygons distinguishable by that same invariant.

## Authors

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

[Challenge.lean](Challenge.lean) contains the three statements and their definitions, importing only Mathlib. [Solution.lean](Solution.lean) proves them.

## Development and use of AI

The initial concept came from a biological collaboration in which we investigated how frequently inscribed hexagonal trefoils appear in knots, with the goal of developing methods to identify knotting in cellular genomes. As part of this work, we searched online knot databases and found that every nontrivial knot we examined contained an inscribed hexagonal trefoil. We then used Claude Fable, ChatGPT Astra 6.2, and ChatGPT Astra 6.3 to develop proofs and formalize them in Lean. We combined arguments by the authors and ChatGPT to create the final results.
