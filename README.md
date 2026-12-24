# The analytic Intrexagon theorem

Every nontrivial regular real-analytic knot in three-dimensional Euclidean space contains six distinct points in cyclic order whose consecutive straight segments, including the closing segment, form an embedded trefoil of either handedness.

**Authors:**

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

The proof uses the fixed-return construction. The six vertices lie on the
original knot. Regularity means that the derivative never vanishes;
nontriviality means that the knot is not ambient isotopic to a round circle.

[Challenge.lean](Challenge.lean) gives the standalone statement using only
Mathlib. [Solution.lean](Solution.lean) proves that statement from the
[analytic development](Proof/Intrexagon/FixedReturn/Conclusion.lean).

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
