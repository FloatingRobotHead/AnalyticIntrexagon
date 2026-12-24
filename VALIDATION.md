# Validation

Fresh local checks on December 24, 2026:

- `lake build` completed successfully with the pinned Lean 4.36.0 toolchain
  and dependency manifest (8,231 build jobs).
- `#print axioms PalomarAnalytic.analytic_intrexagon` reported only
  `propext`, `Classical.choice`, and `Quot.sound`.
- The Challenge and Solution have identical definitions and theorem statements.
- The metadata passes the v0.4 schema; its abstract and 22-author list match
  the README, with Gabriel Galileo Aiden first.
- All 369 Lean source files meet the module-header and file-size requirements.

The proof package retains the 367 local modules imported by the analytic
fixed-return conclusion. The source hashes and migration details are recorded
in [source-migration.json](provenance/source-migration.json). Reversing those
recorded adaptations recovers the original sources apart from blank lines:
module wrappers, import visibility, two explicit Mathlib imports, and one
real-valued type annotation. The theorem statements and mathematical arguments
are unchanged.

## Palomar preflight

The [Palomar preflight workflow](https://github.com/FloatingRobotHead/AnalyticIntrexagon/actions/workflows/palomar.yml)
runs the pinned official verifier at each main-branch commit. Use the run whose
head commit matches the submission. Its report is the evidence for the full
mechanical preflight; the local checks above are separate from that report.

## Reproduce

Use the pinned Lean toolchain and Lake manifest:

```sh
lake exe cache get
lake build
lake comparator
```

The full comparator requires a supported bubblewrap environment. The GitHub
workflow supplies Palomar's standard verification environment. Preflight does
not register a result or perform Palomar's editorial review.
