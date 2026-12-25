# Validation

The combined Knot Remanence package built successfully in Lean 4.36.0
(8,975 Lake jobs), including Challenge.lean and Solution.lean. The three
theorem declarations selected in comparator.json were checked with
#print axioms; each depends only on propext, Classical.choice and Quot.sound.
The standalone Mathlib-only Challenge contains the three intended proof
holes. The formalization.yaml passes the v0.4 schema.

The analytic Intrexagon source previously passed Palomar's mechanical
preflight in its separate package. The original comparator proof also
passed default and paranoid Lean kernel replays before the module
migration. These prior checks do not replace the combined Palomar preflight.

The original proof source is retained under Proof/. The provenance manifests
record the module conversions, import visibility and compatibility settings.
Only Mathlib is an explicit Lake dependency.

## Reproduce

With the pinned Lean toolchain and Lake manifest:

    lake exe cache get
    lake build
    lake comparator

The GitHub workflow runs the pinned Palomar mechanical verifier. Use the run
whose head commit matches the candidate. A successful action is a preflight,
not registry publication or human editorial review.
