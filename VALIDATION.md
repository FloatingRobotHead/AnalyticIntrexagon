# Validation

This is the combined Knot Remanence submission candidate. Its three statements
are listed in comparator.json. The standalone Mathlib-only Challenge compiled
with Lean 4.36.0; formalization.yaml passed the v0.4 schema. The Challenge is
expected to contain exactly three proof holes, one for each target theorem.

The analytic Intrexagon source was previously built and passed Palomar's
mechanical preflight as a separate submission. The original 4d/comparator
development also compiled with Lean 4.36.0, and the comparator's exported
proof passed default and paranoid Lean kernel replays. The three final theorem interfaces were also elaborated together against the
original verified developments, and each reported only propext,
Classical.choice and Quot.sound. These are checks of the source developments
and interfaces, not a report of a successful combined submission preflight. The combined module migration and verification must
pass before submitting this candidate.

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
not registry publication or human mathematical review.
