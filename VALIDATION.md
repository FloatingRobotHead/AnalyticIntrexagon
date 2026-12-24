# Validation

This is a preparation draft until fresh compilation and Palomar preflight pass.

The source archive contains an earlier successful Lean 4.36.0 verification.
That historical result is not a validation of this modified submission package.

The package keeps only the 367 local modules imported by the fixed-return
conclusion. The migration script checked that removing the new module wrappers
recovers the original source text (apart from trailing whitespace).

## Reproduce

Use the pinned Lean toolchain and Lake manifest:

```sh
lake exe cache get
lake build
```

Run the pinned Palomar reusable workflow with comparator.json at the final
commit. A successful local build alone is not the full Palomar preflight.
