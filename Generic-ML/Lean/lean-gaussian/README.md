# Gaussian approximation for split-sample and block least squares

This package proves the Gaussian results in Appendices D and J. The conditional row law may vary with training data, and the number of independent blocks may be random. The proofs use the fixed-dimensional convex-set approximation for sums of independent scores and the Gaussian boundary estimates in the pinned ProbabilityApproximation release. The [coverage map](../lean/STATEMENTS.md) identifies the declarations for the revised paper.

From this directory, fetch the pinned dependencies and check the declarations.

```sh
../replication/fetch_lean_cache.sh
lake build
lake env lean CheckAxioms.lean > axioms.txt
python3 ../replication/check_axioms.py axioms.txt CheckAxioms.lean
```

The accompanying main project under `../lean` uses its own pinned toolchain. Mathematical dependencies are described in `../lean/D1_SCOPE.md`.
