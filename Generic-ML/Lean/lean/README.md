# Checking the proofs

The main package uses Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The fixed-dimensional Gaussian approximation in Appendix D uses a second package built with Lean 4.32.0. Each package has a Lean toolchain file and a Lake manifest that pins its dependencies.

From the `Generic-ML/Lean/` directory, with elan installed, check the main results and inspect the dependencies that Lean's kernel reports for each declaration.

```sh
cd lean
../replication/fetch_lean_cache.sh
lake build
lake env lean CheckAxioms.lean > axioms.txt
python3 ../replication/check_axioms.py axioms.txt CheckAxioms.lean
```

For the Gaussian arguments in Appendices D and J, change to `lean-gaussian/` and run the same fetch, build and audit commands. The latter project imports the formal Gaussian boundary estimate and provides the triangular-array central limit theorem, the fixed-dimensional uniform weak law for the empirical regression moments, sandwich consistency, the observed OLS linearization, and the passage from regular training samples to the joint law.

For this revision, the kernel reports cover 109 declarations in the main package and 53 in the Gaussian package. Across these declarations Lean reports only `propext`, `Classical.choice` and `Quot.sound`. The coverage check matches every numbered statement in `../GenericML.tex` with the declarations listed in the statement inventory and the audit. Run `python3 replication/check_statement_coverage.py` from `Generic-ML/Lean/` to repeat it. Every statistical hypothesis is part of a declaration.

[Main kernel audit](../replication/results/lean_axioms.txt) · [Gaussian kernel audit](../replication/results/gaussian_lean_axioms.txt) · [Statement inventory](STATEMENTS.md) · [Appendix D dependencies](D1_SCOPE.md) · [Causal learning](5_2_SCOPE.md) · [Stability](B12_SCOPE.md)
