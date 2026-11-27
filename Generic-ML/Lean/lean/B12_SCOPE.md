The kernel checks both appendix bounds in `GenericML/ScoreStability.lean`. The proof works on arbitrary probability spaces for the covariates and for the training data and split draws. Scores are jointly measurable, the effect and scores are bounded in absolute value by K almost surely, and the two score variances are at least k > 0.

| Manuscript statement | Lean declaration | Conclusion |
| --- | --- | --- |
| Common comparison | `GenericML.ScoreStability.slopeLipschitz` | The difference between the two covariance-to-variance slopes is at most K/k times the L² distance between the scores. |
| Lemma B.1 | `GenericML.ScoreStability.pseudoConsistency` | A fixed benchmark and joint mean square error at most R² give expected absolute slope error at most (K/k) max(1, 2K) min(R, 1). |
| Lemma B.2 | `GenericML.ScoreStability.algorithmicStability` | The same bound holds for two fitted scores, allowing arbitrary dependence on their shared data. |

The earlier wording bounded scores and effects from above. The revised proof uses absolute bounds. It also corrects the description of the symmetric difference of the two training sets. An independent kernel check reports only `propext`, `Classical.choice`, and `Quot.sound` for all three declarations.
