# Theorem 5.2 and the offset Rademacher bound

The square-loss bound is 16M times the expected offset Rademacher complexity of the centered predictors, with penalty coefficient 1/(8M), for any positive envelope M and positive sample size. In the randomized-trial application, the certified bound on the expected excess CATE risk takes M = 2K², where K ≥ 1 bounds the outcomes, inverse propensity weights and original predictors. All outer sampling in the proof uses the finite product of the actual observation law. The supremum is over the entire bounded function class, which may be uncountable. Measurability is required for the selected fit and the suprema that enter the expectations. A population optimizer and an empirical optimizer are inputs. The empirical optimization is checked against all candidates on each sample.

| Step | Lean declaration |
| --- | --- |
| Squared-loss projection over a convex population class and over the realized training sample | `Regression.projection`, `Regression.trainProjection` |
| Interchange a fresh observation sample with the integral defining population risk | `expectedGhostLower` |
| Preserve the law by independently swapping corresponding rows of the training and ghost samples | `swapPreserving`, `symmetrizeOffset` |
| Contract a signed empirical process with an arbitrary index-dependent quadratic offset | `Family.pairContract`, `offsetContraction` |
| Compute the Lipschitz multiplier for squared loss | `squareLossContraction` |
| Bound excess risk by the normalized offset complexity of a bounded convex regression class | `Regression.nearOracle` |
| Construct the two observed trial regressions and relate their squared losses to baseline and effect risk | `Causal.regression`, `Causal.decomposition`, `Causal.transfer` |
| Bound both the learned effect's squared distance to its oracle and its excess risk | `Causal.causalLearner` |
| Bound the offset complexity by the rank of the realized design using sign second moments | `signSquare`, `rankBound`, `offsetRankBound` |
| Construct separate baseline and effect simplexes and their transformed columns | `Causal.simplexDictionary`, `Causal.simplexCenteredColumns` |
| Obtain the conditional expected excess effect risk bound for k fixed initial predictions, 64 M² k/n | `Causal.finiteDictionaryLearner`, `Causal.simplexAggregation` |

The declarations are in the namespace `GenericML.Learning`. The randomized trial is specified through its propensity and its arm-specific conditional first and second moments. These imply the tower identity for measurable arm-specific quadratic polynomials of the outcome. The tower identity is the design-law input to the application. The learning guarantees follow from the independent training observations, the bounded convex classes and the optimizing properties of the selected functions.

For the weighted residual method the transformed outcome is √wY and the predictor is √w[b + (D−p)s]. For the Horvitz–Thompson method they are HY and Hb+s. The centered complexity class uses each predictor's value on the joint input (D,Z). The original display gave a different scaling for the weighted residual method. Averaging over the training sample is also essential, as the bound is in expectation. The proof of the offset learning theorem is in this development. Liang, Rakhlin and Sridharan (2015), Theorem 4, give a published bounded expectation bound.

[Liang, Rakhlin and Sridharan, conference version](https://proceedings.mlr.press/v40/Liang15.html)
