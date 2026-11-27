# Gaussian approximation in Appendices D and J

The common argument starts with independent evaluation blocks on a regular realization of the training information. Their scores may have different expectations. The sum of their expectations is zero at the population coefficient. The estimated residual sandwich also depends on the average outer product of the individual score means. This last term explains the additional drift condition for feasible studentization in Lemma J.1.

| Result | Public declaration | Starting point and conclusion |
| --- | --- | --- |
| Lemma D.1 | `RevisedD1.paperD1Gaussian`, `RevisedD1.paperD1Covariance` | The evaluation rows are conditionally iid. A third regressor moment and a conditional third error moment bound the score moment. Both Gaussian approximations and relative covariance consistency follow for the learned evaluation row law. |
| Lemma J.1 | `ObservedBlocks.Study.paperJObservedGaussian`, `ObservedBlocks.Study.paperJObservedCovariance` | The row-average Gram and score moments give uniform bounds over regular conditional laws. Integrating over the design gives the joint approximation. The oracle variant drops the drift requirement. |
| Proposition J.1 | `Village.ObservedStudy.paperVillageObservedR1`, `paperVillageObservedCorrectedR1` | Month-level bounds give the village score moments. The two conditional-mean drift bounds control the bias of the target contrast and the extra term in the village sandwich. |
| Corollary J.1 | `ComparisonFit.comparisonFitR1` | Small changes in the observed Gram matrix, normalized score sum and mean squared scores imply the same normal approximation for the reported fit. |

Prefix the names with `GenericML.`. Corollary J.1 is in the main Lean package. The other three results are in the Gaussian package.

The proof of Lemma J.1 begins with the observed rows. `ObservedBlocks.toRow` forms the block Grams, scores, pooled estimate and fitted residual scores. `BlockScore.primitiveScoreGaussian` derives identity covariance after whitening and bounds the Gaussian approximation error by a constant times the inverse square root of the number of blocks. A row-average moment bound gives weak laws for the Gram and the raw score second moment. `BlockSandwich.fittedMeat_concentrate` justifies replacing the population residuals by the fitted residuals. The software uses the dimension-dependent equivalence of the maximum-entry and Euclidean operator norms wherever the manuscript changes norms.

For Lemma D.1, `RevisedD1.residualThirdMoment` integrates the conditional third moment against the regressor law. The score second moment is formed after computing the residual, so the proof only needs the moments in the revised manuscript. The iid singleton specialization has identically zero mean-score drift. `GaussianOLS.splitStatisticLaw` and `GaussianOLS.independentTrialStatisticLaw` identify the law from an independent random partition with the joint law of the training and learned evaluation records.

The conditional statement controls the outer probability of a supremum over Borel convex sets. For every such set, its conditional probability is measurable and its integral over training records equals its marginal probability. The arbitrary index filter in the formal statements permits simultaneous uniformity over a family of data-generating laws.

The Gaussian package uses Lean 4.32.0, mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997`, and Asher Yan's ProbabilityApproximation v0.9.6 at revision `c89fba908a33ba741836407f43c67609e2d05279`. The latter supplies the convex-set normal approximation and the Gaussian shell bounds.

## Earlier joint-moment argument

| Step | Declaration or module | Mathematical content |
| --- | --- | --- |
| Regression score | `GaussianOLS.scoreLinearization`, `coefficientLinearization` | Exact sample normal equation and inverse Gram action. |
| Score moments | `GaussianOLSScoreMoment.standardizedScoreMoment` | An order `4+δ` moment of outcome and covariates bounds the order `2+η` moment of their residual product for `2η≤δ`. |
| Covariance | `GaussianOLS.whitenedInfluenceCovariance` | Coordinate second moments give the sandwich, and the symmetric inverse square root gives identity covariance for the standardized influence score. |
| Conditional weak law | `GaussianOLSLLN`, `GaussianOLSMoments` | Truncation of finite-`1+η`-moment variables gives a uniform weak law. The vector of all observed monomials of degree at most four determines the sample Gram and the actual fitted residual meat. |
| Matrix estimates | `MatrixStudentization`, `GaussianOLSMoments.estimatedPair_concentrate`, `relativeSandwich_concentrate` | Compact continuity at uniformly positive population matrices gives uniform convergence of the estimated pair and the relative sandwich. |
| Gaussian limit | `GenericMLGaussian.triangularIIDWeak` | For independent identically distributed observations within each row, expansion of the characteristic function through degree two and a bounded `2+η` moment give weak convergence to a standard Gaussian in fixed dimension via Lévy's continuity theorem. The row law may change with sample size. |
| Uniform convex sets | `GaussianOLS.convexErrorOfProkhorov`, `weakGaussianUniformConvex` | The Lévy–Prokhorov metric controls the mass of the enlarged and contracted regions. The two Gaussian shell bounds are simultaneous over Borel convex sets. |
| Studentization | `GaussianOLS.studentizedOLSConvexLimit` | Relative matrix perturbation acts on a tight standardized score. The probability of failure of the sample identity can be added regardless of the assigned statistic on those samples. Both population and residual-based variance standardizers are covered. |
| Changing row laws and training | `GaussianOLS.uniformFromSelections`, `conditionalRowFailure`, `mixRegularRows` | Uniformity over choices of regular conditional laws follows by selection. Integrating the conditional event bound adds at most the mass of irregular training samples. |

The finite-error theorem `GaussianOLS.studentizedConvexApproximation` specializes formal Bentkus and Ball bounds when the normalized independent scores admit third moments. The earlier joint moment hypothesis can imply only a `2+η` moment for a product score. The end-to-end proof under that hypothesis uses the characteristic-function argument. The main project's `GaussianOLSTruncation` module gives additional finite-sample bounds for clipping and centering at the square-root sample-size scale.

The declaration `uniformRegularNonsingular` controls measurable extensions on singular samples for either standardizer. It bounds singular empirical Gram matrices directly and bounds singular estimated sandwich matrices by using an open nonsingular neighborhood of the identity for the relative covariance.

For each fixed Borel convex region, its conditional probability is measurable in the training data. The uniform training-sample statement bounds the outer probability of a supremum, which also implies the corresponding ordinary probability bound when this supremum is measurable.
