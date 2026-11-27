import ScoreCurveGridLaw

open MeasureTheory ProbabilityTheory Filter
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.CLT
open scoped Topology
noncomputable section
open DRSelection.ScoreLimit
namespace DRSelection.JointScore
variable {W : Type*} [MeasurableSpace W] {k : ℕ}

/-- Center all entries of a finite observation vector at their population means. -/
noncomputable def jointRow (P : Measure W) (ψ : Fin k → W → ℝ)
    (w : W) (j : Fin k) : ℝ := ψ j w - ∫ u, ψ j u ∂P

theorem measurable_jointRow (P : Measure W) (ψ : Fin k → W → ℝ)
    (hψ : ∀ t, Measurable (ψ t)) :
    Measurable (jointRow P ψ) :=
  measurable_pi_lambda _ fun j => (hψ j).sub measurable_const

theorem jointRow_L2 (P : Measure W) [IsProbabilityMeasure P] (ψ : Fin k → W → ℝ)
    (hψ : ∀ t, Measurable (ψ t)) (hLp : ∀ t, MemLp (ψ t) 2 P)
    (j : Fin k) :
    MemLp (fun x : Fin k → ℝ => x j) 2 (P.map (jointRow P ψ)) := by
  apply (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable
    (measurable_jointRow P ψ hψ).aemeasurable).2
  exact (hLp j).sub (memLp_const _)

/-- Finite-dimensional centered Gaussian law with the score covariance. The
construction also covers repeated thresholds and singular covariance matrices. -/
noncomputable def jointGridLaw (P : Measure W) [IsProbabilityMeasure P] (ψ : Fin k → W → ℝ)
    (hψ : ∀ t, Measurable (ψ t)) (hLp : ∀ t, MemLp (ψ t) 2 P) : ProbabilityMeasure (Fin k → ℝ) :=
  populationGaussian (P.map (jointRow P ψ)) (jointRow_L2 P ψ hψ hLp)

theorem gridMoment_jointRow (P : Measure W) [IsProbabilityMeasure P] (ψ : Fin k → W → ℝ)
    (hψ : ∀ t, Measurable (ψ t)) (hLp : ∀ t, MemLp (ψ t) 2 P) :
    gridMoment (P.map (jointRow P ψ)) = GridConsistency.popCov P ψ := by
  funext j l
  change (∫ x, x j * x l ∂P.map (jointRow P ψ)) = _
  rw [integral_map (measurable_jointRow P ψ hψ).aemeasurable
    ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable]
  exact integral_centered_product P _ _ (hLp j) (hLp l)

theorem popCov_psd (P : Measure W) [IsProbabilityMeasure P] (ψ : Fin k → W → ℝ)
    (hψ : ∀ j, Measurable (ψ j)) (hLp : ∀ j, MemLp (ψ j) 2 P) :
    Matrix.PosSemidef (GridConsistency.popCov P ψ) := by
  rw [← gridMoment_jointRow P ψ hψ hLp]
  exact gridMoment_psd _ (jointRow_L2 P ψ hψ hLp)

private theorem equal_root_laws {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (heq : A = B) :
    gridGaussianLaw hA.sqrt = gridGaussianLaw hB.sqrt := by
  subst B
  rfl

theorem jointGridLaw_eq (P : Measure W) [IsProbabilityMeasure P] (ψ : Fin k → W → ℝ)
    (hψ : ∀ t, Measurable (ψ t)) (hLp : ∀ t, MemLp (ψ t) 2 P)
    (hV : Matrix.PosSemidef (GridConsistency.popCov P ψ)) :
    (jointGridLaw P ψ hψ hLp : Measure _) = gridGaussianLaw hV.sqrt :=
  equal_root_laws _ hV (gridMoment_jointRow P ψ hψ hLp)

/-- The population-centered observations converge jointly to the same grid law
that gives the finite-dimensional marginals of the continuous score target. -/
theorem joint_grid_clt {O : Type*} [MeasurableSpace O] (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure W) [IsProbabilityMeasure P] (X : ℕ → O → W) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (ψ : Fin k → W → ℝ)
    (hψ : ∀ t, Measurable (ψ t)) (hLp : ∀ t, MemLp (ψ t) 2 P) :
    Tendsto (scaledGridLaw μ (fun i => jointRow P ψ ∘ X i)
      (fun i => (measurable_jointRow P ψ hψ).comp (hX i))) atTop
      (𝓝 (jointGridLaw P ψ hψ hLp)) := by
  let row := jointRow P ψ
  have hr := measurable_jointRow P ψ hψ
  letI : IsProbabilityMeasure (P.map row) := isProbabilityMeasure_map hr.aemeasurable
  have hl (i : ℕ) : μ.map (row ∘ X i) = P.map row := by rw [← Measure.map_map hr (hX i),hlaw i]
  apply iid_grid_clt μ (P.map row) _ _ (hi.comp (fun _ => row) (fun _ => hr)) hl
    (jointRow_L2 P ψ hψ hLp)
  intro j
  rw [integral_map hr.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  change (∫ x, ψ j x - ∫ u, ψ j u ∂P ∂P) = 0
  rw [integral_sub ((hLp j).integrable (by norm_num)) (integrable_const _)]
  simp

end DRSelection.JointScore
