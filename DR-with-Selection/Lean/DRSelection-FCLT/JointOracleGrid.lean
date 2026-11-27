import VectorIntervalGrid
open MeasureTheory ProbabilityTheory Set Filter Finset
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.OracleBootstrap DRSelection.VectorIntervalGrid
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap

/-- Each observation's multiplier is shared by all coordinates and all
thresholds, preserving every sample cross-covariance in the grid law. -/
noncomputable def jointPathSum {k n : ℕ} {V : Type*} (f : Fin k → Fin n → Path)
    (w : Fin n → V → ℝ) (v : V) (c : Fin k) : Path := pathSum (f c) w v

theorem measurable_jointPathSum {k n : ℕ} {V : Type*} [MeasurableSpace V] (f : Fin k → Fin n → Path)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i)) : Measurable (jointPathSum f w) := by
  let F (z : Fin n → ℝ) (c : Fin k) : Path :=
    ∑ i, (Real.sqrt n * (n:ℝ)⁻¹ * (z i - (n:ℝ)⁻¹ * ∑ l, z l)) • f c i
  have hc : Continuous F := by unfold F; fun_prop
  exact hc.measurable.comp (measurable_pi_lambda _ mw)

/-- Conditional finite-dimensional convergence on the whole
coordinate-by-threshold grid, with its full centered covariance matrix. -/
theorem joint_finite_grid {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {k : ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (G : Fin k → S → Path) (mg : ∀ c t, Measurable (fun s => G c s t))
    (h2 : ∀ c t, MemLp (fun s => G c s t) 2 P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (m : ℕ) (L : Measure (Fin k → C(Interval,ℝ))) [IsProbabilityMeasure L]
    (lawGrid : ∃ hV : Matrix.PosSemidef (popCov P (fun j s =>
        G (unpack k m j).1 s (node m (unpack k m j).2))),
      L.map (fun g j => g (unpack k m j).1 (node m (unpack k m j).2).val) = gridGaussianLaw hV.sqrt) :
    VanishesInOuterProbability (fun _ => μ) (fun n d =>
      lawGap (Q n) (read k m ∘ jointPathSum (fun c (i : Fin n) => G c (W i.val d)) (w n))
        ((L.map (vectorEmbed k)).map (read k m))) := by
  let ψ := fun (j : Fin (k*(32^m+1))) (s : S) =>
    G (unpack k m j).1 s (node m (unpack k m j).2)
  let f (n : ℕ) (d : O) := observed W ψ n d
  have mf (n : ℕ) (j : Fin (k*(32^m+1))) (i : Fin n) : Measurable (fun d => f n d j i) :=
    (mg _ _).comp (mw i.val)
  have fit : TendstoInMeasure μ (fun n d => meanSqError (f n d) (observed W ψ n d)) atTop 0 := by
    intro ε hε
    simp [f,meanSqError,avg_eq,not_le.mpr hε]
  obtain ⟨hV,hCLT⟩ := iid_fitted_grid_multiplier_limit μ P W ind same law ψ (fun _ => mg _ _) (fun _ => h2 _ _)
    f mf fit Q w hw hi hN
  obtain ⟨_,hlaw⟩ := lawGrid
  have hlaw' : (L.map (vectorEmbed k)).map (read k m) = gridGaussianLaw hV.sqrt :=
    (Measure.map_map (read_lipschitz k m).continuous.measurable (vectorEmbed_continuous k).measurable).trans hlaw
  have heq (n : ℕ) (d : O) : read k m ∘ jointPathSum (fun c (i : Fin n) => G c (W i.val d)) (w n) =
      (fun v j => Real.sqrt n * DRSelection.Inference.increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v) (f n d j)) := by
    funext v j
    exact pathSum_increment _ _ _ _
  simp only [heq,hlaw']
  exact hCLT

end DRSelection.JointBootstrap
