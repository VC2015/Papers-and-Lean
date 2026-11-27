import OracleCoordinate
import VectorIntervalGrid
import JointCenteredTarget

/-! For a finite vector of scores, control of each sample path suffices to
control the distance to its grid reconstruction. The limiting grid law,
however, must use a single observation for all coordinates and all times.
This yields their joint covariance, even when some coordinates coincide. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.Empirical
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointScore

variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {d : ℕ} {p : Fin d → ℕ}

noncomputable def ordinaryPaths (P : Measure S) [IsProbabilityMeasure P]
    (G : (c : Fin d) → OracleCoordinate (p c) S P) (W : ℕ → O → S)
    (n : ℕ) (o : O) (c : Fin d) : Path :=
  oracleEmpiricalPath P (G c).eval (G c).K (G c).bound W n o

/-- This characterization includes mixed coordinates, repeated thresholds,
and singular covariance matrices. -/
noncomputable def OracleMarginals (P : Measure S) [IsProbabilityMeasure P]
    (G : (c : Fin d) → OracleCoordinate (p c) S P) (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) : Prop :=
  ∀ (k : ℕ) (c : Fin k → Fin d) (t : Fin k → Interval),
    (ν : Measure (Fin d → C(Interval,ℝ))).map (fun u j => u (c j) (t j)) =
      (jointGridLaw P (fun j => (G (c j)).eval (t j)) (fun j => (G (c j)).measurable (t j))
        (fun j => (G (c j)).lp (t j)) : Measure _)

theorem oracle_marginals_exist (P : Measure S) [IsProbabilityMeasure P]
    (G : (c : Fin d) → OracleCoordinate (p c) S P) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧ OracleMarginals P G ν :=
  joint_curve_target P (fun c => (G c).eval) (fun c => (G c).measurable) (fun c => (G c).lp)
    (fun c => 8*((G c).L*(G c).T)^2+2*(G c).B^2*(G c).M) (fun c => (G c).increment)

theorem ordinary_vector_grid_approx (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : (c : Fin d) → OracleCoordinate (p c) S P) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    let F := ordinaryPaths P G W
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real
      {o | δ ≤ dist (VectorIntervalGrid.extend d m (VectorIntervalGrid.read d m (F n o))) (F n o)} < η := by
  intro F
  let e := η/((d:ℝ)+1)
  have he : 0<e := div_pos hη (by positivity)
  let E := fun (c : Fin d) (m n : ℕ) => {o : O | δ/2 ≤ dist (project m (F n o c)) (F n o c)}
  have component (c : Fin d) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real (E c m n)<e :=
    oracleCurve_grid_approx μ P W mW ind law (G c).θ (G c).box (G c).curve.continuous
      (G c).a (G c).b (G c).D (G c).Y (G c).hD (G c).hY (G c).meas (G c).L (G c).B
      (G c).M (G c).hL (G c).hB (G c).hM (G c).lip (G c).jump (G c).stripBound (G c).K (G c).bound (half_pos hδ) he
  have cost : (d:ℝ)*e < η := by
    have iden : ((d:ℝ)+1)*e=η := by dsimp [e]; field_simp
    linarith
  filter_upwards [Filter.eventually_all.mpr component] with m hm
  filter_upwards [Filter.eventually_all.mpr hm] with n hn
  have cover : {o : O | δ ≤ dist (VectorIntervalGrid.extend d m (VectorIntervalGrid.read d m (F n o))) (F n o)} ⊆
      ⋃ c, E c m n := by
    intro o ho
    let z := F n o
    let g := VectorIntervalGrid.extend d m (VectorIntervalGrid.read d m z)
    change δ ≤ dist g z at ho
    rw [dist_comm] at ho
    obtain ⟨c,hc⟩ := VectorIntervalGrid.grid_error_subset d m z (half_pos hδ).le ((half_lt_self hδ).trans_le ho)
    apply mem_iUnion.mpr
    refine ⟨c,?_⟩
    change δ/2 ≤ dist (project m (z c)) (z c)
    rw [dist_comm]
    exact hc.le
  calc
    _ ≤ μ.real (⋃ c, E c m n) := measureReal_mono cover
    _ ≤ ∑ c, μ.real (E c m n) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d, e := Finset.sum_le_sum (fun c _ => (hn c).le)
    _ = (d:ℝ)*e := by simp
    _ < η := cost

/-- For any continuous Gaussian target with the indicated joint marginals,
the finite vector of centered scores converges in the supremum norm in the
Hoffmann–Jørgensen sense. The joint law can be shared with a multiplier
process built from the same scores. -/
theorem joint_oracle_hj (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : (c : Fin d) → OracleCoordinate (p c) S P) (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)))
    (marg : OracleMarginals P G ν) (test : (Fin d → Path) →ᵇ ℝ) :
    let νpath := (ν : Measure (Fin d → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed d)
    Tendsto (fun n => OuterWeak.upper μ (fun o => test (ordinaryPaths P G W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) ∧
    Tendsto (fun n => OuterWeak.lower μ (fun o => test (ordinaryPaths P G W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) := by
  let F := ordinaryPaths P G W
  let ψ := fun (m : ℕ) (j : Fin (d*(32^m+1))) =>
    (G (VectorIntervalGrid.unpack d m j).1).eval (node m (VectorIntervalGrid.unpack d m j).2).val
  have mg (m j) : Measurable (ψ m j) := (G _).measurable _
  have h2 (m j) : MemLp (ψ m j) 2 P := (G _).lp _
  have hRead (m : ℕ) : Measurable (VectorIntervalGrid.read d m) := (VectorIntervalGrid.read_lipschitz d m).continuous.measurable
  have sample (m n : ℕ) : Measurable (VectorIntervalGrid.read d m ∘ F n) :=
    CLT.measurable_scaledGridSum (fun i => jointRow P (ψ m) ∘ W i)
      (fun i => (measurable_jointRow P (ψ m) (mg m)).comp (mW i)) n
  have hEmbed := VectorIntervalGrid.vectorEmbed_continuous d
  let target := ν.map hEmbed.measurable.aemeasurable
  apply OuterWeak.hj_from_finite_grids (fun _ => ⟨μ,inferInstance⟩) F target (fun m => d*(32^m+1))
    (VectorIntervalGrid.read d) (VectorIntervalGrid.extend d) hRead
    (fun m => (VectorIntervalGrid.extend_lipschitz d m).continuous) sample _ _ _ test
  · intro m
    have eq : target.map (hRead m).aemeasurable = jointGridLaw P (ψ m) (mg m) (h2 m) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map (hRead m) hEmbed.measurable).trans
        (marg _ (fun j => (VectorIntervalGrid.unpack d m j).1) (fun j => (node m (VectorIntervalGrid.unpack d m j).2).val))
    rw [eq]
    exact joint_grid_clt μ P W mW ind law _ (mg m) (h2 m)
  · have inj : Function.Injective (VectorIntervalGrid.vectorEmbed d) := by
      intro x y e
      funext c
      exact isometry_embed.injective (congrFun e c)
    have hr := (hEmbed.measurableEmbedding inj).measurableSet_range
    filter_upwards [ae_map_mem_range _ hr (ν : Measure (Fin d → C(Interval,ℝ)))] with z hz
    obtain ⟨g,rfl⟩ := hz
    exact VectorIntervalGrid.target_grid_tendsto d g
  · intro δ η hδ hη
    exact ordinary_vector_grid_approx μ P W mW ind law G hδ hη

/-- A single, tight, continuous Gaussian law describes the joint ordinary
limit over all score coordinates and all thresholds. Its covariance is
determined by the joint data row used to form their population means. -/
theorem joint_oracle_fclt (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : (c : Fin d) → OracleCoordinate (p c) S P) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧ OracleMarginals P G ν ∧
      ∀ test : (Fin d → Path) →ᵇ ℝ,
        let νpath := (ν : Measure (Fin d → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed d)
        Tendsto (fun n => OuterWeak.upper μ (fun o => test (ordinaryPaths P G W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => test (ordinaryPaths P G W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) := by
  obtain ⟨ν,tight,marg⟩ := oracle_marginals_exist P G
  exact ⟨ν,tight,marg,joint_oracle_hj μ P W mW ind law G ν marg⟩

end DRSelection.JointScore
