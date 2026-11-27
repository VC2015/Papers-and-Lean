import ScoreCovariates
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ScoreCovariates
variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {d : ℕ} {p : Fin d → ℕ}

/-- A finite union bounds the reconstruction error on the whole product space.
Each component may have its own source of stochastic equicontinuity. -/
theorem grid_approx_of_components (μ : Measure O) [IsProbabilityMeasure μ] (F : ℕ → O → Fin d → Path)
    (approx : ∀ c (ε γ : ℝ), 0 < ε → 0 < γ → ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      μ.real {o | ε ≤ dist (project m (F n o c)) (F n o c)} < γ)
    {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real
      {o | δ ≤ dist (VectorIntervalGrid.extend d m (VectorIntervalGrid.read d m (F n o))) (F n o)} < η := by
  let e := η/((d:ℝ)+1)
  have he : 0<e := div_pos hη (by positivity)
  let E := fun (c : Fin d) (m n : ℕ) => {o : O | δ/2 ≤ dist (project m (F n o c)) (F n o c)}
  have component (c : Fin d) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real (E c m n)<e :=
    approx c _ _ (half_pos hδ) he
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

/-- Square-integrable extra covariate moments require no uniform bound.
Their centered row sums share the same mixed finite-dimensional Gaussian law
with every threshold score taken on the same observations. -/
theorem ordinary_to (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : (c : Fin d) → Coordinate (p c) S P) (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)))
    (marg : Marginals P G ν) (test : (Fin d → Path) →ᵇ ℝ) :
    let νpath := (ν : Measure (Fin d → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed d)
    Tendsto (fun n => OuterWeak.upper μ (fun o => test (fun c => (G c).empirical W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) ∧
    Tendsto (fun n => OuterWeak.lower μ (fun o => test (fun c => (G c).empirical W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) := by
  let F := fun n o c => (G c).empirical W n o
  let ψ := fun (m : ℕ) (j : Fin (d*(32^m+1))) =>
    (G (VectorIntervalGrid.unpack d m j).1).eval (node m (VectorIntervalGrid.unpack d m j).2).val
  have mg (m j) : Measurable (ψ m j) := (G _).measurable _
  have h2 (m j) : MemLp (ψ m j) 2 P := (G _).lp _
  have hRead (m : ℕ) : Measurable (VectorIntervalGrid.read d m) := (VectorIntervalGrid.read_lipschitz d m).continuous.measurable
  have grid (m n : ℕ) : VectorIntervalGrid.read d m ∘ F n =
      CLT.scaledGridSum (fun i => jointRow P (ψ m) ∘ W i) n := by
    funext o j
    exact (G _).empirical_apply W n o _
  have sample (m n : ℕ) : Measurable (VectorIntervalGrid.read d m ∘ F n) := by
    rw [grid]
    exact CLT.measurable_scaledGridSum _ (fun i => (measurable_jointRow P (ψ m) (mg m)).comp (mW i)) n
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
    apply (joint_grid_clt μ P W mW ind law _ (mg m) (h2 m)).congr
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (fun f => μ.map f) (grid m n).symm
  · have inj : Function.Injective (VectorIntervalGrid.vectorEmbed d) := by
      intro x y e
      funext c
      exact isometry_embed.injective (congrFun e c)
    have hr := (hEmbed.measurableEmbedding inj).measurableSet_range
    filter_upwards [ae_map_mem_range _ hr (ν : Measure (Fin d → C(Interval,ℝ)))] with z hz
    obtain ⟨g,rfl⟩ := hz
    exact VectorIntervalGrid.target_grid_tendsto d g
  · intro δ η hδ hη
    exact grid_approx_of_components μ F (fun c _ _ hε hγ => (G c).empirical_approx μ W mW ind law hε hγ) hδ hη

end DRSelection.ScoreCovariates
