import OracleScoreCurve
import Mathlib.Logic.Equiv.Fin.Basic

/-! The grid of a finite vector of paths reads every coordinate at every
time node. A single flat index presents that joint vector to the Gaussian
finite-dimensional limit theory. -/
open Set Filter MeasureTheory
open DRSelection.IntervalPaths DRSelection.GaussianDyadic
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.VectorIntervalGrid

/-- Use the Borel sets of the uniform topology on the vector path space. -/
noncomputable instance (priority := 1100) vectorPathMeasurable (d : ℕ) : MeasurableSpace (Fin d → Path) := borel _
noncomputable instance vectorPathBorel (d : ℕ) : BorelSpace (Fin d → Path) := ⟨rfl⟩

noncomputable def unpack (d m : ℕ) (q : Fin (d*(32^m+1))) : Fin d × Fin (32^m+1) :=
  finProdFinEquiv.symm q

noncomputable def read (d m : ℕ) (z : Fin d → Path) (q : Fin (d*(32^m+1))) : ℝ :=
  z (unpack d m q).1 (node m (unpack d m q).2)

noncomputable def extend (d m : ℕ) (v : Fin (d*(32^m+1)) → ℝ) (c : Fin d) : Path :=
  Bootstrap.extendGrid (cell m) (fun j => v (finProdFinEquiv (c,j)))

theorem project_apply (d m : ℕ) (z : Fin d → Path) (c : Fin d) :
    extend d m (read d m z) c = project m (z c) := by
  ext t
  change z (unpack d m (finProdFinEquiv (c,cell m t))).1
    (node m (unpack d m (finProdFinEquiv (c,cell m t))).2) = _
  simp [unpack,project,Bootstrap.extendGrid,Bootstrap.readGrid]

theorem read_lipschitz (d m : ℕ) : LipschitzWith 1 (read d m) := by
  apply LipschitzWith.mk_one
  intro x y
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  exact (BoundedContinuousFunction.dist_coe_le_dist _).trans (dist_le_pi_dist x y (unpack d m i).1)

theorem extend_lipschitz (d m : ℕ) : LipschitzWith 1 (extend d m) := by
  apply LipschitzWith.mk_one
  intro x y
  apply (dist_pi_le_iff dist_nonneg).2
  intro c
  apply ((Bootstrap.extendGrid_lipschitz (cell m)).dist_le_mul _ _).trans
  simpa using (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).2
    (fun j : Fin (32^m+1) => dist_le_pi_dist x y (finProdFinEquiv (c,j)))

theorem grid_error_subset (d m : ℕ) (z : Fin d → Path) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ < dist z (extend d m (read d m z))) :
    ∃ c, δ < dist (z c) (project m (z c)) := by
  by_contra! every
  exact (not_lt_of_ge ((dist_pi_le_iff hδ).2 (fun c => (project_apply d m z c) ▸ every c))) h

noncomputable def vectorEmbed (d : ℕ) (f : Fin d → C(Interval,ℝ)) (c : Fin d) : Path := embed (f c)

theorem vectorEmbed_continuous (d : ℕ) : Continuous (vectorEmbed d) :=
  continuous_pi fun i => continuous_embed.comp (continuous_apply i)

theorem target_grid_tendsto (d : ℕ) (g : Fin d → C(Interval,ℝ)) :
    Tendsto (fun m => extend d m (read d m (vectorEmbed d g))) atTop (𝓝 (vectorEmbed d g)) := by
  apply tendsto_pi_nhds.mpr
  intro c
  simpa only [project_apply,vectorEmbed] using IntervalPaths.target_grid_tendsto (g c)

theorem target_grid_tail (d : ℕ) (ν : Measure (Fin d → C(Interval,ℝ))) [IsProbabilityMeasure ν]
    (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun m => (ν.map (vectorEmbed d)).real {z | δ < dist z (extend d m (read d m z))}) atTop (𝓝 0) := by
  let F (m : ℕ) (z : Fin d → C(Interval,ℝ)) := dist (vectorEmbed d z) (extend d m (read d m (vectorEmbed d z)))
  have lim : ∀ᵐ z ∂ν, Tendsto (fun m => F m z) atTop (𝓝 (0:ℝ)) :=
    ae_of_all _ (fun z => by simpa only [F,dist_self] using (tendsto_const_nhds (x:=vectorEmbed d z)).dist (target_grid_tendsto d z))
  have con m : Continuous (fun z => extend d m (read d m z)) := (extend_lipschitz d m).continuous.comp (read_lipschitz d m).continuous
  have hm m : Measurable (F m) := ((vectorEmbed_continuous d).dist ((con m).comp (vectorEmbed_continuous d))).measurable
  have h := (tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) lim) δ hδ
  have ht := (ENNReal.tendsto_toReal (a:=0) (by simp)).comp h
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [ENNReal.toReal_zero] using ht)
  intro m
  have hE : MeasurableSet {z | δ < dist z (extend d m (read d m z))} :=
    measurableSet_lt measurable_const (continuous_id.dist (con m)).measurable
  rw [map_measureReal_apply (vectorEmbed_continuous d).measurable hE]
  apply measureReal_mono (μ:=ν)
  intro x hx
  change δ ≤ dist (F m x) 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact le_of_lt hx

end DRSelection.VectorIntervalGrid
