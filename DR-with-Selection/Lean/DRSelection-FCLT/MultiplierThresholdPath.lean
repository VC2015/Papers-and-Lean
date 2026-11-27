import IntervalPaths
import ThresholdAlgorithm

/-! The observed outcome generates one threshold step path per observation.
With the data held fixed, the bootstrap is a finite sum of these bounded
paths with coefficients measurable in the Gaussian multipliers. -/
open MeasureTheory ProbabilityTheory Set Finset Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap
open DRSelection.Inference DRSelection.Inference.GridConsistency
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ThresholdLimit

noncomputable def stepPath (x : ℝ) : Path := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
  (fun t => if x ≤ t.val.val then (1:ℝ) else 0) 1 (fun t => by dsimp only; split_ifs <;> norm_num)

noncomputable def multiplierPath {V : Type*} {n : ℕ} (Y b : Fin n → ℝ) (w : Fin n → V → ℝ) (v : V) : Path :=
  ∑ i, (Real.sqrt n * (n:ℝ)⁻¹ * (w i v - (n:ℝ)⁻¹ * ∑ l, w l v) * b i) • stepPath (Y i)

theorem multiplierPath_apply {V : Type*} {n : ℕ} (Y b : Fin n → ℝ) (w : Fin n → V → ℝ) (v : V) (t : Time) :
    multiplierPath Y b w v t = centered Y b w t.val.val v := by
  rw [centered_eq_root_increment]
  simp only [multiplierPath,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,
    DRSelection.Inference.increment,←mul_assoc,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : Y i ≤ t.val.val
  · simp [cut,stepPath,h]
  · simp [cut,stepPath,h]

theorem measurable_multiplierPath {V : Type*} [MeasurableSpace V] {n : ℕ}
    (Y b : Fin n → ℝ) (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i)) :
    Measurable (multiplierPath Y b w) := by
  let fn : (Fin n → ℝ) → Path := fun z => ∑ i,
    (Real.sqrt n * (n:ℝ)⁻¹ * (z i - (n:ℝ)⁻¹ * ∑ l, z l) * b i) • stepPath (Y i)
  have hc : Continuous fn := by unfold fn; fun_prop
  exact hc.measurable.comp (measurable_pi_lambda _ mw)

noncomputable def gridMarked {S : Type*} (Y b : S → ℝ) (m : ℕ) (j : Fin (32^m+1)) (s : S) :=
  if Y s ≤ (node m j).val.val then b s else 0

set_option maxHeartbeats 1300000 in
theorem fixed_grid_mark_limit {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (mw : ∀ i, Measurable (W i)) (same : ∀ i, IdentDistrib (W i) (W 0) μ μ)
    (law : IdentDistrib (W 0) id μ P) (Y b : S → ℝ) (hY : Measurable Y) (mb : Measurable b)
    {B : ℝ} (hb : ∀ s, |b s| ≤ B)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) (m : ℕ)
    (L : Measure C(Interval,ℝ)) [IsProbabilityMeasure L]
    (lawGrid : ∃ hV : Matrix.PosSemidef (popCov P (gridMarked Y b m)),
      L.map (fun f j => f (node m j).val) = gridGaussianLaw hV.sqrt) :
    VanishesInOuterProbability (fun _ => μ) (fun n d =>
      lawGap (Q n) (readGrid (node m) ∘ multiplierPath (sampleY W Y n d) (sampleY W b n d) (w n))
        ((L.map embed).map (readGrid (node m)))) := by
  let ψ := gridMarked Y b m
  have hψ (j : Fin (32^m+1)) : Measurable (ψ j) := mb.ite (measurableSet_le hY measurable_const) measurable_const
  have h2 (j : Fin (32^m+1)) : MemLp (ψ j) 2 P := by
    apply (memLp_const (μ := P) B).mono (hψ j).aestronglyMeasurable
    filter_upwards with s
    by_cases h : Y s ≤ (node m j).val.val
    · simpa [ψ,gridMarked,h,Real.norm_eq_abs] using (hb s).trans (le_abs_self B)
    · simp [ψ,gridMarked,h]
  let f (n : ℕ) (d : O) := observed W ψ n d
  have mf (n : ℕ) (j : Fin (32^m+1)) (i : Fin n) : Measurable (fun d => f n d j i) := (hψ j).comp (mw i.val)
  have fit : TendstoInMeasure μ (fun n d => meanSqError (f n d) (observed W ψ n d)) atTop 0 := by
    intro ε hε
    simp [f,meanSqError,avg_eq,dist_self,not_le.mpr hε]
  obtain ⟨hV,hCLT⟩ := iid_fitted_grid_multiplier_limit μ P W ind same law ψ hψ h2 f mf fit Q w hw hi hN
  obtain ⟨_,hlaw⟩ := lawGrid
  have hlaw' : (L.map embed).map (readGrid (node m)) = gridGaussianLaw hV.sqrt :=
    (Measure.map_map (readGrid_lipschitz (node m)).continuous.measurable measurable_embed).trans hlaw
  have heq (n : ℕ) (d : O) : readGrid (node m) ∘ multiplierPath (sampleY W Y n d) (sampleY W b n d) (w n) =
      (fun v j => Real.sqrt n * DRSelection.Inference.increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v) (f n d j)) := by
    funext v j
    exact (multiplierPath_apply _ _ _ _ _).trans (centered_eq_root_increment _ _ _ _ _)
  simp only [heq,hlaw']
  exact hCLT

end DRSelection.ThresholdLimit
