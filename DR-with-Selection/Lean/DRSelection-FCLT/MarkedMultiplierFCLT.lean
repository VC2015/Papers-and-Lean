import MultiplierThresholdPath
import ThresholdEquicontinuity
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.Inference
open DRSelection.Inference.GridConsistency
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

/-- Conditional functional central limit theorem for a fixed bounded marked
threshold with Gaussian multipliers, centered as in Algorithm 3.2. The target
is a probability law on continuous functions whose finite grid laws have the
population covariance of the marked scores. Its inclusion into the space of
all bounded paths is the same inclusion used for the empirical process. -/
theorem marked_multiplier_fclt {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i))
    (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (Y b : S → ℝ) (hY : Measurable Y) (mb : Measurable b) {B M : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s, |b s| ≤ B)
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (Y ⁻¹' Ioo l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (L : Measure C(Interval,ℝ)) [IsProbabilityMeasure L]
    (lawGrid : ∀ m, ∃ hV : Matrix.PosSemidef (popCov P (gridMarked Y b m)),
      L.map (fun f j => f (node m j).val) = gridGaussianLaw hV.sqrt) :
    VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
      (multiplierPath (sampleY W Y n d) (sampleY W b n d) (w n)) (L.map embed)) := by
  let X (n : ℕ) (d : O) := multiplierPath (sampleY W Y n d) (sampleY W b n d) (w n)
  have hX (n : ℕ) (d : O) (h : BLTest Path) : AEStronglyMeasurable (fun v => h.test (X n d v)) (Q n) :=
    (h.lip.continuous.measurable.comp (measurable_multiplierPath _ _ (w n) (hw n))).aestronglyMeasurable
  letI : IsProbabilityMeasure (L.map embed) := isProbabilityMeasure_map measurable_embed.aemeasurable
  apply feasible_bounded_process_limit (fun _ => μ) Q (L.map embed) X X hX hX
    (fun m => 32^m+1) node cell
    (fun m => fixed_grid_mark_limit μ P W ind mw same law Y b hY mb hb Q w hw hi hN m L (lawGrid m))
  · intro δ hδ κ hκ η hη
    have hy := joint_uniform_grid_approximation μ P W mw ind same law Y hY strips Q w hw hi hN
      (sampleY W b) (fun n i => mb.comp (mw i.val)) hB (fun n d i => hb _) δ (κ*η) hδ (mul_pos hκ hη)
    have dyadic := (Nat.tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (32:ℕ))).eventually hy
    obtain ⟨m,hp,hs⟩ := ((((target_grid_tail L δ hδ).eventually_lt_const hκ)).and dyadic).exists
    refine ⟨m,?_,?_⟩
    · refine (measureReal_mono (μ := L.map embed) (fun z hz => ?_)).trans hp.le
      exact (grid_error_exceeds_iff (node m) (cell m) z hδ.le).2 hz
    filter_upwards [hs] with n hn
    refine (measureReal_mono (μ := μ.prod (Q n)) (fun p hp => ?_)).trans hn.le
    obtain ⟨t,ht⟩ := hp
    refine ⟨t.val.val,t.val.property,?_⟩
    simpa only [X,multiplierPath_apply,node_cell_anchor] using ht
  · intro ε hε
    simp [dist_self,not_lt.mpr hε.le,measureReal_empty]

end DRSelection.ThresholdLimit
