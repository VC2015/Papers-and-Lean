import ExtremalQR.PaperCriterion
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The random convexity argument in Theorem 4.1 only observes the
criterion on a countable set. The sample and limiting criteria can live
on different probability spaces. Finite-dimensional weak convergence
suffices to transfer any pathwise localization of the minimizers. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ExtremalQR.Extreme
noncomputable section

/-- Portmanteau for laws of selections (in particular, possibly nonunique
sample minimizers). For almost every limit path it suffices to test
deterministic sequences of sample paths along which each coordinate converges. -/
theorem selection_law_of_finite_tests {Ω Ω' V E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [PseudoMetricSpace V]
    [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    (P : ProbabilityMeasure Ω) (R : ProbabilityMeasure Ω')
    (X : ℕ → Ω → ℕ → V) (Y : Ω' → ℕ → V)
    (x : ℕ → Ω → E) (y : Ω' → E)
    (mx : ∀ n, AEMeasurable (x n) P) (my : AEMeasurable y R)
    (good : ℕ → Set Ω) (full : ∀ n, ∀ᵐ w ∂P.toMeasure, w ∈ good n)
    (finiteLaw : ∀ m (U : Set (Fin m → V)), IsOpen U →
      (R : Measure Ω') {w | (fun i : Fin m => Y w i) ∈ U} ≤
      liminf (fun n => (P : Measure Ω) {w | (fun i : Fin m => X n w i) ∈ U}) atTop)
    (stable : ∀ᵐ w ∂ R.toMeasure, ∀ (n : ℕ → ℕ) (u : ℕ → Ω), Tendsto n atTop atTop →
      (∀ j, u j ∈ good (n j)) →
      (∀ i, Tendsto (fun j => X (n j) (u j) i) atTop (𝓝 (Y w i))) →
      Tendsto (fun j => x (n j) (u j)) atTop (𝓝 (y w))) :
    Tendsto (fun n => P.map (mx n)) atTop (𝓝 (R.map my)) := by
  classical
  have opens (G : Set E) (op : IsOpen G) :
      (R : Measure Ω') (y ⁻¹' G) ≤ liminf (fun n => (P : Measure Ω) (x n ⁻¹' G)) atTop := by
    let bad (m : ℕ) : Set (Fin m → V) :=
      {a | ∃ n ≥ m, ∃ u ∈ good n, x n u ∉ G ∧ a = fun i : Fin m => X n u i}
    let U (m : ℕ) := (closure (bad m))ᶜ
    let S (m : ℕ) := {w | (fun i : Fin m => Y w i) ∈ U m}
    have inc : Monotone S := by
      intro m l h w hw contra
      let drop := fun (a : Fin l → V) (i : Fin m) => a (Fin.castLE h i)
      have cd : Continuous drop := continuous_pi fun i => continuous_apply _
      apply hw
      apply (closure_minimal (t := drop ⁻¹' closure (bad m)) ?_ (isClosed_closure.preimage cd)) contra
      rintro a ⟨n,hn,u,hu,hx,rfl⟩
      exact subset_closure ⟨n,h.trans hn,u,hu,hx,rfl⟩
    have cover : y ⁻¹' G ≤ᵐ[R.toMeasure] ⋃ m, S m := by
      filter_upwards [stable] with w hw
      intro hy
      by_contra hc
      have incl (m) : (fun i : Fin m => Y w i) ∈ closure (bad m) :=
        not_not.mp (fun hm => hc (mem_iUnion.mpr ⟨m,hm⟩))
      let r := fun m : ℕ => ((m:ℝ)+1)⁻¹
      have pos (m) : 0 < r m := inv_pos.mpr (by positivity)
      have pick (m) : ∃ n ≥ m, ∃ u ∈ good n, x n u ∉ G ∧
          dist (fun i : Fin m => X n u i) (fun i : Fin m => Y w i) < r m := by
        obtain ⟨a,⟨n,hn,u,hu,hx,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (incl m) (r m) (pos m)
        exact ⟨n,hn,u,hu,hx,by simpa [dist_comm] using ha⟩
      choose n hn u hu hx hd using pick
      have zero : Tendsto r atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have lim := hw n u (tendsto_atTop_mono hn tendsto_id) hu (fun i => by
        apply Metric.tendsto_nhds.mpr
        intro ε he
        filter_upwards [eventually_gt_atTop i,zero.eventually_lt_const he] with j hj hr
        exact ((dist_le_pi_dist _ _ (⟨i,hj⟩ : Fin j)).trans_lt (hd j)).trans hr)
      obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, x (n j) (u j) ∈ G from lim (op.mem_nhds hy)).exists
      exact hx j hj
    apply (measure_mono_ae cover).trans
    rw [inc.measure_iUnion]
    apply iSup_le
    intro m
    apply (finiteLaw m (U m) isClosed_closure.isOpen_compl).trans
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop m] with n hn
    apply measure_mono_ae
    filter_upwards [full n] with w hw
    intro h
    change x n w ∈ G
    by_contra hx
    exact h (subset_closure ⟨n,hn,w,hw,hx,rfl⟩)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  apply BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
  intro f hf
  apply integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure hf
  intro G op
  simpa only [ProbabilityMeasure.map_apply' _ _ op.measurableSet] using opens G op
end
end ExtremalQR.Extreme
