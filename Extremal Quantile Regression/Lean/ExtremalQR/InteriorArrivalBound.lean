import ExtremalQR.PaperHingeLimit
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

/-- On one event of probability one all strictly negative continuous
predictors have only finitely many active hinges. This supplies a common
interior ball for all ranks without assuming a bound on the criterion. -/
theorem interior_arrival_bound {Ω D : Type*} [MeasurableSpace Ω] [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y P)
    (law : ∀ i, P.map (Y i) = (expMeasure 1).prod μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (K : D → ℝ) (H : ℝ)
    (bd : ∀ x, |K x| ≤ H) (pos : ∀ x, 0 < K x)
    (shape : A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      ∃ ξ > (0:ℝ), A.shape = fun s => -Real.exp (-ξ*s)) :
    ∀ᵐ w ∂P, ∀ v : D → ℝ, Continuous v → (∀ x, v x < 0) →
      ∀ᶠ i in atTop, v (Y i w).2 ≤ A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)) := by
  filter_upwards [marked_arrival_paths P μ Y mY ind law] with w hw
  intro v cv neg
  have dom : A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      ∃ ξ > (0:ℝ), A.shape = (fun s => -Real.exp (-ξ*s)) ∧ 0 < (1:ℝ) ∧ ∀ (_ : Fin 1) x, v x < 0 :=
    shape.imp_right (Or.imp_right (fun ⟨ξ,hξ,h⟩ => ⟨ξ,hξ,h,zero_lt_one,fun _ => neg⟩))
  obtain ⟨u,_,upper⟩ := hinge_chart_upper (fun _ : Fin 1 => v) (fun _ => cv) 1 A.shape dom
  let T := (max H 0+1)*Real.exp u
  filter_upwards [hw.2.eventually_gt_atTop T] with i hi
  apply (upper 0 _).trans
  apply A.mono.monotone
  apply le_of_lt
  have cap : Real.exp u * K (Y i w).2 ≤ T := by
    dsimp [T]
    rw [mul_comm (Real.exp u)]
    exact mul_le_mul_of_nonneg_right (by linarith [(le_abs_self _).trans (bd (Y i w).2),le_max_left H 0]) (Real.exp_pos _).le
  have ht : 0 < T := by dsimp [T]; positivity
  exact (Real.lt_log_iff_exp_lt (div_pos (ht.trans hi) (pos _))).mpr
    ((lt_div_iff₀ (pos _)).mpr (cap.trans_lt hi))
end
end ExtremalQR.Extreme
