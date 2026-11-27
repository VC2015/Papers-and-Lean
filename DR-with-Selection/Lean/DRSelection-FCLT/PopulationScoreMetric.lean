import ScoreMetric

/-! Uniform population variance control for ordinary iid-process
symmetrization. The smooth score baseline need not be bounded: only its
increments and the selected threshold jump enter the proof. -/
open Set Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

theorem population_score_metric {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (L B M : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (meas : ∀ x, Measurable (a x) ∧ Measurable (b x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > (0:ℝ), ∀ t s : ScoreIndex d, nearby h t s →
      let diff := fun w => marked (a t.1.val) (b t.1.val) D Y t.2 w -
        marked (a s.1.val) (b s.1.val) D Y s.2 w
      MemLp diff 2 P ∧ variance diff P ≤ ε^2/8 := by
  let C := 8*L^2+2*B^2*M
  have hc : 0 ≤ C := by dsimp [C]; positivity
  let h := min 1 ((ε^2/8)/(C+1))
  have pos : 0 < h := lt_min (by norm_num) (div_pos (by positivity) (by linarith))
  have hone : h ≤ 1 := min_le_left _ _
  have hsize : h*(C+1) ≤ ε^2/8 :=
    (le_div_iff₀ (by linarith : 0 < C+1)).mp (min_le_right _ _)
  refine ⟨h,pos,?_⟩
  intro t s near
  have c := coeff t.1.val s.1.val t.1.prop s.1.prop h pos.le near.2.2.2
  have hm := marked_mse P _ _ _ _ D Y hD hY t.2 s.2 (L*h) B (mul_nonneg hL pos.le) hB
    (fun w => (c w).1) (fun w => (c w).2) (bound _ t.1.prop) (bound _ s.1.prop)
    (meas _) (meas _)
  have m (t : ScoreIndex d) : Measurable (marked (a t.1.val) (b t.1.val) D Y t.2) :=
    (meas _).1.add (Measurable.ite (hD.inter (measurableSet_le hY measurable_const)) (meas _).2 measurable_const)
  have md := ((m t).sub (m s)).aestronglyMeasurable (μ:=P)
  refine ⟨(memLp_two_iff_integrable_sq md).2 hm.1,(variance_le_expectation_sq md).trans (hm.2.trans ?_)⟩
  have r := (rank_distance_bound P D Y hD hY M stripBound near.1 near.2.1).trans
    (mul_le_mul_of_nonneg_left near.2.2.1 hM)
  have p := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2*B^2)
  have q := mul_nonneg (by positivity : 0 ≤ 8*L^2) (mul_nonneg pos.le (sub_nonneg.mpr hone))
  dsimp [C] at hsize
  nlinarith only [p,q,hsize,pos.le]

end DRSelection.FCLT.Chaining
