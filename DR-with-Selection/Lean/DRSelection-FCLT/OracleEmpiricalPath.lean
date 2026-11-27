import OracleScoreCurve
import OrdinaryScoreEquicontinuity
import SquareIntegrableGridCLT
import GridOuter

/-! Centering a bounded score at its population mean defines the ordinary
empirical path. Its oscillations are the population-centered contrasts
appearing in the joint parameter and threshold modulus. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths
open DRSelection.OracleBootstrap DRSelection.FCLT.Chaining DRSelection.FCLT.Brackets
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.Empirical
variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]

/-- The normalized iid sum of the population-centered response curves. The
discrete topology on the time index accommodates jumps in each data row. -/
noncomputable def oracleEmpiricalPath (P : Measure S) [IsProbabilityMeasure P] (G : Interval → S → ℝ)
    (K : ℝ) (bound : ∀ t w, |G t w| ≤ K) (W : ℕ → O → S) (n : ℕ) (o : O) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t : Time =>
    (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G t.val (W i.val o) - ∫ z, G t.val z ∂P))
    ((Real.sqrt n)⁻¹ * (n*(2*K))) (fun t => by
      rw [Real.norm_eq_abs]
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt n)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have hmean : |∫ z, G t.val z ∂P| ≤ K := by
        simpa using norm_integral_le_of_norm_le_const (f:=G t.val) (μ:=P) (ae_of_all _ (bound t.val))
      calc
        _ ≤ ∑ _ : Fin n, 2*K := Finset.sum_le_sum (fun i _ =>
          (abs_sub (G t.val (W i.val o)) _).trans (by linarith [bound t.val (W i.val o)]))
        _ = _ := by simp)

omit [MeasurableSpace O] in
theorem oracleEmpiricalPath_grid (P : Measure S) [IsProbabilityMeasure P] (G : Interval → S → ℝ)
    (K : ℝ) (bound : ∀ t w, |G t w| ≤ K) (W : ℕ → O → S) {k : ℕ} (u : Fin k → Time) (n : ℕ) :
    readGrid u ∘ oracleEmpiricalPath P G K bound W n =
      DRSelection.CLT.scaledGridSum (fun i w j => G (u j).val (W i w) - ∫ z, G (u j).val z ∂P) n := rfl

omit [MeasurableSpace O] in
theorem oracleEmpiricalPath_contrast (P : Measure S) [IsProbabilityMeasure P]
    {d : ℕ} (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1)
    (a b : (Fin d → ℝ) → S → ℝ) (D : Set S) (Y : S → ℝ)
    (K : ℝ) (bound : ∀ t w, |marked (a (θ t)) (b (θ t)) D Y t.val w| ≤ K)
    (integ : ∀ t, Integrable (marked (a (θ t)) (b (θ t)) D Y t.val) P)
    (W : ℕ → O → S) (n : ℕ) (o : O) (u v : Time) :
    let G := fun (t : Interval) => marked (a (θ t)) (b (θ t)) D Y t.val
    let F := oracleEmpiricalPath P G K bound W n o
    let f := scoreDifference a b D Y (curveIndex θ box u) (curveIndex θ box v)
    let c := (Real.sqrt (n:ℝ))⁻¹
    F u - F v = signedSum c (1 : Fin n → ℝ) f (fun i => W i.val o) - c*n*(∫ w, f w ∂P) := by
  intro G F f c
  have mean : (∫ w, f w ∂P) = (∫ w, G u.val w ∂P) - ∫ w, G v.val w ∂P :=
    integral_sub (integ _) (integ _)
  rw [mean]
  change c*(∑ i : Fin n, (G u.val (W i.val o) - _)) - c*(∑ i : Fin n, (G v.val (W i.val o) - _)) =
    c*(∑ i : Fin n, (1 : Fin n → ℝ) i * (G u.val (W i.val o) - G v.val (W i.val o))) - _
  simp only [Pi.one_apply,one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem oracleCurve_grid_approx (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    {d : ℕ} (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) (hθ : Continuous θ)
    (a b : (Fin d → ℝ) → S → ℝ) (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (meas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) (lip : ScoreLipschitz a b L)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ s ∈ D, |b x s| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (K : ℝ) (bound : ∀ t w, |marked (a (θ t)) (b (θ t)) D Y t.val w| ≤ K)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let G := fun (t : Interval) => marked (a (θ t)) (b (θ t)) D Y t.val
    let F := oracleEmpiricalPath P G K bound W
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real {o | δ ≤ dist (project m (F n o)) (F n o)} < η := by
  intro G F
  have gm (t : Interval) : Measurable (G t) := (meas _).1.add
    ((meas _).2.ite (hD.inter (measurableSet_le hY measurable_const)) measurable_const)
  have integ (t : Interval) : Integrable (G t) P :=
    (MemLp.of_bound (p:=2) (gm t).aestronglyMeasurable K (ae_of_all _ (bound t))).integrable one_le_two
  obtain ⟨h,hh,modulus⟩ := ordinary_score_equicontinuity μ P W mW ind law d a b D Y hD hY meas
    L B M hL hB hM lip jump stripBound (half_pos hδ) hη
  filter_upwards [curve_grid_near θ box hθ hh] with m near
  filter_upwards [modulus] with n hn
  apply lt_of_le_of_lt (measureReal_mono (μ:=μ) ?_) hn
  intro o ho
  have hd : δ/2 < dist (F n o) (project m (F n o)) := by
    change δ ≤ dist (project m (F n o)) (F n o) at ho
    linarith [dist_comm (F n o) (project m (F n o))]
  obtain ⟨t,ht⟩ := (grid_error_exceeds_iff (node m) (cell m) (F n o) (half_pos hδ).le).mp hd
  refine ⟨_,_,near t,?_⟩
  have iden := oracleEmpiricalPath_contrast P θ box a b D Y K bound integ W n o t (node m (cell m t))
  exact (congrArg abs iden) ▸ ht.le

end DRSelection.Empirical
