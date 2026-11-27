import IntegratedOscillation
import RademacherScoreOscillation
import ScoreEquicontinuity
import ScoreSeparability
import SampleSymmetrization

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets DRSelection.Inference DRSelection.Empirical
variable {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]

omit [MeasurableSpace O] [MeasurableSpace W] in
theorem rawProjection_increment {n d : ℕ} (X : ℕ → O → W) (a b : (Fin d → ℝ) → W → ℝ)
    (D : Set W) (Y : W → ℝ) (x : O) (v : Fin n → ℝ) (t s : ScoreIndex d) :
    signedSum (Real.sqrt (n:ℝ))⁻¹ v (fun y => scoreAt a b D Y t y - scoreAt a b D Y s y)
      (fun i => X i.val x) =
      rawProjection (observedScore X a b D Y n x t) (fun i v => v i) v -
      rawProjection (observedScore X a b D Y n x s) (fun i v => v i) v := by
  rw [←rawProjection_sub,rawProjection_eq, div_eq_inv_mul, signedSum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- For any countable family of score pairs, the joint probability on the
canonical signs and the actual iid data of a large signed increment becomes
small at a deterministic radius in the original parameter and threshold indices. -/
theorem joint_rademacher_score_modulus (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure W) [IsProbabilityMeasure P] (X : ℕ → O → W) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (hma : ∀ x, Measurable (a x)) (hmb : ∀ x, Measurable (b x))
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {T : Type*} [Countable T] (q r : T → ScoreIndex d)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ h > (0:ℝ), ∀ᶠ n in atTop,
      let R := Measure.pi (fun _ : Fin n => signLaw)
      (R.prod μ).real {z | ∃ t, nearby h (q t) (r t) ∧ ε <
        |signedSum (Real.sqrt (n:ℝ))⁻¹ z.1
          (fun y => scoreAt a b D Y (q t) y-scoreAt a b D Y (r t) y) (fun i => X i.val z.2)|} < α := by
  let R := fun n => Measure.pi (fun _ : Fin n => signLaw)
  have law (i : ℕ) : IdentDistrib (X i) id μ P :=
    ⟨(hX _).aemeasurable,measurable_id.aemeasurable,(hlaw i).trans Measure.map_id.symm⟩
  obtain ⟨h,hh,small⟩ := controlled_score_equicontinuity μ P X
    (fun _ _ h => hi.indepFun h) (fun i => (law i).trans (law 0).symm) (law 0)
    d a b D Y hD hY L B M hL hB hM coeff bound stripBound R
    (fun n f => rawProjection f (fun (i : Fin n) v => v i))
    (fun n _ => rademacher_projectionControl (R n) _ (fun i => measurable_pi_apply i)
      (iid_coordinate_independent signLaw n) (fun i => iid_coordinate_law signLaw i))
    hε (half_pos hα)
  refine ⟨h,hh,?_⟩
  let f := fun t y => scoreAt a b D Y (q t) y - scoreAt a b D Y (r t) y
  let E := fun n => {z : (Fin n → ℝ) × O | ∃ t, nearby h (q t) (r t) ∧
      ε < |signedSum (Real.sqrt (n:ℝ))⁻¹ z.1 (f t) (fun i => X i.val z.2)|}
  have mf (t) : Measurable (f t) :=
    measurable_scoreDifference a b D Y hD hY (fun x => ⟨hma x,hmb x⟩) (q t) (r t)
  have me (n) : MeasurableSet (E n) := by
    unfold E
    rw [setOf_exists]
    apply MeasurableSet.iUnion
    intro t
    have m : Measurable (fun z : (Fin n → ℝ) × O =>
      signedSum (Real.sqrt (n:ℝ))⁻¹ z.1 (f t) (fun i => X i.val z.2)) := by
      apply measurable_const.mul
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).mul ((mf t).comp ((hX i.val).comp measurable_snd))
    by_cases ht : nearby h (q t) (r t)
    · simpa only [ht,true_and] using measurableSet_lt (measurable_const (a:=ε)) m.norm
    · simp [ht]
  apply joint_bound_of_conditional_eventually μ R E me (half_pos hα).le (half_lt_self hα)
  filter_upwards [small] with x hx
  filter_upwards [hx] with n hn
  apply (measureReal_mono (μ:=R n) ?_).trans hn.le
  rintro v ⟨t,ht,ex⟩
  exact ⟨q t,r t,ht,(rawProjection_increment X a b D Y x v (q t) (r t)) ▸ ex⟩

end DRSelection.FCLT.Chaining
