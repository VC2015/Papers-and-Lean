import SelectedRankLLN
import ScoreGaussianOscillation

/-! The empirical score distance is small whenever the parameter and threshold
are close, on a single event with data probability one. This statement uses
the selected empirical sub-CDF and permits the two indices to be chosen after
the sample has been observed. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

noncomputable def nearby {d : ℕ} (h : ℝ) (t s : ScoreIndex d) : Prop :=
  t.2 ∈ Icc (0:ℝ) 1 ∧ s.2 ∈ Icc (0:ℝ) 1 ∧ |t.2-s.2| ≤ h ∧
  ∀ i, |t.1.val i - s.1.val i| ≤ h

noncomputable def observedScore {O W : Type*} {d : ℕ}
    (X : ℕ → O → W) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (n : ℕ) (ω : O) := scoreVector (fun x i => a x (X i.val ω)) (fun x i => b x (X i.val ω))
      (dataSet X D n ω) (dataOutcome X Y n ω)

theorem deterministic_metric_bound {d N : ℕ} (hN : 0 < N)
    (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    {e : ℝ} (he : 0 ≤ e) {t s : ScoreIndex d} (near : nearby e t s) :
    sampleSq (scoreVector a b D Y t-scoreVector a b D Y s) ≤
      8*(L*e)^2 + 2*B^2*|rank (indexLaw N) D Y t.2-rank (indexLaw N) D Y s.2| := by
  letI := indexLaw_probability hN
  have c := coeff _ _ t.1.prop s.1.prop e he near.2.2.2
  have hh := marked_mse (indexLaw N) _ _ _ _ D Y (Set.toFinite D).measurableSet
    (measurable_of_countable _) t.2 s.2 (L*e) B (mul_nonneg hL he) hB (fun i => (c i).1)
    (fun i => (c i).2) (bound _ t.1.prop) (bound _ s.1.prop)
    ⟨measurable_of_countable _,measurable_of_countable _⟩ ⟨measurable_of_countable _,measurable_of_countable _⟩
  simpa only [sampleSq,scoreVector,Pi.sub_apply,integral_indexLaw] using hh.2

/-- Deterministic control of the empirical score metric by the uniform selected
rank error. This statement works path by path. -/
theorem metric_radius_of_rank {O W : Type*} [MeasurableSpace W]
    (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W)
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (L B M : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {r : ℝ} (hr : 0 < r) :
    ∃ h > (0:ℝ), ∀ n, 0 < n → ∀ ω,
      (∀ y ∈ Icc (0:ℝ) 1, |dataRank X D Y n ω y-rank P D Y y| < h) →
      ∀ t s, nearby h t s →
      sampleSq (observedScore X a b D Y n ω t-observedScore X a b D Y n ω s) ≤ r^2 := by
  let C := 8*L^2+2*B^2*(M+2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let h := min 1 (r^2/(C+1))
  have hpos : 0 < h := lt_min (by norm_num) (div_pos (sq_pos_of_pos hr) (by linarith))
  have hone : h ≤ 1 := min_le_left _ _
  have hsize : (C+1)*h ≤ r^2 := by
    have := (le_div_iff₀ (by linarith : 0 < C+1)).mp (min_le_right 1 (r^2/(C+1)))
    rw [mul_comm]
    exact this
  refine ⟨h,hpos,?_⟩
  intro n hn ω uniform t s nt
  have ⟨ht,hs,threshold,_⟩ := nt
  have R := rank_distance_bound P D Y hD hY M stripBound ht hs
  have rt := uniform t.2 ht
  have rs := uniform s.2 hs
  let em := dataRank X D Y n ω
  let F := rank P D Y
  change |em t.2-F t.2| < h at rt
  change |em s.2-F s.2| < h at rs
  change |F t.2-F s.2| ≤ _ at R
  have ranks : |em t.2-em s.2| ≤ (M+2)*h := by
    have t1 := abs_sub_le (em t.2) (F t.2) (em s.2)
    have t2 := abs_sub_le (F t.2) (F s.2) (em s.2)
    rw [abs_sub_comm (F s.2)] at t2
    have near := mul_le_mul_of_nonneg_left threshold hM
    linarith only [rt,rs,R,t1,t2,near]
  have sample := deterministic_metric_bound hn (fun x i => a x (X i.val ω))
    (fun x i => b x (X i.val ω)) (dataSet X D n ω) (dataOutcome X Y n ω) L B hL hB
    (fun x z hx hz e he hcoord i => coeff x z hx hz e he hcoord (X i.val ω))
    (fun x hx i hi => bound x hx (X i.val ω) hi) hpos.le nt
  apply sample.trans
  change 8*(L*h)^2+2*B^2*|em t.2-em s.2| ≤ r^2
  have p := mul_le_mul_of_nonneg_left ranks (by positivity : 0 ≤ 2*B^2)
  have q := mul_nonneg (by positivity : 0 ≤ 8*L^2) (mul_nonneg hpos.le (sub_nonneg.mpr hone))
  dsimp [C] at hsize
  nlinarith only [p,q,hsize,hpos.le]

/-- Almost surely, small changes in both the threshold and the parameter
have small empirical L² norm, uniformly after a sufficiently large
sample size. The radius is deterministic. -/
theorem sampled_score_metric {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]
    (μ : Measure O) (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W) (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (iid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (L B M : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {r : ℝ} (hr : 0 < r) :
    ∃ h > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ t s, nearby h t s →
      sampleSq (observedScore X a b D Y n ω t-observedScore X a b D Y n ω s) ≤ r^2 := by
  obtain ⟨h,hp,control⟩ := metric_radius_of_rank P X d a b D Y hD hY L B M
    hL hB hM coeff bound stripBound hr
  refine ⟨h,hp,?_⟩
  filter_upwards [selected_rank_ulln μ P X ind iid law D Y hD hY M hM stripBound] with ω sr
  filter_upwards [sr h hp,eventually_gt_atTop (0:ℕ)] with n uniform hn
  exact control n hn ω uniform

end DRSelection.FCLT.Chaining
