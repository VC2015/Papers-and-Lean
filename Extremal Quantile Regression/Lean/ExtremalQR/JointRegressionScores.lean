import ExtremalQR.QuantileCalibration
import ExtremalQR.RegressionCriterion

/-! At several intermediate levels the score events are nested. The quantile
derivative guarantees exact calibration on a common tail interval, even for
different design values. This gives the joint score law under R3. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.KernelScores

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]

/-- The characteristic function specifies the complete joint Gaussian law at
the stated levels. The coordinate weights may include the factors `1/√lᵢ`.
The quantile cuts and R3 imply calibration and ordering. -/
theorem joint_scores_from_densities (S : IntermediateSample P μ κ Q q K ξ mode)
    {k : ℕ} (b : Fin k → X → ℝ) (l : Fin k → ℝ) (hl : ∀ i, 0 < l i)
    (B : Fin k → NNReal) (mb : ∀ i, Measurable (b i)) (bound : ∀ i x, |b i x| ≤ B i)
    (mq : ∀ n i, Measurable (fun x => q x (S.p n*l i))) :
    let D := fun i j => (∫ x, b i x*b j x ∂μ)*min (l i) (l j)
    ∃ G : ProbabilityMeasure (Fin k → ℝ),
      (∀ t : Fin k → ℝ, (∫ v : Fin k → ℝ, Complex.exp ((↑(∑ i, v i*t i):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      Tendsto (fun n => ExtremalQR.GeneralScoreCLT.rowLaw P (S.Z n) (S.measurable n)
        (fun z i => weightedHit (b i) (fun x => q x (S.p n*l i)) (S.p n*l i) z)
        (fun i => measurable_weightedHit (mb i) (mq n i) _) (S.p n)) atTop (𝓝 G) := by
  intro D
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  cases mode with
  | iid =>
    have hcal := S.densities.calibration (fun x => κ x) S.cuts hlo hK
    obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp S.small
    have lev (i) : Tendsto (fun n => S.p n*l i) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.mul_const (l i),
        hp.mono fun _ h => mul_pos h (hl i)⟩
    have hall := eventually_all.mpr (fun i => (lev i).eventually (S.cuts.and hcal))
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hall.and hp).and (S.count.eventually_gt_atTop 0))
    let j := fun n : ℕ => n+N
    have hj : Tendsto j atTop atTop := tendsto_add_atTop_nat _
    have H (n) := hN (j n) (Nat.le_add_left _ _)
    have hT (n) : 0 < S.T (j n) := by
      apply Nat.pos_of_ne_zero
      intro he
      have h := (H n).2
      simp [he] at h
    obtain ⟨G,hG,hweak⟩ := iid_kernel_score_joint_weak P μ κ b (fun n i x => q x (S.p (j n)*l i))
      l B (S.T ∘ j) (S.p ∘ j) (fun n => S.Z (j n)) (fun n => S.measurable (j n))
      (fun n => S.indep (j n)) (fun n => S.law (j n)) mb (fun n => mq (j n)) bound
      (fun n i k h => ae_of_all _ fun x => ordered_cuts (((H n).1.1 i).1 x) (((H n).1.1 k).1 x)
        (mul_le_mul_of_nonneg_left h (show 0 < S.p (j n) from (H n).1.2).le))
      (fun n i => ae_of_all _ fun x => (((H n).1.1 i).2 x).1)
      hT (fun n => (H n).1.2) (h0.comp hj) (S.count.comp hj)
    exact ⟨G,hG,(tendsto_add_atTop_iff_nat N).mp hweak⟩
  | stationary =>
    obtain ⟨z,sz,row,⟨h⟩⟩ := S.indep
    let c := fun i => Real.sqrt (l i)
    let a := fun i x => c i*b i x
    let R := 1+∑ i, c i*(B i:ℝ)
    have cp i : 0 < c i := Real.sqrt_pos.mpr (hl i)
    have rp : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => mul_nonneg (cp i).le (B i).coe_nonneg)
    have hb i x : |a i x| ≤ R := by
      dsimp only [a]; rw [abs_mul,abs_of_pos (cp i)]
      have one := Finset.single_le_sum (s := Finset.univ) (fun j _ => mul_nonneg (cp j).le (B j).coe_nonneg) (Finset.mem_univ i)
      dsimp [R]; linarith [mul_le_mul_of_nonneg_left (bound i x) (cp i).le]
    have count : Tendsto (fun n : ℕ => (n:ℝ)*S.p n) atTop atTop := by simpa only [sz,mul_comm] using S.count
    obtain ⟨G,gauss,weak⟩ := PointProcess.stationary_joint_score_clt P μ κ z h.stationary h.marginal h.domain h.reference Q h.cuts K
      hlo hK h.r1 S.p S.small count h.C h.M h.φ h.hC h.hM h.decay h.mix h.pair q S.densities S.cuts a
      (fun i => (mb i).const_mul _) R rp hb l hl (fun n i => by simpa only [mul_comm (l i)] using mq n i)
    have cov i j : (∫ x, a i x*a j x ∂μ)*min (l i) (l j)/Real.sqrt (l i*l j) = D i j := by
      have eq x : a i x*a j x = (c i*c j)*(b i x*b j x) := by dsimp [a]; ring
      simp_rw [eq,integral_const_mul]
      rw [Real.sqrt_mul (hl i).le]
      change _/(c i*c j) = _
      dsimp only [D]
      field_simp [(cp i).ne',(cp j).ne']; ring
    refine ⟨G,by simpa only [cov] using gauss,weak.congr fun n => ?_⟩
    apply Subtype.ext
    apply Measure.map_congr
    exact .of_forall fun w => by
      ext i
      change (∑ j ∈ Finset.range n, weightedHit (a i) _ _ (z j w))/Real.sqrt (l i*(n*S.p n)) =
        (∑ j, weightedHit (b i) _ _ (S.Z n j w))/Real.sqrt (S.p n*S.T n)
      simp only [row,Fin.sum_univ_eq_sum_range,sz,mul_comm (S.p n) (l i)]
      rw [Real.sqrt_mul (hl i).le,mul_comm (S.p n) (n:ℝ)]
      have eq j : weightedHit (a i) (fun x => q x (l i*S.p n)) (l i*S.p n) (z j w) =
          c i*weightedHit (b i) (fun x => q x (l i*S.p n)) (l i*S.p n) (z j w) := by dsimp [a,weightedHit]; ring
      simp_rw [eq,← Finset.mul_sum]
      change c i*_/(c i*_) = _
      rw [mul_div_mul_left _ _ (cp i).ne']
      have sum (g : ℕ → ℝ) : (∑ j : Fin (S.T n), g j.val) = ∑ j ∈ Finset.range n, g j :=
        (Fin.sum_univ_eq_sum_range g _).trans (by rw [sz])
      rw [sum (fun j => weightedHit (b i) _ _ (z j w))]

end ExtremalQR.Curvature.IntermediateSample
