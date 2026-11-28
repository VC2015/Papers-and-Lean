import ExtremalQR.DesignSpacings
import ExtremalQR.Spacings

/-! To replace the population normalization by a fitted spacing, both coefficient
errors are projected on the same random design mean. Tightness of these
projections follows from the regression law and boundedness of the design. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Intermediate ExtremalQR.Spacings
variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
private abbrev V (d : ℕ) := Fin d → ℝ

theorem projected_fit_tight {d : ℕ} (row : X → V d)
    (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K) (B : Fin d → NNReal)
    (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (β : ℕ → V d) (hβ : ∀ n x, q x (S.p n) = designFunctional (row x) (β n))
    (fit : ℕ → Ω → V d) (mfit : ∀ n, Measurable (fit n))
    (minim : ∀ n w t, ∑ j, Extreme.checkLoss (S.p n)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    {m : ℝ} (hm : 1 < m) :
    BoundedInProb P.toMeasure (fun n w => S.scale m n *
      designFunctional (S.meanRow row n w) (fit n w-β n)) := by
  obtain ⟨H,hs,hc,hM⟩ := S.exists_design_hessian row meas mK B bound rank
  obtain ⟨G,_,mz,_,hz⟩ := S.iid_regression_weak row meas B bound β hβ fit mfit minim hm H hs hc
    (fun t => by simpa only [designFunctional_apply] using hM t)
  let z := fun n w => S.scale m n • (fit n w-β n)
  have tight := ExtremalQR.StochasticArgmin.tight_of_weak P z mz _ hz
  let C := 1+∑ j,(B j:ℝ)
  have hsum : 0 ≤ ∑ j,(B j:ℝ) := Finset.sum_nonneg fun j _ => (B j).coe_nonneg
  have hC : 0 < C := by dsimp [C]; linarith
  intro η hη
  obtain ⟨A,hA,ht⟩ := tight η hη
  refine ⟨C*A,mul_pos hC hA,?_⟩
  filter_upwards [ht] with n hn
  apply le_trans (measure_mono _) hn
  intro w hw
  change A ≤ ‖z n w‖
  change C*A ≤ |S.scale m n * designFunctional (S.meanRow row n w) (fit n w-β n)| at hw
  apply (le_of_not_gt fun hl => ?_)
  have h := abs_design_le B (S.meanRow row n w) (z n w) (S.meanRow_bounded row B bound n w)
  have he : designFunctional (S.meanRow row n w) (z n w) =
      S.scale m n*designFunctional (S.meanRow row n w) (fit n w-β n) := by simp [z]
  rw [he] at h
  have h' : (∑ j,(B j:ℝ))*‖z n w‖ ≤ C*‖z n w‖ :=
    mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
  exact (not_lt_of_ge hw) (h.trans h' |>.trans_lt (mul_lt_mul_of_pos_left hl hC))

omit [MeasurableSpace X] in
/-- The ratio of two population spacings separated by the multiplier l tends to l^(-ξ), for all
three tail types including ξ=0. -/
theorem shifted_reference_spacing (D : QuantileDensities Q q K ξ) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) {m l : ℝ} (hm : 1 < m) (hl : 0 < l) :
    Tendsto (fun n => (Q (m*(p n*l))-Q (p n*l))/(Q (m*p n)-Q (p n))) atTop (𝓝 (l^(-ξ))) := by
  have hp' : Tendsto (fun n => p n*l) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hp).1.mul_const l,
      (tendsto_nhdsWithin_iff.mp hp).2.mono fun _ hn => mul_pos hn hl⟩
  have h1 := D.spacing hp hm
  have h2 := D.spacing hp' hm
  have ht := ((h2.div h1 (curvature_pos hm ξ).ne').mul ((D.variation l hl).comp hp)).mul_const l
  have id : l^(-ξ-1)*l = l^(-ξ) := by rw [← Real.rpow_add_one hl.ne']; congr 1; ring
  have lim : (curvature m ξ/curvature m ξ)*l^(-ξ-1)*l = l^(-ξ) := by rw [div_self (curvature_pos hm ξ).ne',one_mul,id]
  rw [lim] at ht
  apply ht.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hp).2,hp.eventually D.positive,hp'.eventually D.positive,D.gap_positive hp hm]
    with n hn hd hd' hg
  change 0 < p n at hn
  change (Q (m*(p n*l))-Q (p n*l))/(p n*l*deriv Q (p n*l)) /
        ((Q (m*p n)-Q (p n))/(p n*deriv Q (p n))) *
        (deriv Q (l*p n)/deriv Q (p n))*l = _
  simp only [mul_comm l (p n)] at ⊢
  set A := Q (m*(p n*l))-Q (p n*l)
  set B := Q (m*p n)-Q (p n)
  change 0 < B at hg
  change 0 < deriv Q (p n*l) at hd'
  field_simp [hd.ne',hd'.ne',hn.ne',hl.ne',hg.ne']
  ring

end ExtremalQR.Curvature.IntermediateSample
