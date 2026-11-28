import ExtremalQR.DesignSpacings
import ExtremalQR.Spacings

/-! A bounded triangular array of functions of the observed designs obeys a
weak law. Applied to population spacings, this permits their evaluation at the
sample mean even though the spacings shrink with the sample size. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P μ κ Q q K ξ mode)
private abbrev V (d : ℕ) := Fin d → ℝ

/-- The design function, its mean and its centering may vary along the row. -/
theorem design_weak_law (g : ℕ → X → ℝ) (mg : ∀ n, Measurable (g n)) {B : ℝ}
    (bound : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ B)
    (center : ∀ᶠ n in atTop, (∫ x, g n x ∂μ) = 0) :
    Converges P (fun n w => (∑ i, g n (S.Z n i w).1)/(S.T n:ℝ)) 0 := by
  cases mode with
  | iid =>
    intro r hr
    have limit : Tendsto (fun n => ENNReal.ofReal ((B^2/(S.T n:ℝ))/r^2)) atTop (𝓝 0) := by
      have h := (S.sample_size_tendsto.const_div_atTop (B^2)).div_const (r^2)
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit (Eventually.of_forall fun _ => zero_le _)
    filter_upwards [bound,center,S.sample_size_tendsto.eventually_gt_atTop 0] with n hn hc ht
    let Xn := fun (i : Fin (S.T n)) w => (S.Z n i w).1
    have mX (i) : Measurable (Xn i) := measurable_fst.comp (S.measurable n i)
    have law (i) : P.map (Xn i) = μ := by
      rw [show Xn i = Prod.fst ∘ S.Z n i from rfl, ← Measure.map_map measurable_fst (S.measurable n i),S.law]
      exact Measure.fst_compProd _ _
    have mem : MemLp (g n) 2 μ := MemLp.of_bound (mg n).aestronglyMeasurable B (ae_of_all _ hn)
    have hvar : (∫ x, (g n x)^2 ∂μ) ≤ B^2 := by
      calc _ ≤ ∫ _ : X, B^2 ∂μ := integral_mono (mem.integrable_sq) (integrable_const _) fun x =>
              sq_le_sq' (abs_le.mp (hn x)).1 (abs_le.mp (hn x)).2
           _ = _ := by simp
    have H := ExtremalQR.GridTight.coordinate_tail P μ Xn mX
      ((S.indep n).comp (fun _ => Prod.fst) (fun _ => measurable_fst)) law
      (fun x (_ : Fin 1) => g n x) 0 (mg n) mem hc (p := (S.T n:ℝ)) ht
      (by exact_mod_cast ht) hr
    apply le_trans _ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hvar ht.le) (sq_nonneg r)))
    simpa [ExtremalQR.GridTight.normalized,Real.dist_eq,Xn,←sq, Real.sqrt_sq (Nat.cast_nonneg _),abs_div] using H
  | stationary =>
    obtain ⟨z,sz,row,⟨h⟩⟩ := S.indep
    have law := PointProcess.mixing_design_weak_law P (μ ⊗ₘ κ) z h.marginal h.M h.φ h.hM h.decay h.mix
      (fun n x => g n x.1) (fun n => (mg n).comp measurable_fst) B
      (bound.mono fun n hn x => hn x.1) (center.mono fun n hn => by
        rw [← Measure.fst_compProd μ κ] at hn
        simpa only [Measure.fst,integral_map measurable_fst.aemeasurable (mg n).aestronglyMeasurable] using hn)
    intro r hr
    apply (law r hr).congr
    intro n
    have sum (f : ℕ → ℝ) : (∑ j : Fin (S.T n), f j.val) = ∑ i ∈ Finset.range n, f i :=
      (Fin.sum_univ_eq_sum_range f _).trans (by rw [sz])
    apply congrArg P
    ext w
    simp only [row,sz,Real.dist_eq,sub_zero,mem_setOf_eq]
    rw [sum (fun j => g n (z j w).1)]

theorem integral_design {d : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (row : X → V d)
    (meas : ∀ j, Measurable (fun x => row x j)) (B : Fin d → NNReal)
    (bound : ∀ j x, |row x j| ≤ B j) (t : V d) :
    (∫ x, designFunctional (row x) t ∂μ) = designFunctional (fun j => ∫ x, row x j ∂μ) t := by
  simp only [designFunctional_apply]
  have hI (j : Fin d) : Integrable (fun x => row x j) μ :=
    (integrable_const (B j:ℝ)).mono' (meas j).aestronglyMeasurable (ae_of_all _ (bound j))
  rw [integral_finset_sum _ (fun j _ => (hI j).mul_const _)]
  simp only [integral_mul_const]

/-- Replace the population design mean by the actual sample mean when evaluating
a varying nonnegative linear spacing. Its population-normalized ratio tends to one. -/
theorem population_spacing_at_mean {d : ℕ} (row : X → V d) (meas : ∀ j, Measurable (fun x => row x j))
    (B : Fin d → NNReal) (bound : ∀ j x, |row x j| ≤ B j)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (t : ℕ → V d) (D : ℕ → ℝ) (hD : ∀ᶠ n in atTop, 0 < D n)
    (mean : ∀ᶠ n in atTop, designFunctional (fun j => ∫ x, row x j ∂μ) (t n) = D n)
    (nonneg : ∀ᶠ n in atTop, ∀ x, 0 ≤ designFunctional (row x) (t n)) :
    Converges P (fun n w => designFunctional (S.meanRow row n w) (t n)/D n) 1 := by
  obtain ⟨C,hC,hb⟩ := bounded_positive_design μ row meas B bound rank
  let f := fun n x => designFunctional (row x) (t n)
  let g := fun n x => f n x/D n-1
  have mf n : Measurable (f n) := by
    simp only [f,designFunctional_apply]
    exact Finset.measurable_sum _ fun j _ => (meas j).mul_const _
  have hi n : Integrable (f n) μ := (integrable_const ((∑ j,(B j:ℝ))*‖t n‖)).mono'
    (mf n).aestronglyMeasurable (ae_of_all _ fun x => abs_design_le B _ _ (fun j => bound j x))
  have hm : ∀ᶠ n in atTop, (∫ x, f n x ∂μ) = D n := mean.mono fun n h =>
    (integral_design μ row meas B bound (t n)).trans h
  have law := S.design_weak_law g (fun n => ((mf n).div_const _).sub_const _) (B := C+1)
    (by
      filter_upwards [hm,hD,nonneg] with n hn hd hp x
      have h := hb (t n) (hp) x
      change f n x ≤ C*(∫ x, f n x ∂μ) at h
      rw [hn] at h
      exact abs_le.mpr ⟨by dsimp [g]; linarith [div_nonneg (hp x) hd.le],
        by dsimp [g]; linarith [(div_le_iff₀ hd).mpr h]⟩)
    (by
      filter_upwards [hm,hD] with n hn hd
      simp [g,integral_sub ((hi n).div_const _) (integrable_const _),integral_div,hn,hd.ne'])
  intro r hr
  apply (law r hr).congr'
  filter_upwards [S.sample_size_tendsto.eventually_gt_atTop 0] with n ht
  apply congrArg P
  ext w
  have he : (∑ i, g n (S.Z n i w).1) = (∑ i, f n (S.Z n i w).1)/D n - S.T n := by
    simp only [g,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp only [Set.mem_setOf_eq,Real.dist_eq,sub_zero,he,design_meanRow]
  change (r ≤ |((∑ i, f n (S.Z n i w).1)/D n-↑(S.T n))/↑(S.T n)|) ↔
    r ≤ |((∑ i, f n (S.Z n i w).1)/↑(S.T n))/D n-1|
  rw [sub_div,div_self ht.ne',div_right_comm]

end ExtremalQR.Curvature.IntermediateSample
