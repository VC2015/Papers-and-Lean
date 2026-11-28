import ExtremalQR.LocalQuantiles
import ExtremalQR.KernelScores

/-! A strictly increasing conditional quantile function rules out a probability
atom at the fitted quantile. R3 gives a common lower-tail interval on which this
holds at every design value. The strict and weak score conventions therefore agree. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.Curvature
open ExtremalQR.Inversion

theorem QuantileDensities.calibration {X : Type*} {Q : ℝ → ℝ} {q : X → ℝ → ℝ}
    {K : X → ℝ} {ξ : ℝ} (D : QuantileDensities Q q K ξ)
    (κ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (κ x)]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (hK : ∀ x, K x ∈ Icc lo hi) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ x, (κ x).real (Iio (q x p)) = p ∧
      (κ x).real (Iic (q x p)) = p ∧ (κ x) {q x p} = 0 := by
  obtain ⟨d,hd,hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp D.positive
  have aux : ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ x, 0 < deriv (q x) p := by
    have hlevel : Ioo 0 (d*lo) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (mul_pos hd hlo)
    filter_upwards [hlevel,D.equivalent (1/2) (by norm_num)] with u hu he x
    have hk := hlo.trans_le (hK x).1
    have hbase : 0 < deriv Q (u/K x)/K x := by
      apply div_pos _ hk
      apply hpos
      exact ⟨div_pos hu.1 hk, (div_lt_iff₀ hk).mpr
        (hu.2.trans_le (mul_le_mul_of_nonneg_left (hK x).1 hd.le))⟩
    have hx := (abs_lt.mp (he x)).1
    exact (div_pos_iff_of_pos_right hbase).mp (by linarith)
  obtain ⟨c,hc,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((cut.and D.differentiable).and aux)
  filter_upwards [Ioo_mem_nhdsGT hc] with p hp x
  have mono : StrictMonoOn (q x) (Ioo 0 c) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun u hu => ((h hu).1.2.2 x).continuousAt.continuousWithinAt)
    (fun u hu => (h (interior_subset hu)).2 x)
  have hupper : (κ x).real (Iic (q x p)) ≤ p := by
    by_contra! hbad
    obtain ⟨r,hpr,hr⟩ := exists_between (lt_min hbad hp.2)
    have hrI : r ∈ Ioo 0 c := ⟨hp.1.trans hpr,hr.trans_le (min_le_right _ _)⟩
    have H := ((h hrI).1.1 x).below _ (mono hp hrI hpr)
    exact (not_le_of_gt (hr.trans_le (min_le_left _ _))) H
  have hlower : p ≤ (κ x).real (Iio (q x p)) := by
    by_contra! hbad
    obtain ⟨r,hr,hrp⟩ := exists_between (max_lt hbad hp.1)
    have hrI : r ∈ Ioo 0 c := ⟨(le_max_right _ _).trans_lt hr,hrp.trans hp.2⟩
    obtain ⟨y,hry,hyp⟩ := exists_between (mono hrI hp hrp)
    have H := ((h hrI).1.1 x).above y hry
    have H' := measureReal_mono (μ := κ x) (Iic_subset_Iio.mpr hyp)
    exact (not_lt_of_ge H') (((le_max_left _ _).trans_lt hr).trans H)
  have hle := measureReal_mono (μ := κ x) (Iio_subset_Iic_self (a := q x p))
  have hi := le_antisymm (hle.trans hupper) hlower
  have hc' := le_antisymm hupper (hlower.trans hle)
  refine ⟨hi,hc',?_⟩
  have he : {q x p} = Iic (q x p) \ Iio (q x p) := by ext y; simp [le_antisymm_iff,eq_comm, and_comm]
  have hz : (κ x).real {q x p} = 0 := by
    rw [he,measureReal_diff Iio_subset_Iic_self measurableSet_Iio,hc',hi,sub_self]
  exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _)

end ExtremalQR.Curvature
