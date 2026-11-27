import GaussianCurve

/-! In the nonsingular model, both outcome events have positive probability
in each of the two selection strata. -/
open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace DRSelection.Gaussian

theorem phi_strict_bounds (x : ℝ) : 0 < Phi x ∧ Phi x < 1 :=
  ⟨(phi_mem_unit (x-1)).1.trans_lt (phi_strictMono (by linarith)),
   (phi_strictMono (show x < x+1 by linarith)).trans_le (phi_mem_unit _).2⟩

private theorem integral_inside {γ : Measure ℝ} [IsFiniteMeasure γ]
    {s : Set ℝ} {f : ℝ → ℝ} (hm : 0 < γ s)
    (hi : Integrable f γ) (hb : ∀ x, 0 < f x ∧ f x < 1) :
    0 < ∫ x in s, f x ∂γ ∧ (∫ x in s, f x ∂γ) < γ.real s := by
  have pos {g : ℝ → ℝ} (ig : Integrable g γ) (hp : ∀ x, 0 < g x) :
      0 < ∫ x in s, g x ∂γ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => (hp x).le)) ig.integrableOn).2
    exact hm.trans_le (measure_mono fun x hx => ⟨(hp x).ne',hx⟩)
  refine ⟨pos hi (fun x => (hb x).1), ?_⟩
  have h := pos (g := fun x => 1-f x) ((integrable_const 1).sub hi)
      (fun x => sub_pos.mpr (hb x).2)
  simpa only [integral_sub (integrable_const 1) hi.integrableOn, setIntegral_const,
    smul_eq_mul, mul_one, sub_pos] using h

theorem strict_cells {m r c d : ℝ} (hr : |r| < 1) (cuts : c < d) :
    0 < curve m c r ∧ curve m c r < Phi c ∧ curve m c r < curve m d r ∧
      curve m d r - curve m c r < Phi d - Phi c := by
  let γ := gaussianReal 0 1
  let f := fun v : ℝ => Phi (m / Real.sqrt (1 - r^2) + (-r / Real.sqrt (1-r^2))*v)
  have hi : Integrable f γ := by
    apply (integrable_const (μ := γ) (1 : ℝ)).mono'
    · apply (phi_continuous.comp _).aestronglyMeasurable
      exact continuous_const.add (continuous_const.mul continuous_id)
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phi_mem_unit _).1]
        exact (phi_mem_unit _).2
  have hb (x : ℝ) : 0 < f x ∧ f x < 1 := phi_strict_bounds _
  have hdj : Disjoint (Iic c) (Ioc c d) :=
    Set.disjoint_left.mpr (fun _ h k => (not_lt.mpr h) k.1)
  have split : (∫ x in Iic d, f x ∂γ) = (∫ x in Iic c, f x ∂γ) + ∫ x in Ioc c d, f x ∂γ := by
    rw [← Iic_union_Ioc_eq_Iic cuts.le]
    exact setIntegral_union hdj measurableSet_Ioc hi.integrableOn hi.integrableOn
  have prob (t : ℝ) : γ.real (Iic t) = Phi t := (phi_eq_gaussian_probability t).symm
  have diff : γ.real (Ioc c d) = Phi d - Phi c := by
    have h := measureReal_union (μ := γ) hdj measurableSet_Ioc
    rw [Iic_union_Ioc_eq_Iic cuts.le, prob, prob] at h
    linarith
  have hmL : 0 < γ (Iic c) := by
    by_contra! hz
    have val := (phi_strict_bounds c).1
    rw [←prob, Measure.real, nonpos_iff_eq_zero.mp hz] at val
    simp at val
  have hmR : 0 < γ (Ioc c d) := by
    by_contra! hz
    have val : 0 < γ.real (Ioc c d) := diff ▸ sub_pos.mpr (phi_strictMono cuts)
    rw [Measure.real, nonpos_iff_eq_zero.mp hz] at val
    simp at val
  have hl := integral_inside hmL hi hb
  have hd := integral_inside hmR hi hb
  rw [prob] at hl
  rw [diff] at hd
  rw [curve_eq_phi2 m c r hr, curve_eq_phi2 m d r hr]
  change 0 < ∫ x in Iic c, f x ∂γ ∧ (∫ x in Iic c, f x ∂γ) < Phi c ∧
    (∫ x in Iic c, f x ∂γ) < (∫ x in Iic d, f x ∂γ) ∧
    (∫ x in Iic d, f x ∂γ) - (∫ x in Iic c, f x ∂γ) < Phi d - Phi c
  rw [split]
  exact ⟨hl.1,hl.2,by linarith [hd.1],by linarith [hd.2]⟩

end DRSelection.Gaussian
