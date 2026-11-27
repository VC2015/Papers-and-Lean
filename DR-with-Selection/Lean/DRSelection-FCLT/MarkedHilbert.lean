import HilbertTarget
import MarkedEmpirical
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.Empirical DRSelection.CountableGaussian
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace DRSelection.MarkedLimit
variable {S : Type*} [MeasurableSpace S]

noncomputable def centeredLp (μ : Measure S) (A : Set S) (mark : S → ℝ)
    (h : MemLp (centeredCell μ A mark) 2 μ) : Lp ℝ 2 μ := h.toLp _

theorem cell_memLp (μ : Measure S) [IsProbabilityMeasure μ] (A : Set S)
    (hA : MeasurableSet A) (mark : S → ℝ) (hm : Measurable mark)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s, |mark s| ≤ M) :
    MemLp (centeredCell μ A mark) 2 μ := by
  have hh := singleMoments μ A hA mark hm hM hb
  exact MemLp.of_bound ((hm.indicator hA).sub measurable_const).aestronglyMeasurable (2*M)
    (ae_of_all μ hh.1)

theorem cell_inner (μ : Measure S) {A B : Set S} (mark : S → ℝ)
    (ha : MemLp (centeredCell μ A mark) 2 μ) (hb : MemLp (centeredCell μ B mark) 2 μ) :
    inner (centeredLp μ A mark ha) (centeredLp μ B mark hb) =
      ∫ z, centeredCell μ A mark z * centeredCell μ B mark z ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with z h1 h2
  unfold centeredLp
  rw [h1,h2]
  change centeredCell μ B mark z * centeredCell μ A mark z = _
  ring

/-- In the population Hilbert space, centering decreases the second
moment of a threshold strip. The bound is valid for signed marks. -/
theorem marked_curve_bound (μ : Measure S) [IsProbabilityMeasure μ]
    (Y mark : S → ℝ) (hy : Measurable Y) (hm : Measurable mark)
    {M L : ℝ} (hM : 0 ≤ M) (hb : ∀ z, |mark z| ≤ M)
    (strip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ.real (Y ⁻¹' Ioc a b) ≤ L*(b-a)) :
    let f := fun t => centeredLp μ (Y ⁻¹' Iic t) mark
      (cell_memLp μ _ (hy measurableSet_Iic) mark hm hM hb)
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖f s - f t‖^2 ≤ (M^2*L)*|s-t| := by
  dsimp only
  let f := fun t => centeredLp μ (Y ⁻¹' Iic t) mark (cell_memLp μ _ (hy measurableSet_Iic) mark hm hM hb)
  have hi : Integrable mark μ := (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hordered (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1) :
      ‖f b - f a‖^2 ≤ (M^2*L)*|b-a| := by
    let A := Y ⁻¹' Ioc a b
    let hA : MeasurableSet A := hy measurableSet_Ioc
    have hiB := hi.indicator (hy measurableSet_Iic (t := Iic b))
    have hiA := hi.indicator (hy measurableSet_Iic (t := Iic a))
    have pt (z : S) : A.indicator mark z =
        (Y ⁻¹' Iic b).indicator mark z - (Y ⁻¹' Iic a).indicator mark z := by
      by_cases h : Y z ≤ a
      · simp [A,h,h.trans hab,not_lt_of_ge h]
      · by_cases h' : Y z ≤ b <;> simp [A,h,h',lt_of_not_ge h]
    have eq : f b - f a = centeredLp μ A mark (cell_memLp μ A hA mark hm hM hb) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (f b) (f a),
        (cell_memLp μ _ (hy measurableSet_Iic (t := Iic b)) mark hm hM hb).coeFn_toLp,
        (cell_memLp μ _ (hy measurableSet_Iic (t := Iic a)) mark hm hM hb).coeFn_toLp,
        (cell_memLp μ A hA mark hm hM hb).coeFn_toLp] with z hsub h1 h2 h3
      change (f b - f a) z = _
      rw [hsub]
      change (cell_memLp μ _ (hy measurableSet_Iic (t:=Iic b)) mark hm hM hb).toLp _ z - (cell_memLp μ _ (hy measurableSet_Iic (t:=Iic a)) mark hm hM hb).toLp _ z = _
      rw [h1,h2]
      change _ = (cell_memLp μ A hA mark hm hM hb).toLp _ z
      rw [h3]
      simp only [centeredCell,pt,integral_sub hiB hiA]
      ring
    rw [eq,←real_inner_self_eq_norm_sq,cell_inner]
    have h2 := (singleMoments μ A hA mark hm hM hb).2.2.1
    apply (show (∫ z, centeredCell μ A mark z * centeredCell μ A mark z ∂μ) ≤ M^2*μ.real A by
      simpa only [pow_two] using h2).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hab),mul_assoc]
    exact mul_le_mul_of_nonneg_left (strip a b ha hab hb') (sq_nonneg _)
  intro s hs t ht
  rcases le_total s t with h | h
  · simpa only [norm_sub_rev (f t),abs_sub_comm t s] using hordered s t hs.1 h ht.2
  · exact hordered t s ht.1 h hs.2

end DRSelection.MarkedLimit
