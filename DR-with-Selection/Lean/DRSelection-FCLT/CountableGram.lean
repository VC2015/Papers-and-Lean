import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import GridGaussianLaw
open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace BigOperators
noncomputable section
namespace DRSelection.CountableGaussian
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def coeff (f : ℕ → H) (m i : ℕ) : ℝ :=
  if i = m then 1 else if i < m then
    inner (gramSchmidt ℝ f i) (f m) / ‖gramSchmidt ℝ f i‖^2 else 0

noncomputable def loading (f : ℕ → H) (m i : ℕ) : ℝ := coeff f m i * ‖gramSchmidt ℝ f i‖

theorem loading_above (f : ℕ → H) {m i : ℕ} (h : m < i) : loading f m i = 0 := by
  simp [loading,coeff,h.ne',not_lt.mpr h.le]

private theorem recover (f : ℕ → H) {m N : ℕ} (hm : m < N) :
    (∑ i ∈ range N, coeff f m i • gramSchmidt ℝ f i) = f m := by
  have hshort : (∑ i ∈ range (m+1), coeff f m i • gramSchmidt ℝ f i) = f m := by
    rw [sum_range_succ, gramSchmidt_def'' ℝ f m,add_comm]
    simp only [coeff,if_pos,one_smul]
    congr 1
    rw [show Finset.Iio m = range m by ext i; simp]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    simp [hh,hh.ne]
  rw [← hshort]
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  have hh : m < i := by simpa using hi
  simp [coeff,hh.ne',not_lt.mpr hh.le]

/-- The lower triangular factor realizes every finite block of a countable
Gram kernel simultaneously, including linearly dependent score vectors. -/
theorem gram_loading {f : ℕ → H} {m l N : ℕ} (hm : m < N) (hl : l < N) :
    (∑ i : Fin N, loading f m i * loading f l i) = inner (f m) (f l) := by
  rw [← recover f hm, ← recover f hl, sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right]
  rw [Fin.sum_univ_eq_sum_range (fun i => loading f m i * loading f l i)]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_self_eq_norm_sq]
    unfold loading
    ring
  · intro j _ hj
    rw [gramSchmidt_orthogonal ℝ f hj.symm]
    ring

end DRSelection.CountableGaussian
