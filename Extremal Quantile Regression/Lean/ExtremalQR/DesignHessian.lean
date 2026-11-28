import ExtremalQR.Intermediate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The matrix in (5.5) is a positive weighting of the design second moments.
Consequently it is invertible under R2, and its quadratic form controls the
squared coefficient norm. -/
open Filter MeasureTheory Set Metric
open scoped Topology
namespace ExtremalQR.DesignHessian

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ

private theorem coercive_of_positive (M : Matrix (Fin d) (Fin d) ℝ)
    (hp : ∀ z : V d, z ≠ 0 → 0 < M.toBilin' z z) :
    ∃ h > 0, ∀ z : V d, h*‖z‖^2 ≤ M.toBilin' z z := by
  let S := sphere (0 : V d) 1
  have cont : Continuous (fun z : V d => M.toBilin' z z) := by
    simp only [Matrix.toBilin'_apply]
    fun_prop
  by_cases he : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:V d) 1).exists_isMinOn he cont.continuousOn
    have hn : ‖z‖ = 1 := by simpa [S,mem_sphere] using hz
    have hpz := hp z (by intro h; simp [h] at hn)
    refine ⟨_,hpz,?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hunit : ‖x‖⁻¹ • x ∈ S := by
      simp [S,mem_sphere,norm_smul,abs_of_pos (inv_pos.mpr hnx),hnx.ne']
    have H := hmin hunit
    change M.toBilin' z z ≤ M.toBilin' (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) at H
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at H
    rw [← le_div_iff₀ (sq_pos_of_pos hnx)]
    convert H using 1
    ring
  · refine ⟨1,zero_lt_one,fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact False.elim (he ⟨‖x‖⁻¹ • x,by
      simp [S,mem_sphere,norm_smul,abs_of_pos (inv_pos.mpr hnx),hnx.ne']⟩)

/-- Invertibility and coercivity of the weighted design Hessian follow from
integrability of bounded regressors, a bounded positive weight, and the
positive-definite unweighted second moment of R2. -/
theorem exists_hessian (μ : Measure X) [IsProbabilityMeasure μ] (row : X → V d)
    (meas : ∀ i, Measurable (fun x => row x i)) (B : Fin d → NNReal) (hb : ∀ i x, |row x i| ≤ B i)
    (w : X → ℝ) (hw : Measurable w) {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, w x ∈ Icc lo hi)
    (rank : ∀ z : V d, z ≠ 0 → 0 < ∫ x, (∑ i, row x i*z i)^2 ∂μ) :
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ z t, H z t = H t z) ∧
      (∃ h > 0, ∀ z : V d, h*‖z‖^2 ≤ H z z) ∧
      ∀ z, H z z = ∫ x, (∑ i, row x i*z i)^2 * w x ∂μ := by
  let M : Matrix (Fin d) (Fin d) ℝ := fun i j => ∫ x, row x i*row x j*w x ∂μ
  have term (i j) : Integrable (fun x => row x i*row x j*w x) μ := by
    apply (integrable_const ((B i:ℝ)*B j*hi)).mono' (((meas i).mul (meas j)).mul hw).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (hlo.trans_le (bound x).1)]
    exact mul_le_mul (mul_le_mul (hb i x) (hb j x) (abs_nonneg _) (B i).coe_nonneg)
      (bound x).2 (hlo.trans_le (bound x).1).le (by positivity)
  have moment (a b : V d) : M.toBilin' a b =
      ∫ x, (∑ i, row x i*a i)*(∑ i, row x i*b i)*w x ∂μ := by
    let f := fun i j x => (a i*b j)*(row x i*row x j*w x)
    have hi' i j : Integrable (f i j) μ := (term i j).const_mul _
    have he x : (∑ i, row x i*a i)*(∑ j, row x j*b j)*w x = ∑ i, ∑ j, f i j x := by
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
    simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi' i j)]
    simp_rw [integral_finset_sum _ (fun j _ => hi' _ j)]
    rw [Matrix.toBilin'_apply]
    simp only [f,integral_const_mul,M]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring
  have diag (a : V d) : M.toBilin' a a = ∫ x, (∑ i, row x i*a i)^2*w x ∂μ := by simpa [pow_two] using moment a a
  have sqInt (a : V d) : Integrable (fun x => (∑ i, row x i*a i)^2) μ := by
    let D := ∑ i, (B i:ℝ)*|a i|
    apply (integrable_const (D^2)).mono' ((Finset.measurable_sum _ fun i _ => (meas i).mul_const (a i)).pow_const 2).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply sq_le_sq'
    · have h := Finset.abs_sum_le_sum_abs (fun i => row x i*a i) Finset.univ
      have h' : |∑ i, row x i*a i| ≤ D := h.trans (Finset.sum_le_sum
        (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb i x) (abs_nonneg _)))
      exact (abs_le.mp h').1
    · apply (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans _)
      exact Finset.sum_le_sum (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb i x) (abs_nonneg _))
  have hp a (ha : a ≠ 0) : 0 < M.toBilin' a a := by
    rw [diag]
    have h := mul_pos (rank a ha) hlo
    rw [← integral_mul_const] at h
    apply h.trans_le
    have hI : Integrable (fun x => (∑ i, row x i*a i)^2*w x) μ :=
      (sqInt a).mul_of_top_left (MemLp.of_bound hw.aestronglyMeasurable hi (ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs,abs_of_pos (hlo.trans_le (bound x).1)] using (bound x).2))
    exact integral_mono ((sqInt a).mul_const _) hI (fun x => mul_le_mul_of_nonneg_left (bound x).1 (sq_nonneg _))
  have inj : Function.Injective M.toBilin' := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_cases he : x = 0
    · exact he
    · have H := hp x he
      simp [hx] at H
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.toBilin')
    Subspace.dual_finrank_eq.symm).mp inj
  refine ⟨LinearEquiv.ofBijective M.toBilin' ⟨inj,surj⟩,?_,coercive_of_positive M hp,diag⟩
  intro z t
  change M.toBilin' z t = M.toBilin' t z
  simp only [moment]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

end ExtremalQR.DesignHessian
