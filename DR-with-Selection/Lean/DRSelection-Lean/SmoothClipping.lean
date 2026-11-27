import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A continuously differentiable clipping function agrees with the
identity on the given interval. Each end is rounded across a strip of
width ε, and the clipped value is constant beyond that strip. -/
open Filter Set
open scoped Topology
noncomputable section
namespace DRSelection.Clipping

private noncomputable def sqPos (x : ℝ) := (max x 0)^2

private theorem sqPos_deriv (x : ℝ) : HasDerivAt sqPos (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [sqPos,max_eq_right hy.le]
  · rw [max_self,mul_zero,hasDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [(Asymptotics.isLittleO_pow_id (𝕜:=ℝ) (n:=2) (by norm_num)).bound hc] with y hy
    by_cases nonneg : 0 ≤ y
    · simpa [sqPos,max_eq_left nonneg] using hy
    · simp [sqPos,max_eq_right (le_of_not_ge nonneg),mul_nonneg hc.le (abs_nonneg y)]
  · rw [max_eq_left hx.le]
    have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa using (hasDerivAt_id x).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [sqPos,max_eq_left hy.le]

private noncomputable def bend (e t : ℝ) := (sqPos t - sqPos (t-e))/(2*e)
private noncomputable def bendSlope (e t : ℝ) := (2 * max t 0 - 2 * max (t-e) 0)/(2*e)

private theorem bend_deriv (e t : ℝ) : HasDerivAt (bend e) (bendSlope e t) t := by
  simpa [bend,bendSlope,Function.comp_def] using
    ((sqPos_deriv t).sub ((sqPos_deriv (t-e)).comp t ((hasDerivAt_id t).sub_const e))).div_const (2*e)

noncomputable def clip (l u e x : ℝ) := x - bend e (x-u) + bend e (l-x)
noncomputable def slope (l u e x : ℝ) := 1 - bendSlope e (x-u) - bendSlope e (l-x)

theorem clip_strict (l u e x : ℝ) : HasStrictDerivAt (clip l u e) (slope l u e x) x := by
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt
  · apply Eventually.of_forall
    intro z
    have hd := ((hasDerivAt_id z).sub ((bend_deriv e (z-u)).comp z ((hasDerivAt_id z).sub_const u))).add
      ((bend_deriv e (l-z)).comp z ((hasDerivAt_id z).const_sub l))
    simpa [clip,slope,Function.comp_def,sub_eq_add_neg] using hd
  · unfold slope bendSlope
    fun_prop

private theorem bend_zero {e t : ℝ} (h : t ≤ 0) (he : 0 < e) : bend e t = 0 := by
  simp [bend,sqPos,max_eq_right h,max_eq_right (show t-e ≤ 0 by linarith)]

private theorem bend_tail {e t : ℝ} (h : e ≤ t) (he : 0 < e) : bend e t = t-e/2 := by
  simp only [bend,sqPos,max_eq_left (he.le.trans h),max_eq_left (sub_nonneg.mpr h)]
  field_simp
  ring

private theorem bendSlope_zero {e t : ℝ} (h : t ≤ 0) (he : 0 < e) : bendSlope e t = 0 := by
  simp [bendSlope,max_eq_right h,max_eq_right (show t-e ≤ 0 by linarith)]

private theorem bendSlope_mem {e : ℝ} (he : 0 < e) (t : ℝ) : bendSlope e t ∈ Icc 0 1 := by
  by_cases h : t ≤ 0
  · simp [bendSlope_zero h he]
  have ht : 0 ≤ t := (lt_of_not_ge h).le
  by_cases he' : e ≤ t
  · simp only [bendSlope,max_eq_left ht,max_eq_left (sub_nonneg.mpr he')]
    rw [show 2*t-2*(t-e) = 2*e by ring,div_self (by positivity : 2*e ≠ 0)]
    simp
  · simp only [bendSlope,max_eq_left ht,max_eq_right (show t-e ≤ 0 by linarith),mul_zero,sub_zero]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

theorem slope_mem {l u e : ℝ} (h : l ≤ u) (he : 0 < e) (x : ℝ) :
    slope l u e x ∈ Icc 0 1 := by
  unfold slope
  by_cases hu : x ≤ u
  · rw [bendSlope_zero (sub_nonpos.mpr hu) he]
    have hi := bendSlope_mem he (l-x)
    exact ⟨by linarith [hi.2],by linarith [hi.1]⟩
  · rw [bendSlope_zero (show l-x ≤ 0 by linarith) he]
    have hi := bendSlope_mem he (x-u)
    exact ⟨by linarith [hi.2],by linarith [hi.1]⟩

theorem clip_identity {l u e x : ℝ} (h : x ∈ Icc l u) (he : 0 < e) : clip l u e x = x := by
  rw [clip,bend_zero (sub_nonpos.mpr h.2) he,bend_zero (sub_nonpos.mpr h.1) he]
  ring

theorem clip_right {l u e x : ℝ} (h : l ≤ u) (he : 0 < e) (hx : u+e ≤ x) :
    clip l u e x = u+e/2 := by
  rw [clip,bend_tail (show e ≤ x-u by linarith) he,bend_zero (show l-x ≤ 0 by linarith) he]
  ring

theorem clip_left {l u e x : ℝ} (h : l ≤ u) (he : 0 < e) (hx : x ≤ l-e) :
    clip l u e x = l-e/2 := by
  rw [clip,bend_zero (show x-u ≤ 0 by linarith) he,bend_tail (show e ≤ l-x by linarith) he]
  ring

theorem clip_mem {l u e : ℝ} (h : l ≤ u) (he : 0 < e) (x : ℝ) :
    clip l u e x ∈ Icc (l-e) (u+e) := by
  have mono : Monotone (clip l u e) :=
    monotone_of_deriv_nonneg (fun y => (clip_strict l u e y).hasDerivAt.differentiableAt)
      (fun y => (clip_strict l u e y).hasDerivAt.deriv.symm ▸ (slope_mem h he y).1)
  have left := mono (min_le_right (l-e) x)
  have right := mono (le_max_left x (u+e))
  rw [clip_left h he (min_le_left _ _)] at left
  rw [clip_right h he (le_max_right _ _)] at right
  exact ⟨by linarith,by linarith⟩

end DRSelection.Clipping
