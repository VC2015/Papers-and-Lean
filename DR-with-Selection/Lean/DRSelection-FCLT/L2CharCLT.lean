import BoundedCharCLT
import Mathlib.MeasureTheory.Function.L2Space

/-! A square-integrable centered mark has the Gaussian characteristic-function
limit under iid scaling. The second-moment envelope controls the full line;
the cubic Taylor bound is used only pointwise near the origin. -/
open MeasureTheory ProbabilityTheory Complex Filter Finset
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.CLT

private noncomputable def remainder (t : ℝ) : ℂ :=
  exp (t * I) - (1 + t * I + (t * I)^2/2)

private theorem local_remainder (t : ℝ) (ht : |t| ≤ 1) : ‖remainder t‖ ≤ |t|^3 := by
  simpa only [remainder,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using
    taylor3 ((t:ℂ)*I) (by simpa only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using ht)

private theorem global_remainder (t : ℝ) : ‖remainder t‖ ≤ 4*t^2 := by
  have hab := sq_abs t
  by_cases ht : |t| ≤ 1
  · apply (local_remainder t ht).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg |t|),sq_nonneg t]
  · have h1 : 1 ≤ |t| := le_of_lt (lt_of_not_ge ht)
    let z : ℂ := (t:ℂ)*I
    have hz : ‖z‖ = |t| := by simp [z]
    have he : ‖exp z‖ = 1 := by simp [z]
    have hb := norm_sub_le (exp z) (1+z+z^2/2)
    have hc := norm_add_le (1+z) (z^2/2)
    have hd := norm_add_le (1:ℂ) z
    rw [norm_div,norm_pow,hz] at hc
    rw [Complex.norm_ofNat] at hc
    rw [norm_one,hz] at hd
    rw [he] at hb
    change ‖exp z - _‖ ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg t),sq_nonneg (|t|-1)]

private theorem remainder_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hLp : MemLp (fun x : ℝ => x) 2 μ) (hm : (∫ x, x ∂μ) = 0) (h : ℝ) :
    charFun μ h - (1 - (h:ℂ)^2 * ↑(∫ x, x^2 ∂μ)/2) = ∫ x, remainder (h*x) ∂μ := by
  let q (x : ℝ) : ℂ := 1 + ((h:ℂ) * I) * x + (-(h:ℂ)^2/2) * (↑(x^2 : ℝ) : ℂ)
  have iz : Integrable (fun x : ℝ => exp (↑(h*x)*I)) μ :=
    (integrable_const (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
      (ae_of_all _ (fun x => by rw [Complex.norm_exp]; simp))
  have ix := hLp.integrable one_le_two
  have ix2 := hLp.integrable_sq
  have ia := ix.ofReal.const_mul ((h:ℂ)*I)
  have ib := ix2.ofReal.const_mul (-(h:ℂ)^2/2)
  have iq : Integrable q μ := ((integrable_const (1:ℂ)).add ia).add ib
  have qmean : (∫ x, q x ∂μ) = 1 - (h:ℂ)^2 * (↑(∫ x, x^2 ∂μ):ℂ)/2 := by
    unfold q
    rw [integral_add (f := fun x : ℝ => (1:ℂ) + ((h:ℂ)*I)*x)
      (g := fun x : ℝ => (-(h:ℂ)^2/2)*(↑(x^2:ℝ):ℂ)) ((integrable_const _).add ia) ib,
      integral_add (f := fun _ : ℝ => (1:ℂ)) (g := fun x : ℝ => ((h:ℂ)*I)*x) (integrable_const _) ia]
    simp only [integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,integral_complex_ofReal,hm]
    have hx : (∫ x : ℝ, (x:ℂ) ∂μ) = 0 := by rw [integral_complex_ofReal (f := fun x : ℝ => x),hm,Complex.ofReal_zero]
    rw [hx]; ring
  rw [charFun_apply_real,← qmean]
  simp_rw [← Complex.ofReal_mul]
  rw [← integral_sub iz iq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [q,remainder,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,Complex.I_sq]
  ring

private noncomputable def centralScale (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹

private theorem scale_zero : Tendsto centralScale atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_inv_atTop_zero.comp hs

private theorem scale_sq {n : ℕ} (hn : 1 ≤ n) : (n:ℝ) * centralScale n ^ 2 = 1 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [centralScale,inv_pow,Real.sq_sqrt hn0.le,mul_inv_cancel₀ hn0.ne']

private theorem scaled_remainder_L1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hLp : MemLp (fun x : ℝ => x) 2 μ) :
    Tendsto (fun n : ℕ => ∫ x, (n:ℝ)*‖remainder (centralScale n*x)‖ ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun (n : ℕ) x => (n:ℝ)*‖remainder (centralScale n*x)‖)
    (f := fun _ => (0:ℝ)) (fun x : ℝ => 4*x^2)
    (by apply Eventually.of_forall; intro n; apply Continuous.aestronglyMeasurable; unfold remainder; fun_prop)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
      apply (mul_le_mul_of_nonneg_left (global_remainder _) (Nat.cast_nonneg n)).trans
      exact le_of_eq (by linear_combination (4*x^2) * scale_sq hn))
    (hLp.integrable_sq.const_mul 4)
    (by
      filter_upwards with x
      have hx : Tendsto (fun n => centralScale n * |x|) atTop (𝓝 0) := by simpa using scale_zero.mul_const |x|
      have hz : Tendsto (fun n => centralScale n * |x|^3) atTop (𝓝 0) := by simpa using scale_zero.mul_const (|x|^3)
      apply squeeze_zero' (.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) _ hz
      filter_upwards [eventually_ge_atTop 1,hx.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn hsmall
      have hpos : 0 ≤ centralScale n := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have ha : |centralScale n*x| = centralScale n*|x| := by rw [abs_mul,abs_of_nonneg hpos]
      have e := local_remainder (centralScale n*x) (ha.trans_le hsmall)
      rw [ha] at e
      exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)).trans (le_of_eq (by
        linear_combination (centralScale n * |x|^3) * scale_sq hn)))
  simpa only [integral_zero] using h

/-- The scalar characteristic-function CLT requires only a second moment.
Rescaling the mark also covers any fixed frequency. -/
theorem tendsto_charFun_pow_L2 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hLp : MemLp (fun x : ℝ => x) 2 μ) (hm : (∫ x, x ∂μ) = 0) :
    Tendsto (fun n : ℕ => charFun μ (Real.sqrt (n:ℝ))⁻¹ ^ n) atTop
      (𝓝 (Complex.exp (-(↑(∫ x, x^2 ∂μ) : ℂ)/2))) := by
  let v : ℝ := (∫ x, x^2 ∂μ)/2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv0 : Tendsto (fun n => (centralScale n)^2 * v) atTop (𝓝 0) := by simpa using (scale_zero.pow 2).mul_const v
  have hsmall : Tendsto (fun n => (centralScale n)^2 * v^2) atTop (𝓝 0) := by simpa using (scale_zero.pow 2).mul_const (v^2)
  have hbound := (scaled_remainder_L1 μ hLp).add hsmall
  rw [zero_add] at hbound
  have hgoal : Tendsto (fun n : ℕ => charFun μ (centralScale n) ^ n) atTop (𝓝 (Complex.exp (-(v:ℂ)))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hbound
    filter_upwards [eventually_ge_atTop 1,hv0.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn hsmallv
    let h := centralScale n
    let z : ℂ := -(↑(h^2*v) : ℂ)
    have hnorm := scale_sq hn
    change (n:ℝ)*h^2 = 1 at hnorm
    have hnormz : ‖z‖ = h^2*v := by
      rw [show z = -(↑(h^2*v):ℂ) from rfl,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) hv)]
    have hexp : exp z ^ n = exp (-(v:ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp [z]; push_cast
      have hcast : (n:ℂ)*(h:ℂ)^2 = 1 := by exact_mod_cast hnorm
      linear_combination -(v:ℂ)*hcast
    have hsg : ‖exp z‖ ≤ 1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hv)
    have e₁ : ‖charFun μ h - (1+z)‖ ≤ ∫ x, ‖remainder (h*x)‖ ∂μ := by
      have eq : 1+z = 1 - (h:ℂ)^2 * ↑(∫ x, x^2 ∂μ)/2 := by dsimp [z,v]; push_cast; ring
      rw [eq,remainder_integral μ hLp hm]
      exact norm_integral_le_integral_norm _
    have e₂ : ‖(1+z) - exp z‖ ≤ (h^2*v)^2 := by
      rw [norm_sub_rev,← hnormz,← sub_sub]
      exact Complex.norm_exp_sub_one_sub_id_le (hnormz.trans_le hsmallv)
    have htri := dist_triangle (charFun μ h) (1+z) (exp z)
    simp only [dist_eq_norm] at htri
    have err := htri.trans (add_le_add e₁ e₂)
    rw [← hexp,dist_eq_norm]
    calc
      _ ≤ (n:ℝ)*‖charFun μ h-exp z‖ := power_difference _ _ (norm_charFun_le_one _) hsg n
      _ ≤ (n:ℝ) * ((∫ x, ‖remainder (h*x)‖ ∂μ) + (h^2*v)^2) :=
        mul_le_mul_of_nonneg_left err (Nat.cast_nonneg n)
      _ = _ := by
        rw [integral_const_mul,mul_add]
        change _ = _ + h^2*v^2
        linear_combination (h^2*v^2)*hnorm
  convert hgoal using 3
  dsimp [v]; push_cast; ring

end DRSelection.CLT
