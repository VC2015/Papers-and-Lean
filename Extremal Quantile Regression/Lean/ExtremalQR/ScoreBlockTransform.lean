import ExtremalQR.SignedMixingScores
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

private def phase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- A separated past sum and future sum have characteristic-function
factorization error at most sixteen times the event mixing bound. -/
theorem phase_mixing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : Ω → ℝ) (mU : Measurable U) (mV : Measurable V) (α : ℝ)
    (mix : ∀ A, MeasurableSet A → ∀ D, MeasurableSet D →
      |P.real ((U ⁻¹' A) ∩ (V ⁻¹' D))-P.real (U ⁻¹' A)*P.real (V ⁻¹' D)| ≤ α) :
    ‖(∫ w, Complex.exp (((U w+V w:ℝ):ℂ)*Complex.I) ∂P) -
      (∫ w, Complex.exp ((U w:ℂ)*Complex.I) ∂P)*(∫ w, Complex.exp ((V w:ℂ)*Complex.I) ∂P)‖ ≤ 16*α := by
  let r (x : ℝ) := (phase x).re
  let h (x : ℝ) := (phase x).im
  have m : Measurable phase := Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.mul_const _)
  have mr : Measurable r := Complex.continuous_re.measurable.comp m
  have mh : Measurable h := Complex.continuous_im.measurable.comp m
  have br x : |r x| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (phase_norm x)
  have bh x : |h x| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (phase_norm x)
  let cov (f g : ℝ → ℝ) := (∫ w, f (U w)*g (V w) ∂P)-(∫ w, f (U w) ∂P)*(∫ w, g (V w) ∂P)
  have bd f g (mf : Measurable f) (mg : Measurable g) (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
      |cov f g| ≤ 4*α := by
    convert bounded_score_covariance P U V mU mV f g mf mg 1 zero_lt_one bf bg α mix using 1; norm_num [cov]
  have ip (W : Ω → ℝ) (mw : Measurable W) : Integrable (fun w => phase (W w)) P :=
    (integrable_const (1:ℝ)).mono' (m.comp mw).aestronglyMeasurable (.of_forall fun w => (phase_norm _).le)
  have ig (f g : ℝ → ℝ) (mf : Measurable f) (mg : Measurable g) (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
      Integrable (fun w => f (U w)*g (V w)) P := (integrable_const (1:ℝ)).mono'
        ((mf.comp mU).mul (mg.comp mV)).aestronglyMeasurable (.of_forall fun w => by
          change |_*_| ≤ 1; rw [abs_mul]; exact mul_le_one₀ (bf _) (abs_nonneg _) (bg _))
  have realpart (W : Ω → ℝ) (mw : Measurable W) : (∫ w, phase (W w) ∂P).re = ∫ w, r (W w) ∂P :=
    (integral_re (ip W mw)).symm
  have imagpart (W : Ω → ℝ) (mw : Measurable W) : (∫ w, phase (W w) ∂P).im = ∫ w, h (W w) ∂P :=
    (integral_im (ip W mw)).symm
  let err := (∫ w, phase (U w+V w) ∂P)-(∫ w, phase (U w) ∂P)*(∫ w, phase (V w) ∂P)
  have re (x y) : r (x+y) = r x*r y-h x*h y := congrArg Complex.re (phase_add x y)
  have im (x y) : h (x+y) = r x*h y+h x*r y := congrArg Complex.im (phase_add x y)
  have er : err.re = cov r r-cov h h := by
    dsimp only [err,cov,Complex.sub_re,Complex.mul_re]
    rw [realpart _ (mU.add mV),realpart U mU,realpart V mV,imagpart U mU,imagpart V mV]
    simp_rw [re]
    rw [integral_sub (ig r r mr mr br br) (ig h h mh mh bh bh)]; ring
  have ei : err.im = cov r h+cov h r := by
    dsimp only [err,cov,Complex.sub_im,Complex.mul_im]
    rw [imagpart _ (mU.add mV),realpart U mU,realpart V mV,imagpart U mU,imagpart V mV]
    simp_rw [im]
    rw [integral_add (ig r h mr mh br bh) (ig h r mh mr bh br)]; ring
  apply (Complex.norm_le_abs_re_add_abs_im err).trans
  rw [er,ei]
  linarith only [abs_sub (cov r r) (cov h h),abs_add_le (cov r h) (cov h r),
    bd r r mr mr br br,bd h h mh mh bh bh,bd r h mr mh br bh,bd h r mh mr bh br]

/-- Factor the joint transform of consecutive retained blocks using the
full-observation mixing bound across the gaps. -/
theorem retained_block_transform {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → E) (mZ : ∀ i, Measurable (Z i))
    (f : E → ℝ) (mf : Measurable f) (b g : ℕ) (α : ℝ) (ha : 0 ≤ α)
    (mix : ∀ i U, MeasurableSet[observationField Z (Iic i)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (i+g))] V →
      |P.real (U ∩ V)-P.real U*P.real V| ≤ α) (k : ℕ) :
    let block := fun j w => ∑ i ∈ Finset.range b, f (Z (j*(b+g)+i) w)
    ‖(∫ w, Complex.exp (((∑ j ∈ Finset.range k, block j w:ℝ):ℂ)*Complex.I) ∂P) -
        ∏ j ∈ Finset.range k, ∫ w, Complex.exp ((block j w:ℂ)*Complex.I) ∂P‖ ≤ (k:ℝ)*16*α := by
  intro block
  let S := fun k w => ∑ j ∈ Finset.range k, block j w
  let F := fun j => ∫ w, phase (block j w) ∂P
  let E := fun k => ∫ w, phase (S k w) ∂P
  change ‖E k-∏ j ∈ Finset.range k, F j‖ ≤ _
  have mb (j) : Measurable (block j) := Finset.measurable_sum _ fun i _ => mf.comp (mZ _)
  have ms (j) : Measurable (S j) := Finset.measurable_sum _ fun i _ => mb i
  have small (j) : ‖F j‖ ≤ 1 := (norm_integral_le_integral_norm _).trans_eq (by simp [phase_norm])
  have sep (j) : ‖E (j+1)-E j*F j‖ ≤ 16*α := by
    have eq (w) : S (j+1) w = S j w+block j w := Finset.sum_range_succ _ _
    dsimp only [E,F]; simp_rw [eq]
    cases j with
    | zero => simp [S,phase,ha]
    | succ j =>
      apply phase_mixing P _ _ (ms _) (mb _)
      intro U mU V mV
      let t := j*(b+g)+b
      have mPast : Measurable[observationField Z (Iic t)] (S (j+1)) := by
        apply Finset.measurable_sum
        intro l hl
        apply Finset.measurable_sum
        intro i hi
        apply mf.comp
        exact fun A mA => field_hit Z (I := Iic t)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hl))) (Finset.mem_range.mp hi).le) mA
      have mFuture : Measurable[observationField Z (Ici (t+g))] (block (j+1)) := by
        apply Finset.measurable_sum
        intro i _
        apply mf.comp
        exact fun A mA => field_hit Z (I := Ici (t+g))
          (show t+g ≤ (j+1)*(b+g)+i by dsimp [t]; rw [Nat.succ_mul]; omega) mA
      exact mix t _ (mPast mU) _ (mFuture mV)
  induction k with
  | zero => simp [E,S,phase]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    calc
      _ = ‖(E (k+1)-E k*F k)+(E k-(∏ j ∈ Finset.range k,F j))*F k‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 16*α + ((k:ℝ)*16*α)*1 := by
        rw [norm_mul]; exact add_le_add (sep k) (mul_le_mul ih (small k) (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring
end
end ExtremalQR.PointProcess
