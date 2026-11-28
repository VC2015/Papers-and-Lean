import ExtremalQR.MixingCrossingVariance
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace ExtremalQR.PointProcess
noncomputable section

/-- Weak law for a row-dependent centered design function. Its eventual
uniform bound suffices when forming the feasible spacing at the sample mean. -/
theorem mixing_design_weak_law {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → E) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (M φ : ℝ) (hm : 0 ≤ M) (decay : 2 < φ)
    (mix : ∀ i s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic i)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (i+s))] V →
      |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (g : ℕ → E → ℝ) (mg : ∀ n, Measurable (g n)) (B : ℝ)
    (bd : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ B) (center : ∀ᶠ n in atTop, (∫ x, g n x ∂ν) = 0) :
    ∀ r > 0, Tendsto (fun n : ℕ => P {w | r ≤ |(∑ i ∈ Finset.range n, g n (Z i w))/(n:ℝ)|}) atTop (𝓝 0) := by
  classical
  let f := fun n => if ∀ x, |g n x| ≤ B then g n else fun _ => 0
  have mf n : Measurable (f n) := by dsimp [f]; split <;> first | exact mg n | exact measurable_const
  let C := |B|+1
  have cp : 0 < C := by dsimp [C]; positivity
  have hf n x : |f n x| ≤ C := by
    dsimp [f]; split
    · rename_i h; dsimp [C]; linarith [h x,le_abs_self B]
    · simpa using cp.le
  have nn : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := (eventually_gt_atTop (0:ℕ)).mono fun n h => by exact_mod_cast h
  have small : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.const_div_atTop _
  let V := fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f n ∘ Z i
  have var : Tendsto (fun n => variance (V n) P) atTop (𝓝 0) := by
    have h := mixing_crossing_variance P ν Z marg f mf C cp hf (fun n => (n:ℝ)) (fun _ => 1)
      nn (.of_forall fun _ => zero_le_one) small 1 M (1/2) φ zero_le_one hm (by norm_num) (by norm_num)
      (by norm_num; exact decay) (by simpa using small)
      (.of_forall fun n => ⟨univ,MeasurableSet.univ,by simp,by simp⟩) mix
    simpa only [V,←sq,Real.sqrt_sq (Nat.cast_nonneg _)] using h
  have lp n i : MemLp (f n ∘ Z i) 2 P := MemLp.of_bound ((mf n).comp (marg i).measurable).aestronglyMeasurable C
    (.of_forall fun _ => hf _ _)
  have v2 n : MemLp (V n) 2 P := (memLp_finset_sum' (Finset.range n) fun i _ => lp n i).const_smul _
  intro r hr
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (var.div_const (r^2))
  simp only [zero_div,ENNReal.ofReal_zero,Function.comp_def] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (.of_forall fun _ => zero_le _) _
  filter_upwards [bd,center] with n bn cn
  have hn i : (∫ w, f n (Z i w) ∂P) = 0 := by
    rw [← show (∫ x, f n x ∂ν) = 0 by simpa only [f,if_pos bn] using cn,← (marg i).map_eq,
      integral_map (marg i).measurable.aemeasurable (mf n).aestronglyMeasurable]
  have ig i : Integrable (fun w => f n (Z i w)) P := (lp n i).integrable one_le_two
  have zero : (∫ w, V n w ∂P) = 0 := by
    simp only [V,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,integral_const_mul,
      integral_finset_sum _ (fun i _ => ig i),hn,Finset.sum_const_zero,mul_zero]
  have cheb := meas_ge_le_variance_div_sq (v2 n) hr
  rw [zero] at cheb
  simpa only [V,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,sub_zero,f,if_pos bn,div_eq_inv_mul] using cheb
end
end ExtremalQR.PointProcess
