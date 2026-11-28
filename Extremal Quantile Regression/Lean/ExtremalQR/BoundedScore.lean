import ExtremalQR.IntermediateScore
import ExtremalQR.BernoulliTransform
import ExtremalQR.ProjectedMoments
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Complex Filter
open scoped Topology

namespace ExtremalQR.IntermediateScore

/-- Gaussian comparison for a bounded centered projection. The second moment
multiplies the cubic Taylor error, so a rare-event score gives a smaller
error than a bound based only on its maximum magnitude. -/
theorem projected_factor_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B v u : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |x| ≤ B)
    (hzero : ∫ x, x ∂μ = 0) (hv : ∫ x, x^2 ∂μ = v) (hu : B*|u| ≤ 1) :
    ‖charFun μ u - Complex.exp (((-(v*u^2/2) : ℝ):ℂ))‖ ≤ 2*B*v*|u|^3 := by
  have hlp : MemLp (fun x : ℝ => x) 2 μ := MemLp.of_bound aestronglyMeasurable_id B hb
  have hi : Integrable (fun x : ℝ => x) μ := hlp.integrable one_le_two
  have hi2 : Integrable (fun x : ℝ => x^2) μ := hlp.integrable_sq
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg (fun x => sq_nonneg x)
  have hvB : v ≤ B^2 := by
    rw [← hv]
    calc
      _ ≤ ∫ _ : ℝ, B^2 ∂μ := by
        apply integral_mono_ae hi2 (integrable_const _)
        filter_upwards [hb] with x hx
        exact sq_le_sq.mpr (hx.trans (le_abs_self B))
      _ = _ := by simp
  let a : ℂ := (u:ℂ)*I
  let b : ℂ := -(u:ℂ)^2/2
  let P (x : ℝ) : ℂ := (1:ℂ) + a*(x:ℂ) + b*((x^2 : ℝ):ℂ)
  have hP x : P x = poly (u*x) := by
    dsimp [P, poly, a, b]
    push_cast
    ring
  have hint₁ : Integrable (fun x : ℝ => (1:ℂ) + a*(x:ℂ)) μ :=
    (integrable_const (1:ℂ)).add (hi.ofReal.const_mul _)
  have hint₂ : Integrable (fun x : ℝ => b*((x^2 : ℝ):ℂ)) μ := hi2.ofReal.const_mul _
  have hintP : Integrable P μ := hint₁.add hint₂
  have hEP : ∫ x, P x ∂μ = 1 + ((-(v*u^2/2) : ℝ):ℂ) := by
    have hlinear : ∫ x : ℝ, (1:ℂ) + a*(x:ℂ) ∂μ =
        (∫ _ : ℝ, (1:ℂ) ∂μ) + (∫ x : ℝ, a*(x:ℂ) ∂μ) :=
      integral_add (integrable_const (1:ℂ)) (hi.ofReal.const_mul a)
    unfold P
    rw [integral_add hint₁ hint₂, hlinear,
      integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      hzero, hv]
    simp [b]
    ring
  let e (x : ℝ) : ℂ := Complex.exp (((u*x : ℝ):ℂ)*I)
  have hie : Integrable e μ := by
    apply (integrable_const (1:ℝ)).mono'
    · have hc : Continuous e := by dsimp [e]; fun_prop
      exact hc.aestronglyMeasurable
    · exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I (u*x)).le
  have he : ∫ x, e x ∂μ = charFun μ u := by simp [e, charFun_apply_real]
  have hΔ : ‖charFun μ u - (1 + ((-(v*u^2/2) : ℝ):ℂ))‖ ≤ B*v*|u|^3 := by
    rw [← he, ← hEP, ← integral_sub hie hintP]
    calc
      _ ≤ ∫ x, (B*|u|^3)*x^2 ∂μ := by
        apply norm_integral_le_of_norm_le (hi2.const_mul _)
        filter_upwards [hb] with x hx
        rw [hP]
        apply (exp_taylor (x := u*x) (by rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg u)])).trans
        rw [abs_mul, mul_pow]
        calc
          |u|^3 * |x|^3 = (|x| * |u|^3) * x^2 := by rw [pow_succ |x| 2, sq_abs]; ring
          _ ≤ _ := by gcongr
      _ = _ := by rw [integral_const_mul, hv]; ring
  let d := -(v*u^2/2)
  have hd : |d| = v*|u|^2/2 := by simp [d, abs_of_nonneg (show 0 ≤ v*u^2/2 by positivity)]
  have h₁ : v*|u| ≤ B := by
    calc v*|u| ≤ B^2*|u| := by gcongr
         _ = B*(B*|u|) := by ring
         _ ≤ B*1 := by gcongr
         _ = B := mul_one B
  have h₂ : v*|u|^2 ≤ 1 := by
    calc v*|u|^2 = (v*|u|)*|u| := by ring
         _ ≤ B*|u| := by gcongr
         _ ≤ 1 := hu
  have hd1 : ‖(d:ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, hd] using (by linarith : v*|u|^2/2 ≤ 1)
  have hG : ‖Complex.exp (d:ℂ) - (1+(d:ℂ))‖ ≤ B*v*|u|^3 := by
    rw [← sub_sub]
    apply (Complex.norm_exp_sub_one_sub_id_le hd1).trans
    rw [Complex.norm_real, Real.norm_eq_abs, hd]
    calc
      (v*|u|^2/2)^2 ≤ (v*|u|)*(v*|u|^3) := by
        nlinarith [sq_nonneg (v*|u|^2)]
      _ ≤ B*(v*|u|^3) := by gcongr
      _ = _ := by ring
  calc
    _ = ‖(charFun μ u - (1+(d:ℂ))) - (Complex.exp (d:ℂ)-(1+(d:ℂ)))‖ := by
      congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by dsimp [d] at *; linarith)


/-- A row of independent bounded projections with variance vₙ has the Gaussian
transform limit when vₙ/pₙ tends to σ² and Tₙpₙ tends to infinity. The input
measure is the law of one summand in the row. -/
theorem bounded_projection_transform_tendsto
    (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (T : ℕ → ℕ) (p v : ℕ → ℝ)
    {B σ₂ : ℝ} (hB : 0 ≤ B) (hb : ∀ n, ∀ᵐ x ∂μ n, |x| ≤ B)
    (hzero : ∀ n, ∫ x, x ∂μ n = 0) (hv : ∀ n, ∫ x, x^2 ∂μ n = v n)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop)
    (hvar : Tendsto (fun n => v n / p n) atTop (𝓝 σ₂)) (t : ℝ) :
    Tendsto (fun n => (charFun (μ n) (t / Real.sqrt (p n * (T n:ℝ)))) ^ T n)
      atTop (𝓝 (Complex.exp (((-(σ₂*t^2/2) : ℝ):ℂ)))) := by
  let s n := Real.sqrt (p n * (T n:ℝ))
  let u n := t/s n
  let G n := Complex.exp (((-(v n * (u n)^2/2) : ℝ):ℂ))
  have hsq n : s n ^ 2 = p n * T n := Real.sq_sqrt (mul_nonneg (hp n).le (Nat.cast_nonneg _))
  have hs n : 0 < s n := Real.sqrt_pos.mpr (mul_pos (hp n) (Nat.cast_pos.mpr (hT n)))
  have hsi : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := by
    simpa [s, Function.comp_def, Real.sqrt_inv] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hcount)
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u, div_eq_mul_inv] using hsi.const_mul t
  have hBu : Tendsto (fun n => B*|u n|) atTop (𝓝 0) := by simpa using hu.abs.const_mul B
  have hvpos n : 0 ≤ v n := hv n ▸ integral_nonneg (fun x => sq_nonneg x)
  have hGle n : ‖G n‖ ≤ 1 := by
    simp only [G, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hvpos n) (sq_nonneg _)) (by norm_num))
  have herror : Tendsto (fun n => (charFun (μ n) (u n))^T n - (G n)^T n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (2*B*|t|^3) * (v n / p n) * (s n)⁻¹)
    · filter_upwards [hBu.eventually_le_const zero_lt_one] with n hn
      apply (power_contraction (norm_charFun_le_one _) (hGle n) (T n)).trans
      apply (mul_le_mul_of_nonneg_left
        (projected_factor_error (μ n) hB (hb n) (hzero n) (hv n) hn) (Nat.cast_nonneg _)).trans
      apply le_of_eq
      calc
        (T n:ℝ)*(2*B*v n*|u n|^3) =
            (2*B*|t|^3)*(v n/p n)*(p n*T n)/(s n)^3 := by
          rw [show |u n| = |t| / s n by simp [u, abs_div, abs_of_pos (hs n)]]
          field_simp [(hp n).ne', (hs n).ne']; ring
        _ = _ := by rw [← hsq]; field_simp [(hs n).ne', (hp n).ne']; ring
    · simpa using (hvar.const_mul (2*B*|t|^3)).mul hsi
  have hG : Tendsto (fun n => (G n)^T n) atTop (𝓝 (Complex.exp (((-(σ₂*t^2/2) : ℝ):ℂ)))) := by
    have hlim : Tendsto (fun n => -((v n/p n)*t^2/2)) atTop (𝓝 (-(σ₂*t^2/2))) :=
      ((hvar.mul_const (t^2)).div_const 2).neg
    have he : Tendsto (fun n => Complex.exp (((-((v n/p n)*t^2/2) : ℝ):ℂ))) atTop
        (𝓝 (Complex.exp (((-(σ₂*t^2/2) : ℝ):ℂ)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
    apply he.congr'
    apply Eventually.of_forall
    intro n
    change Complex.exp _ = Complex.exp _ ^ T n
    rw [← Complex.exp_nat_mul]
    congr 1
    norm_cast
    change -((v n / p n) * t^2/2) = (T n:ℝ)*(-(v n * (t/s n)^2/2))
    field_simp [(hs n).ne', (hp n).ne']
    rw [hsq]
    ring
  change Tendsto (fun n => charFun (μ n) (u n)^T n) _ _
  simpa only [sub_add_cancel, zero_add] using herror.add hG


/-- Applying the projection result to actual independent samples gives the
Gaussian characteristic function of their standardized sum. Both the
projection and its variance may vary across rows. -/
theorem iid_projection_charFun_tendsto {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p v : ℕ → ℝ) (f : ℕ → S → ℝ) (hf : ∀ n, Measurable (f n))
    (Y : (n : ℕ) → Fin (T n) → Ω → S) (hm : ∀ n i, Measurable (Y n i))
    (hind : ∀ n, ProbabilityTheory.iIndepFun (Y n) P) (hlaw : ∀ n i, P.map (Y n i) = ν)
    {B : ℝ} {σ₂ : NNReal} (hB : 0 ≤ B) (hb : ∀ n, ∀ᵐ x ∂ν, |f n x| ≤ B)
    (hzero : ∀ n, ∫ x, f n x ∂ν = 0) (hv : ∀ n, ∫ x, (f n x)^2 ∂ν = v n)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop)
    (hvar : Tendsto (fun n => v n / p n) atTop (𝓝 (σ₂:ℝ))) (t : ℝ) :
    Tendsto (fun n => charFun (P.map (fun ω => (∑ i, f n (Y n i ω)) /
      Real.sqrt (p n * (T n:ℝ)))) t) atTop (𝓝 (charFun (ProbabilityTheory.gaussianReal 0 σ₂) t)) := by
  let μ n := ν.map (f n)
  letI : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProbabilityMeasure_map (hf n).aemeasurable
  have hbu n : ∀ᵐ x ∂μ n, |x| ≤ B :=
    (ae_map_iff (hf n).aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr (hb n)
  have h0u n : ∫ x, x ∂μ n = 0 := by
    change (∫ x : ℝ, id x ∂(ν.map (f n))) = 0
    rw [integral_map (hf n).aemeasurable (aestronglyMeasurable_id (μ := μ n))]
    exact hzero n
  have h2u n : ∫ x, x^2 ∂μ n = v n := by
    rw [show μ n = ν.map (f n) from rfl, integral_map (hf n).aemeasurable (by fun_prop)]
    exact hv n
  have H := bounded_projection_transform_tendsto μ T p v hB hbu h0u h2u hT hp hcount hvar t
  have htarget : charFun (ProbabilityTheory.gaussianReal 0 σ₂) t =
      Complex.exp (((-((σ₂:ℝ)*t^2/2) : ℝ):ℂ)) := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    push_cast
    simp
  rw [htarget]
  apply H.congr'
  apply Eventually.of_forall
  intro n
  let s := Real.sqrt (p n * (T n : ℝ))
  let u := t/s
  let V ω := (∑ i, f n (Y n i ω)) / s
  have mV : Measurable V := by
    dsimp [V]
    exact (Finset.measurable_sum _ fun i _ => (hf n).comp (hm n i)).div_const _
  have mexp (w : ℝ) : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((w:ℂ)*x*I)) (μ n) :=
    (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((w:ℂ)*x*I))).aestronglyMeasurable
  have mexp' : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t:ℂ)*x*I)) (P.map V) :=
    (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*I))).aestronglyMeasurable
  change charFun (μ n) u ^ T n = charFun (P.map V) t
  rw [charFun_apply_real, charFun_apply_real, integral_map mV.aemeasurable mexp']
  change (∫ x, Complex.exp ((u:ℂ)*x*I) ∂(ν.map (f n)))^T n = _
  rw [integral_map (hf n).aemeasurable (mexp u)]
  let f' (x : S) := u*f n x
  have hbridge := BernoulliTransform.iid_transform P ν (Y n) (hm n) (hind n) (hlaw n) f'
    (measurable_const.mul (hf n))
  calc
    _ = (∫ y, Complex.exp ((f' y : ℂ)*I) ∂ν)^T n := by simp [f']
    _ = _ := hbridge.symm.trans (by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      have heq : (∑ i, f' (Y n i ω)) = t*V ω := by
        simp only [f', ← Finset.mul_sum, V, u]; ring
      change Complex.exp ((((∑ i, f' (Y n i ω)):ℝ):ℂ) * I) = Complex.exp ((t:ℂ) * (V ω:ℂ) * I)
      rw [heq, Complex.ofReal_mul])


/-- Every finite projection of the i.i.d. quantile-score array has the
Gaussian characteristic-function limit in Lemma 9.6(i). Here bᵢ absorbs
the projection coefficient, the design, and the standardizing factor
1/√lᵢ. An independent rank generates the nested quantile events. -/
theorem nested_design_score_charFun {Ω X R ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace R] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p : ℕ → ℝ) (b : ι → X → ℝ) (A : ℕ → ι → Set R) (l : ι → ℝ)
    (hmB : ∀ i, Measurable (b i)) (B : ι → NNReal) (hbB : ∀ i x, |b i x| ≤ B i)
    (hA : ∀ n i, MeasurableSet (A n i)) (hnest : ∀ n i j, l i ≤ l j → A n i ⊆ A n j)
    (hlevel : ∀ n i, ν.real (A n i) = p n * l i) (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hsmall : Tendsto p atTop (𝓝 0)) (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop)
    (Y : (n : ℕ) → Fin (T n) → Ω → X × R) (hmY : ∀ n i, Measurable (Y n i))
    (hind : ∀ n, ProbabilityTheory.iIndepFun (Y n) P)
    (hlaw : ∀ n i, P.map (Y n i) = μ.prod ν) (t : ℝ) :
    let D := ∑ i, ∑ j, (∫ x, b i x*b j x ∂μ) * min (l i) (l j)
    Tendsto (fun n => charFun (P.map (fun ω => (∑ i, Intermediate.projectedScore b (A n) ν (Y n i ω)) /
      Real.sqrt (p n * (T n:ℝ)))) t) atTop (𝓝 (charFun (ProbabilityTheory.gaussianReal 0 D.toNNReal) t)) := by
  intro D
  have hbI i : Integrable (b i) μ :=
    (integrable_const (B i : ℝ)).mono' (hmB i).aestronglyMeasurable (ae_of_all _ (hbB i))
  have hb2 i j : Integrable (fun x => b i x*b j x) μ :=
    (hbI j).bdd_mul (hmB i).aestronglyMeasurable ⟨(B i : ℝ), hbB i⟩
  let f n := Intermediate.projectedScore b (A n) ν
  let v n := ∫ z, (f n z)^2 ∂(μ.prod ν)
  have hf n : Measurable (f n) := by
    apply Finset.measurable_sum
    intro i _
    exact ((hmB i).comp measurable_fst).mul
      (((measurable_const.indicator (hA n i)).comp measurable_snd).sub_const _)
  have hv := Intermediate.projectedScore_sq_ratio μ ν b A l p hb2 hA hnest hlevel hsmall (Eventually.of_forall hp)
  have hD : 0 ≤ D := le_of_tendsto_of_tendsto' tendsto_const_nhds hv (fun n =>
    div_nonneg (integral_nonneg fun x => sq_nonneg _) (hp n).le)
  apply iid_projection_charFun_tendsto P (μ.prod ν) T p v f hf Y hmY hind hlaw
    (B := ∑ i, (B i:ℝ)) (Finset.sum_nonneg fun i _ => (B i).coe_nonneg) _ _ (fun _ => rfl) hT hp hcount _ t
  · intro n
    exact ae_of_all _ (fun z => by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have h1 : ν.real (A n i) ≤ 1 := by
        simpa using measureReal_mono (μ := ν) (Set.subset_univ (A n i))
      have h0 : 0 ≤ ν.real (A n i) := measureReal_nonneg
      have hc : |Intermediate.eventHit (A n i) z.2 - ν.real (A n i)| ≤ 1 := by
        by_cases h : z.2 ∈ A n i
        · simp [Intermediate.eventHit,h, abs_of_nonneg (sub_nonneg.mpr h1), h0]
        · simp [Intermediate.eventHit,h, abs_of_nonneg h0, h1]
      rw [abs_mul]
      exact (mul_le_mul (hbB i z.1) hc (abs_nonneg _) (B i).coe_nonneg).trans_eq (mul_one _))
  · exact fun n => Intermediate.integral_projectedScore μ ν b (A n) hbI (hA n)
  · simpa only [Real.coe_toNNReal _ hD] using hv

end ExtremalQR.IntermediateScore
