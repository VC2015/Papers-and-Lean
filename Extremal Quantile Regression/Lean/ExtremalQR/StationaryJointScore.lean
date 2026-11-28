import ExtremalQR.StationaryProjectedScore
open Filter Set MeasureTheory ProbabilityTheory
set_option maxHeartbeats 600000
open scoped Topology ENNReal
namespace ExtremalQR.PointProcess
open Classification TailQuantiles Inversion KernelScores Curvature
noncomputable section

private theorem tight_of_coordinate_moments {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → Fin d → ℝ) (mV : ∀ n, Measurable (V n))
    (lp : ∀ n j, MemLp (fun w => V n w j) 2 P) (B : Fin d → ℝ)
    (hb : ∀ n j, (∫ w, (V n w j)^2 ∂P) ≤ B j) :
    IsTightMeasureSet (range fun n => P.map (V n)) := by
  classical
  have tails (n : ℕ) (j : Fin d) (r : ℝ) (hr : 0 < r) :
      P {w | r ≤ |V n w j|} ≤ ENNReal.ofReal (B j / r^2) := by
    let E := {w | r^2 ≤ (V n w j)^2}
    have mark : r^2 * P.real E ≤ B j :=
      (mul_meas_ge_le_integral_of_nonneg (f := fun w => (V n w j)^2)
        (.of_forall fun _ => sq_nonneg _) ((lp n j).integrable_sq) (r^2)).trans (hb _ _)
    have hm : P.real E ≤ B j/r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)
    have sub : {w | r ≤ |V n w j|} ⊆ E := fun w hw =>
      (sq_le_sq₀ hr.le (abs_nonneg _)).mpr hw |>.trans_eq (sq_abs _)
    exact (measure_mono sub).trans ((ENNReal.ofReal_toReal (measure_ne_top P E)).ge.trans
      (ENNReal.ofReal_le_ofReal hm))
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have lim : Tendsto (fun r : ℝ => ∑ j, ENNReal.ofReal (B j / r^2)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin d))]
    apply tendsto_finset_sum
    intro j _
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := B j)).div_atTop (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)))
  obtain ⟨r, hr, hεr⟩ := ((eventually_gt_atTop (0 : ℝ)).and (lim.eventually_le_const hε)).exists
  let K : Set (Fin d → ℝ) := Set.pi univ (fun _ => Icc (-r) r)
  have compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨K, compact, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (mV n) compact.isClosed.measurableSet.compl]
  apply (measure_mono (t := ⋃ j, {ω | r ≤ |V n ω j|}) ?_).trans
    ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun j _ => tails n j r hr)).trans hεr))
  intro ω h
  by_contra hnot
  apply h
  intro j _
  exact abs_le.mp (le_of_lt (lt_of_not_ge (fun hj => hnot (mem_iUnion.mpr ⟨j, hj⟩))))


/-- Joint weak convergence of the actual stationary regression scores, each
normalized at its own level. The target may have singular covariance. -/
theorem stationary_joint_score_clt {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (Z : ℕ → Ω → X × ℝ)
    (stat : ∀ j, P.map (fun w i => Z (j+i) w) = P.map (fun w i => Z i w))
    (marg : ∀ i, MeasurePreserving (Z i) P (μ ⊗ₘ κ))
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (ref : Reference e F)
    (Q : ℝ → ℝ) (cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v))
    (K : X → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (rangeK : ∀ x, K x ∈ Icc lo hi)
    (r1 : TendstoUniformly (fun z x => (κ x).real (Iic z)/F z) K e.filter)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (count : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop atTop)
    (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (pair : ∀ᶠ u in e.filter, ∀ i s : ℕ, 0 < s →
       P.real ({w | (Z i w).2 ≤ u} ∩ {w | (Z (i+s) w).2 ≤ u}) ≤ C*((μ ⊗ₘ κ).real {z | z.2 ≤ u})^2)
    (q : X → ℝ → ℝ) {ξ : ℝ} (dens : QuantileDensities Q q K ξ)
    (qc : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun v => (κ x).real (Iic v)) u (q x u))
    {d : ℕ} (b : Fin d → X → ℝ) (mb : ∀ i, Measurable (b i)) (B : ℝ) (bp : 0 < B)
    (hb : ∀ i x, |b i x| ≤ B) (l : Fin d → ℝ) (hl : ∀ i, 0 < l i)
    (mq : ∀ n i, Measurable (fun x => q x (l i*τ n))) :
    let V := fun n w j => (∑ i ∈ Finset.range n,
      weightedHit (b j) (fun x => q x (l j*τ n)) (l j*τ n) (Z i w))/Real.sqrt (l j*(n*τ n))
    let D := fun i j => ((∫ x, b i x*b j x ∂μ)*min (l i) (l j))/Real.sqrt (l i*l j)
    let law : ℕ → ProbabilityMeasure (Fin d → ℝ) := fun n =>
      ⟨P.map (V n), isProbabilityMeasure_map (by
        apply Measurable.aemeasurable
        exact measurable_pi_lambda _ fun j => (Finset.measurable_sum _ fun i _ =>
          (measurable_weightedHit (mb j) (mq n j) _).comp (marg i).measurable).div_const _)⟩
    ∃ G : ProbabilityMeasure (Fin d → ℝ),
      (∀ t : Fin d → ℝ, (∫ v : Fin d → ℝ, Complex.exp ((↑(∑ i, v i*t i):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      Tendsto law atTop (𝓝 G) := by
  intro V D law
  let u := fun n j => weightedHit (b j) (fun x => q x (l j*τ n)) (l j*τ n)
  have mu n j : Measurable (u n j) := measurable_weightedHit (mb _) (mq n j) _
  have mv n : Measurable (V n) := measurable_pi_lambda _ fun j =>
    (Finset.measurable_sum _ fun i _ => (mu n j).comp (marg i).measurable).div_const _
  let QD := fun t : Fin d → ℝ => ∑ i, ∑ j, (t i*t j)*D i j
  let ch := fun (t : Fin d → ℝ) (v : Fin d → ℝ) => Complex.exp ((↑(∑ i, v i*t i):ℂ)*Complex.I)
  have tests (t) : Tendsto (fun n => ∫ v, ch t v ∂(law n)) atTop (𝓝 (Complex.exp (-(↑(QD t):ℂ)/2))) := by
    let c := fun i => t i/Real.sqrt (l i)
    let a := fun i x => c i*b i x
    let R := 1+∑ i, |c i| * B
    have rb i : |c i| * B ≤ ∑ j, |c j| * B := Finset.single_le_sum (fun j _ => mul_nonneg (abs_nonneg _) bp.le) (Finset.mem_univ i)
    have rp : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) bp.le)
    have ab i x : |a i x| ≤ R := by
      dsimp [a]; rw [abs_mul]
      have h := mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg (c i))
      dsimp [R]; linarith [rb i]
    have proj := stationary_projected_score_clt P μ κ Z stat marg A ref Q cuts K hlo rangeK r1 τ hτ count C M φ hC hM rate mix pair q dens qc a
      (fun i => (mb i).const_mul _) R rp ab l hl mq
    have quad : (∑ i, ∑ j, (∫ x, a i x*a j x ∂μ)*min (l i) (l j)) = QD t := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have eq x : a i x*a j x = (c i*c j)*(b i x*b j x) := by dsimp [a]; ring
      simp_rw [eq,integral_const_mul]
      dsimp [D,c]
      rw [Real.sqrt_mul (hl i).le]
      ring
    rw [quad] at proj
    simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] at proj
    apply proj.congr'
    exact .of_forall fun n => by
      change _ = ∫ v, ch t v ∂(P.map (V n))
      rw [integral_map (mv n).aemeasurable (show Continuous (ch t) from by dsimp [ch]; fun_prop).aestronglyMeasurable]
      apply integral_congr_ae
      apply ae_of_all; intro w
      simp only [← Complex.ofReal_div]
      let sumA := (∑ i ∈ Finset.range n, kernelProjectedScore a (fun j x => q x (l j*τ n)) (fun j => l j*τ n) (Z i w))/Real.sqrt ((n:ℝ)*τ n)
      change Complex.exp ((sumA:ℂ)*Complex.I) = Complex.exp ((↑(∑ j, V n w j*t j):ℂ)*Complex.I)
      suffices same : sumA = ∑ j, V n w j*t j by rw [same]
      dsimp only [sumA,kernelProjectedScore]
      rw [Finset.sum_comm,Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      have eq i : weightedHit (a j) (fun x => q x (l j*τ n)) (l j*τ n) (Z i w) = c j*u n j (Z i w) := by
        dsimp [weightedHit,a,u]; ring
      simp_rw [eq,← Finset.mul_sum]
      dsimp only [V,u,c]
      rw [Real.sqrt_mul (hl j).le]
      ring
  have sym i j : D i j = D j i := by dsimp [D]; simp only [mul_comm (b i _) (b j _), min_comm (l i) (l j),mul_comm (l i) (l j)]
  have psd := GaussianTarget.psd_of_quadratic D sym (fun t => by
    have bound n : ‖∫ v, ch t v ∂(law n)‖ ≤ 1 := (norm_integral_le_integral_norm _).trans_eq (by simp only [ch,Complex.norm_exp_ofReal_mul_I, integral_const, measureReal_univ_eq_one,one_smul])
    have h := le_of_tendsto' (tests t).norm bound
    rw [Complex.norm_exp] at h
    simp [Real.exp_le_one_iff,QD] at h
    linarith)
  obtain ⟨G,gauss⟩ := GaussianTarget.exists_gaussian_target D psd
  refine ⟨G,gauss,ScoreWeak.weak_of_projected_characters (μ := law) ?_ (fun t => by rw [gauss]; exact tests t)⟩
  have mom j := regression_score_covariance P μ κ Z marg A ref Q cuts K hlo rangeK r1 τ hτ C M φ hC hM rate mix pair q dens qc
    (b j) (b j) (mb j) (mb j) B bp (hb j) (hb j) (l j) (l j) (hl j) (hl j) (fun n => mq n j) (fun n => mq n j)
  choose H bd using fun j => (mom j).bddAbove_range
  refine tight_of_coordinate_moments P V mv ?_ H ?_
  · intro n j
    have single i : MemLp (u n j ∘ Z i) 2 P := by
      apply MemLp.of_bound ((mu n j).comp (marg i).measurable).aestronglyMeasurable (B*(1+|l j*τ n|))
      apply ae_of_all; intro w
      change |b j _*(Intermediate.eventHit _ _-_)| ≤ _
      rw [abs_mul]
      apply mul_le_mul (hb _ _) _ (abs_nonneg _) bp.le
      apply (abs_sub _ _).trans
      apply add_le_add_right
      by_cases h : (Z i w).2 < q (Z i w).1 (l j*τ n) <;> simp [Intermediate.eventHit,h]
    have lp := memLp_finset_sum (Finset.range n) (fun i _ => single i)
    simpa only [V,div_eq_inv_mul] using lp.const_mul (Real.sqrt (l j*(n*τ n)))⁻¹
  · intro n j
    simpa only [V,pow_two] using bd j (mem_range_self n)
end
end ExtremalQR.PointProcess
