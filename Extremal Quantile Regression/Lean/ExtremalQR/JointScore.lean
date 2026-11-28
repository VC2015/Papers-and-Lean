import ExtremalQR.BoundedScore
import ExtremalQR.GridTight
import ExtremalQR.GaussianTarget

open MeasureTheory Filter Set Complex ProbabilityTheory
open scoped Topology BigOperators

namespace ExtremalQR.IntermediateScore

variable {Ω X R : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace R] {k : ℕ}

/-- Each coordinate may use a different quantile level and design weight. A
vector regressor is included by listing its coordinates at each level. -/
noncomputable def scoreVector (b : Fin k → X → ℝ) (A : Fin k → Set R) (ν : Measure R)
    (z : X × R) (j : Fin k) : ℝ :=
  b j z.1 * (Intermediate.eventHit (A j) z.2 - ν.real (A j))

/-- The limiting covariance for the weighted score vector. -/
noncomputable def kernelMatrix (μ : Measure X) (b : Fin k → X → ℝ) (l : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => (∫ x, b i x * b j x ∂μ) * min (l i) (l j)

private theorem weighted_projector (μ : Measure X) (b : Fin k → X → ℝ) (l t : Fin k → ℝ) :
    ∑ i, ∑ j, (∫ x, (t i*b i x)*(t j*b j x) ∂μ) * min (l i) (l j) =
    ∑ i, ∑ j, (t i*t j)*kernelMatrix μ b l i j := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have H (x : X) : t i * b i x * (t j * b j x) = (t i*t j)*(b i x*b j x) := by ring
  simp_rw [H]
  rw [integral_const_mul, kernelMatrix]
  ring

omit [MeasurableSpace X] in
/-- The scalar statistic in a coordinate direction equals that component of
the joint score. -/
private theorem coordinate_projector (b : Fin k → X → ℝ) (A : Fin k → Set R)
    (ν : Measure R) (z : X × R) (j : Fin k) :
    Intermediate.projectedScore (fun i x => ((Pi.single j 1 : Fin k → ℝ) i : ℝ)*b i x) A ν z =
      scoreVector b A ν z j := by
  classical
  simp [Intermediate.projectedScore, Pi.single_apply, ite_mul, scoreVector]

private theorem projected_second_limit (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν] (b : Fin k → X → ℝ)
    (A : ℕ → Fin k → Set R) (l : Fin k → ℝ) (p : ℕ → ℝ)
    (B : Fin k → NNReal) (hm : ∀ i, Measurable (b i)) (hb : ∀ i x, |b i x| ≤ B i)
    (hA : ∀ n i, MeasurableSet (A n i)) (hnest : ∀ n i j, l i ≤ l j → A n i ⊆ A n j)
    (hlevel : ∀ n i, ν.real (A n i) = p n * l i)
    (hsmall : Tendsto p atTop (𝓝 0)) (hp : ∀ n, 0 < p n) (t : Fin k → ℝ) :
    Tendsto (fun n => (∫ z, (Intermediate.projectedScore (fun i x => t i*b i x) (A n) ν z)^2 ∂(μ.prod ν)) / p n)
      atTop (𝓝 (∑ i, ∑ j, (t i*t j)*kernelMatrix μ b l i j)) := by
  rw [←weighted_projector]
  apply Intermediate.projectedScore_sq_ratio μ ν _ A l p _ hA hnest hlevel hsmall (Eventually.of_forall hp)
  intro i j
  have hbI j : Integrable (b j) μ :=
    (integrable_const (B j : ℝ)).mono' (hm j).aestronglyMeasurable (ae_of_all _ (hb j))
  exact ((hbI j).const_mul (t j)).bdd_mul ((hm i).const_mul _).aestronglyMeasurable
    ⟨|t i| *B i, fun x => by rw [Real.norm_eq_abs, abs_mul]; gcongr; exact hb i x⟩

private theorem measurable_scoreVector (ν : Measure R) (b : Fin k → X → ℝ)
    (A : Fin k → Set R) (hm : ∀ i, Measurable (b i)) (hA : ∀ i, MeasurableSet (A i)) (j : Fin k) :
    Measurable (fun z => scoreVector b A ν z j) :=
  ((hm j).comp measurable_fst).mul
    (((measurable_const.indicator (hA j)).comp measurable_snd).sub_const _)

private theorem measurable_normalized {N : ℕ} (Y : Fin N → Ω → X × R) (hY : ∀ i, Measurable (Y i))
    (ν : Measure R) (b : Fin k → X → ℝ) (A : Fin k → Set R) (hm : ∀ i, Measurable (b i))
    (hA : ∀ i, MeasurableSet (A i)) (p : ℝ) :
    Measurable (GridTight.normalized Y (scoreVector b A ν) p) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun i _ => (measurable_scoreVector ν b A hm hA j).comp (hY i)

/-- The joint law of the finite vector of row scores. -/
noncomputable def jointLaw {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin N → Ω → X × R) (hY : ∀ i, Measurable (Y i))
    (ν : Measure R) (b : Fin k → X → ℝ) (A : Fin k → Set R) (hm : ∀ i, Measurable (b i))
    (hA : ∀ i, MeasurableSet (A i)) (p : ℝ) : ProbabilityMeasure (Fin k → ℝ) :=
  ⟨P.map (GridTight.normalized Y (scoreVector b A ν) p),
    isProbabilityMeasure_map (measurable_normalized Y hY ν b A hm hA p).aemeasurable⟩

/-- Combining projected characteristic functions and tightness gives weak
convergence to the centered Gaussian law specified by its projections. -/
theorem joint_design_score_weak_of_target
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p : ℕ → ℝ) (b : Fin k → X → ℝ) (A : ℕ → Fin k → Set R) (l : Fin k → ℝ)
    (hmB : ∀ i, Measurable (b i)) (B : Fin k → NNReal) (hbB : ∀ i x, |b i x| ≤ B i)
    (hA : ∀ n i, MeasurableSet (A n i)) (hnest : ∀ n i j, l i ≤ l j → A n i ⊆ A n j)
    (hlevel : ∀ n i, ν.real (A n i) = p n * l i) (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hsmall : Tendsto p atTop (𝓝 0)) (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop)
    (Y : (n : ℕ) → Fin (T n) → Ω → X × R) (hmY : ∀ n i, Measurable (Y n i))
    (hind : ∀ n, iIndepFun (Y n) P) (hlaw : ∀ n i, P.map (Y n i) = μ.prod ν)
    (G : ProbabilityMeasure (Fin k → ℝ))
    (hG : ∀ t : Fin k → ℝ, (∫ x : Fin k → ℝ, Complex.exp (((∑ i, x i*t i : ℝ):ℂ)*I) ∂G) =
      Complex.exp (-((∑ i, ∑ j, (t i*t j)*kernelMatrix μ b l i j : ℝ):ℂ)/2)) :
    Tendsto (fun n => jointLaw P (Y n) (hmY n) ν b (A n) hmB (hA n) (p n)) atTop (𝓝 G) := by
  classical
  have hproj := projected_second_limit μ ν b A l p B hmB hbB hA hnest hlevel hsmall hp
  have hc n j : ∫ z, scoreVector b (A n) ν z j ∂(μ.prod ν) = 0 := by
    have h := Intermediate.integral_projectedScore μ ν (fun i x => ((Pi.single j 1 : Fin k → ℝ) i : ℝ)*b i x)
      (A n) (fun i => by
        have hi : Integrable (b i) μ := (integrable_const (B i : ℝ)).mono' (hmB i).aestronglyMeasurable
          (ae_of_all _ (hbB i))
        exact hi.const_mul _) (hA n)
    simpa only [coordinate_projector] using h
  have hLp n j : MemLp (fun z => scoreVector b (A n) ν z j) 2 (μ.prod ν) := by
    apply MemLp.of_bound (measurable_scoreVector ν b (A n) hmB (hA n) j).aestronglyMeasurable (B j:ℝ)
    refine ae_of_all _ fun z => ?_
    have hp₀ : 0 ≤ ν.real (A n j) := measureReal_nonneg
    have hp₁ : ν.real (A n j) ≤ 1 := by simpa using measureReal_mono (μ:=ν) (subset_univ (A n j))
    have hab : |Intermediate.eventHit (A n j) z.2 - ν.real (A n j)| ≤ 1 := by
      by_cases he : z.2 ∈ A n j
      · simp [Intermediate.eventHit, he, abs_of_nonneg (sub_nonneg.mpr hp₁), hp₀]
      · simp [Intermediate.eventHit, he, abs_of_nonneg hp₀, hp₁]
    rw [Real.norm_eq_abs, scoreVector, abs_mul]
    exact (mul_le_mul (hbB j z.1) hab (abs_nonneg _) (B j).coe_nonneg).trans_eq (mul_one _)
  apply ScoreWeak.weak_of_projected_characters
  · apply GridTight.tight_grid P (μ.prod ν) T Y hmY hind hlaw _ _ hLp hc p hp hT
      (fun j => ∑ i, ∑ m, (((Pi.single j 1 : Fin k → ℝ) i : ℝ) * (Pi.single j 1 : Fin k → ℝ) m)*kernelMatrix μ b l i m)
    · intro j
      simpa only [coordinate_projector] using hproj (Pi.single j 1)
    · exact fun n j => measurable_scoreVector ν b (A n) hmB (hA n) j
  · intro t
    let w i x := t i*b i x
    have hw i : Measurable (w i) := (hmB i).const_mul _
    let W (i : Fin k) : NNReal := ⟨|t i| * (B i:ℝ), mul_nonneg (abs_nonneg _) (B i).coe_nonneg⟩
    have hb i x : |w i x| ≤ (W i : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbB i x) (abs_nonneg _)
    have H := nested_design_score_charFun P μ ν T p w A l hw W hb hA hnest hlevel hT hp hsmall hcount
      Y hmY hind hlaw 1
    let d := ∑ i, ∑ j, (t i*t j)*kernelMatrix μ b l i j
    have hd : 0 ≤ d := le_of_tendsto_of_tendsto' tendsto_const_nhds (hproj t) (fun n =>
      div_nonneg (integral_nonneg fun x => sq_nonneg _) (hp n).le)
    have htarget : charFun (gaussianReal 0 d.toNNReal) 1 =
        Complex.exp (-(d:ℂ)/2) := by
      rw [charFun_gaussianReal]; simp [Real.coe_toNNReal _ hd, neg_div]
    rw [hG]
    change Tendsto _ _ (𝓝 (Complex.exp (-(d:ℂ)/2)))
    rw [← htarget]
    have eqd : (∑ i, ∑ j, (∫ x, w i x * w j x ∂μ) * min (l i) (l j)) = d := weighted_projector μ b l t
    rw [eqd] at H
    apply H.congr'
    apply Eventually.of_forall
    intro n
    let Z := GridTight.normalized (Y n) (scoreVector b (A n) ν) (p n)
    let U ω := (∑ a, Intermediate.projectedScore w (A n) ν (Y n a ω)) / Real.sqrt (p n * T n)
    have hU : Measurable U := by
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro i _
      have hpM : Measurable (Intermediate.projectedScore w (A n) ν) := by
        apply Finset.measurable_sum
        intro j _
        exact ((hw j).comp measurable_fst).mul (((measurable_const.indicator (hA n j)).comp measurable_snd).sub_const _)
      exact hpM.comp (hmY n i)
    have hZ := measurable_normalized (Y n) (hmY n) ν b (A n) hmB (hA n) (p n)
    change charFun (P.map U) 1 = ∫ x, Complex.exp (((∑ i, x i*t i : ℝ):ℂ)*I) ∂(P.map Z)
    rw [charFun_apply_real, integral_map hU.aemeasurable, integral_map hZ.aemeasurable]
    · apply integral_congr_ae
      apply ae_of_all
      intro ω
      have heq : U ω = ∑ j, Z ω j * t j := by
        simp only [U,Z,GridTight.normalized,Intermediate.projectedScore,scoreVector,w,
          div_mul_eq_mul_div, Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp [heq, Z]
    · exact (by fun_prop : Continuous (fun x : Fin k → ℝ => Complex.exp (((∑ i, x i*t i : ℝ):ℂ)*I))).aestronglyMeasurable
    · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((1:ℂ)*x*I))).aestronglyMeasurable

/-- The i.i.d. joint score in Lemma 9.6(i) converges weakly to a centered
Gaussian vector with covariance (5.8) on the score scale. The proof also
constructs the Gaussian law when its covariance is singular. -/
theorem joint_design_score_clt
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p : ℕ → ℝ) (b : Fin k → X → ℝ) (A : ℕ → Fin k → Set R) (l : Fin k → ℝ)
    (hmB : ∀ i, Measurable (b i)) (B : Fin k → NNReal) (hbB : ∀ i x, |b i x| ≤ B i)
    (hA : ∀ n i, MeasurableSet (A n i)) (hnest : ∀ n i j, l i ≤ l j → A n i ⊆ A n j)
    (hlevel : ∀ n i, ν.real (A n i) = p n * l i) (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hsmall : Tendsto p atTop (𝓝 0)) (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop)
    (Y : (n : ℕ) → Fin (T n) → Ω → X × R) (hmY : ∀ n i, Measurable (Y n i))
    (hind : ∀ n, iIndepFun (Y n) P) (hlaw : ∀ n i, P.map (Y n i) = μ.prod ν)
    : ∃ G : ProbabilityMeasure (Fin k → ℝ),
      (∀ t : Fin k → ℝ, (∫ x : Fin k → ℝ, Complex.exp (((∑ i, x i*t i : ℝ):ℂ)*I) ∂G) =
        Complex.exp (-((∑ i, ∑ j, (t i*t j)*kernelMatrix μ b l i j : ℝ):ℂ)/2)) ∧
      Tendsto (fun n => jointLaw P (Y n) (hmY n) ν b (A n) hmB (hA n) (p n)) atTop (𝓝 G) := by
  have hD : (kernelMatrix μ b l).PosSemidef := by
    apply GaussianTarget.psd_of_quadratic
    · intro i j
      simp [kernelMatrix, min_comm, mul_comm]
    · intro t
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (projected_second_limit μ ν b A l p B hmB hbB hA hnest hlevel hsmall hp t)
        (fun n => div_nonneg (integral_nonneg fun x => sq_nonneg _) (hp n).le)
  obtain ⟨G,hG⟩ := GaussianTarget.exists_gaussian_target _ hD
  exact ⟨G,hG,joint_design_score_weak_of_target P μ ν T p b A l hmB B hbB hA hnest hlevel hT hp
    hsmall hcount Y hmY hind hlaw G hG⟩

end ExtremalQR.IntermediateScore
