import ExtremalQR.BoundedScore
import ExtremalQR.GridTight
import ExtremalQR.ScoreWeak
import ExtremalQR.GaussianTarget

/-! # Joint Gaussian limit for a bounded triangular array

Each observation contributes a finite vector. Its distribution may vary with the row through
a measurable score. The normalized second moments of its projections determine the covariance
of the limiting Gaussian law. The coordinates of one observation may be dependent.
-/
open MeasureTheory Filter Set Complex ProbabilityTheory
open scoped Topology BigOperators
namespace ExtremalQR.GeneralScoreCLT

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}

theorem measurable_normalized {N : ℕ} (Y : Fin N → Ω → S) (hY : ∀ i, Measurable (Y i))
    (g : S → Fin k → ℝ) (mg : ∀ j, Measurable (fun x => g x j)) (p : ℝ) :
    Measurable (GridTight.normalized Y g p) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun i _ => (mg j).comp (hY i)

/-- Actual sampling law of the standardized row sum. -/
noncomputable def rowLaw {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin N → Ω → S) (hY : ∀ i, Measurable (Y i))
    (g : S → Fin k → ℝ) (mg : ∀ j, Measurable (fun x => g x j)) (p : ℝ) :
    ProbabilityMeasure (Fin k → ℝ) :=
  ⟨P.map (GridTight.normalized Y g p), isProbabilityMeasure_map (measurable_normalized Y hY g mg p).aemeasurable⟩

/-- The Gaussian target is constructed from the limiting covariance, including the
singular case. The second conclusion is weak convergence of the sample score itself. -/
theorem iid_score_joint_weak (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p : ℕ → ℝ)
    (Y : (n : ℕ) → Fin (T n) → Ω → S) (hmY : ∀ n i, Measurable (Y n i))
    (hind : ∀ n, iIndepFun (Y n) P) (hlaw : ∀ n i, P.map (Y n i) = ν)
    (g : ℕ → S → Fin k → ℝ) (mg : ∀ n j, Measurable (fun x => g n x j))
    (B : Fin k → NNReal) (hb : ∀ n j, ∀ᵐ x ∂ν, |g n x j| ≤ (B j : ℝ))
    (D : Matrix (Fin k) (Fin k) ℝ) (hs : ∀ i j, D i j = D j i)
    (hcenter : ∀ n j, (∫ x, g n x j ∂ν) = 0)
    (hvar : ∀ t : Fin k → ℝ, Tendsto (fun n => (∫ x, (∑ j, t j*g n x j)^2 ∂ν)/p n) atTop
      (𝓝 (∑ i, ∑ j, (t i*t j)*D i j)))
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hcount : Tendsto (fun n => p n*(T n:ℝ)) atTop atTop) :
    ∃ G : ProbabilityMeasure (Fin k → ℝ),
      (∀ t : Fin k → ℝ, (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i*t i):ℂ)*I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      Tendsto (fun n => rowLaw P (Y n) (hmY n) (g n) (mg n) (p n)) atTop (𝓝 G) := by
  classical
  let q (t : Fin k → ℝ) := ∑ i, ∑ j, (t i*t j)*D i j
  have hq (t : Fin k → ℝ) : 0 ≤ q t :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hvar t)
      (fun n => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hp n).le)
  obtain ⟨G, hG⟩ := GaussianTarget.exists_gaussian_target D (GaussianTarget.psd_of_quadratic D hs hq)
  refine ⟨G, hG, ScoreWeak.weak_of_projected_characters ?_ ?_⟩
  · have hLp n j : MemLp (fun x => g n x j) 2 ν :=
      MemLp.of_bound (mg n j).aestronglyMeasurable (B j) (hb n j)
    apply GridTight.tight_grid P ν T Y hmY hind hlaw g mg hLp hcenter p hp hT
      (fun j => q (Pi.single j 1))
    intro j
    simpa only [q, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] using hvar (Pi.single j 1)
  · intro t
    let f n x := ∑ j, t j*g n x j
    have mf n : Measurable (f n) := Finset.measurable_sum _ fun j _ => (mg n j).const_mul _
    let V n := ∫ x, (f n x)^2 ∂ν
    have hzero n : (∫ x, f n x ∂ν) = 0 := by
      dsimp [f]
      rw [integral_finset_sum _ fun j _ => ((MemLp.of_bound (p := 2) (mg n j).aestronglyMeasurable
        (B j) (hb n j)).integrable one_le_two).const_mul _]
      simp [integral_const_mul, hcenter]
    have hbound n : ∀ᵐ x ∂ν, |f n x| ≤ ∑ j, |t j| * (B j:ℝ) := by
      filter_upwards [ae_all_iff.mpr (hb n)] with x hx
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    have H := IntermediateScore.iid_projection_charFun_tendsto P ν T p V f mf Y hmY hind hlaw
      (σ₂ := ⟨q t, hq t⟩) (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (B j).coe_nonneg)
      hbound hzero (fun _ => rfl) hT hp hcount (hvar t) 1
    have htarget : charFun (gaussianReal 0 ⟨q t, hq t⟩) 1 = Complex.exp (-(↑(q t):ℂ)/2) := by
      rw [charFun_gaussianReal]
      simp [neg_div]
    rw [hG]
    change Tendsto _ _ (𝓝 (Complex.exp (-(↑(q t):ℂ)/2)))
    rw [← htarget]
    apply H.congr'
    filter_upwards with n
    let Z := GridTight.normalized (Y n) (g n) (p n)
    let U ω := (∑ a, f n (Y n a ω)) / Real.sqrt (p n * T n)
    have hU : Measurable U := (Finset.measurable_sum _ fun a _ => (mf n).comp (hmY n a)).div_const _
    have hZ := measurable_normalized (Y n) (hmY n) (g n) (mg n) (p n)
    change charFun (P.map U) 1 = ∫ x, Complex.exp (((∑ i, x i*t i : ℝ):ℂ)*I) ∂(P.map Z)
    rw [charFun_apply_real, integral_map hU.aemeasurable, integral_map hZ.aemeasurable]
    · apply integral_congr_ae
      filter_upwards with ω
      have he : U ω = ∑ i, Z ω i*t i := by
        simp only [U,Z,GridTight.normalized,f,div_mul_eq_mul_div,Finset.sum_div,Finset.sum_mul]
        rw [Finset.sum_comm]
        simp [mul_comm]
      simp [he, Z]
    · exact (by fun_prop : Continuous (fun x : Fin k → ℝ => Complex.exp (((∑ i, x i*t i : ℝ):ℂ)*I))).aestronglyMeasurable
    · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((1:ℂ)*x*I))).aestronglyMeasurable

end ExtremalQR.GeneralScoreCLT
