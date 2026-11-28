import ExtremalQR.SimpleCountGrid
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section
variable {J Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']

private theorem lower_error (P : Measure Ω) [IsProbabilityMeasure P] (C D : Ω → J → ℕ)
    (mc : ∀ j, Measurable (fun w => C w j)) (md : ∀ j, Measurable (fun w => D w j))
    (ic : ∀ j, Integrable (fun w => (C w j : ℝ)) P) (le : ∀ᵐ w ∂P, ∀ j, D w j ≤ C w j)
    (f : (J → ℕ) → ℝ) (M : ℝ) (bnd : ∀ v, |f v| ≤ M) :
    |(∫ w, f (C w) ∂P)-(∫ w, f (D w) ∂P)| ≤ (2*M)*∑ j, ((∫ w, (C w j : ℝ) ∂P)-(∫ w, (D w j : ℝ) ∂P)) := by
  classical
  have mM := (abs_nonneg _).trans (bnd fun _ => 0)
  have id j : Integrable (fun w => (D w j : ℝ)) P := (ic j).mono'
    (((measurable_of_countable (fun v : ℕ => (v:ℝ))).comp (md j)).aestronglyMeasurable)
    (le.mono fun w h => by simpa using (show (D w j:ℝ) ≤ C w j by exact_mod_cast h j))
  have fint (g : Ω → J → ℕ) (mg : ∀ j, Measurable fun w => g w j) : Integrable (fun w => f (g w)) P :=
    (integrable_const M).mono' ((measurable_of_countable f).comp (measurable_pi_lambda _ mg)).aestronglyMeasurable
      (ae_of_all _ fun w => bnd _)
  have ide (j) : Integrable (fun w => (C w j:ℝ)-(D w j:ℝ)) P := (ic j).sub (id j)
  have point : ∀ᵐ w ∂P, ‖f (C w)-f (D w)‖ ≤ (2*M)*∑ j, ((C w j:ℝ)-(D w j:ℝ)) := by
    filter_upwards [le] with w hw
    have pos j : 0 ≤ (C w j:ℝ)-(D w j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hw j)
    by_cases eq : C w = D w
    · simp [eq]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
      have gt : D w i + 1 ≤ C w i := Nat.succ_le_of_lt (lt_of_le_of_ne (hw i) hi.symm)
      have gap : (1:ℝ) ≤ (C w i:ℝ)-(D w i:ℝ) := by
        have h : (D w i:ℝ)+1 ≤ C w i := by exact_mod_cast gt
        linarith
      have total := gap.trans (Finset.single_le_sum (s := Finset.univ) (fun j _ => pos j) (Finset.mem_univ i))
      exact (abs_sub _ _).trans ((add_le_add (bnd _) (bnd _)).trans (by
        nlinarith [mul_le_mul_of_nonneg_left total (show 0 ≤ 2*M by positivity)]))
  simp_rw [← integral_sub (ic _) (id _)]
  rw [← integral_finset_sum _ (fun j _ => ide j),← integral_const_mul,← integral_sub (fint C mc) (fint D md)]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae ((fint C mc).sub (fint D md)).norm
    ((integrable_finset_sum _ (fun j _ => ide j)).const_mul _) point)

/-- Convergence of finite void records yields lower count approximations.
Convergence of the expectations excludes any extra multiplicity of the
empirical counts that those records would fail to detect. -/
theorem transfer_lower_counts (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → J → ℕ) (Y : Ω' → J → ℕ) (A : ℕ → ℕ → Ω → J → ℕ) (B : ℕ → Ω' → J → ℕ)
    (mx : ∀ n j, Measurable (fun w => X n w j)) (my : ∀ j, Measurable (fun w => Y w j))
    (ma : ∀ k n j, Measurable (fun w => A k n w j)) (mb : ∀ k j, Measurable (fun w => B k w j))
    (ix : ∀ᶠ n in atTop, ∀ j, Integrable (fun w => (X n w j : ℝ)) P) (iy : ∀ j, Integrable (fun w => (Y w j : ℝ)) Q)
    (ax : ∀ k n, ∀ᵐ w ∂P, ∀ j, A k n w j ≤ X n w j) (by' : ∀ k, ∀ᵐ w ∂Q, ∀ j, B k w j ≤ Y w j)
    (event : ∀ᵐ w ∂Q, ∀ j, ∀ᶠ k in atTop, B k w j = Y w j)
    (means : ∀ j, Tendsto (fun n => ∫ w, (X n w j : ℝ) ∂P) atTop (𝓝 (∫ w, (Y w j : ℝ) ∂Q)))
    (approx : ∀ k (g : (J → ℕ) → ℝ), Tendsto (fun n => ∫ w, g (A k n w) ∂P) atTop (𝓝 (∫ w, g (B k w) ∂Q)))
    (f : (J → ℕ) → ℝ) (M : ℝ) (bnd : ∀ v, |f v| ≤ M) :
    Tendsto (fun n => ∫ w, f (X n w) ∂P) atTop (𝓝 (∫ w, f (Y w) ∂Q)) := by
  let err := fun k => (2*M)*∑ j, ((∫ w, (Y w j : ℝ) ∂Q)-(∫ w, (B k w j : ℝ) ∂Q))
  have conv (j : J) : Tendsto (fun k => ∫ w, (B k w j : ℝ) ∂Q) atTop (𝓝 (∫ w, (Y w j : ℝ) ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => (Y w j : ℝ))
    · exact fun k => ((measurable_of_countable (fun v : ℕ => (v:ℝ))).comp (mb k j)).aestronglyMeasurable
    · exact iy j
    · intro k
      filter_upwards [by' k] with w hw
      simpa using (show (B k w j:ℝ) ≤ Y w j by exact_mod_cast hw j)
    · exact event.mono fun w h => tendsto_const_nhds.congr' ((h j).mono fun k eq => by simp [eq])
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err,sub_self,Finset.sum_const_zero,mul_zero] using
      (tendsto_finset_sum Finset.univ (fun j _ => (tendsto_const_nhds (x := ∫ w, (Y w j:ℝ) ∂Q)).sub (conv j))).const_mul (2*M)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := (herr.eventually_lt_const (show 0 < ε/4 by positivity)).exists
  have errs := (tendsto_finset_sum Finset.univ (fun j _ => (means j).sub (approx k (fun v => (v j:ℝ))))).const_mul (2*M)
  have small := errs.eventually_lt_const (show err k < ε/4 from hk)
  have final := lower_error Q Y (B k) my (mb k) iy (by' k) f M bnd
  filter_upwards [small,Metric.tendsto_nhds.mp (approx k f) (ε/2) (by positivity),ix] with n hn hn' hin
  have start := lower_error P (X n) (A k n) (mx n) (ma k n) hin (ax k n) f M bnd
  have tri := dist_triangle4 (∫ w, f (X n w) ∂P) (∫ w, f (A k n w) ∂P) (∫ w, f (B k w) ∂Q) (∫ w, f (Y w) ∂Q)
  rw [dist_comm (∫ w, f (B k w) ∂Q)] at tri
  simp only [Real.dist_eq] at tri hn' ⊢
  dsimp [err] at hk hn
  linarith only [tri,hn',start,final,hk,hn]
end
end ExtremalQR.PointProcess
