import JointGridLaw
import ConditionalOperator
import OuterScoreMetric

open Filter MeasureTheory ProbabilityTheory Set Finset
open DRSelection.Inference DRSelection.Inference.GridConsistency DRSelection.Bootstrap
open DRSelection.JointScore DRSelection.FCLT.BracketULLN DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.FiniteThreshold

variable {Θ O S : Type*} [PseudoMetricSpace Θ] [MeasurableSpace O] [MeasurableSpace S]

private theorem avg_abs_le {n : ℕ} (v : Fin n → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |v i| ≤ b) :
    |avg v| ≤ b := by
  by_cases hn : n = 0
  · subst n
    simpa [avg_eq] using hb
  · letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty (fun i _ => h i))

/-- All finitely many sample averages may be evaluated at the random fit.
Only the true score is required to be measurable; the fitted parameter
converges in outer probability. -/
private theorem fit_mean (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (X : ℕ → O → S) (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (law : ∀ i, μ.map (X i)=P) (K : Set Θ) (θ : Θ) (fit : ℕ × O → Θ)
    (inside : ∀ᶠ a in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), fit a ∈ K)
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ))
    (g : Θ → S → ℝ) (mg : Measurable (g θ)) (ig : Integrable (g θ) P) (L : ℝ) (hL : 0 ≤ L)
    (lip : ∀ x ∈ K, ∀ s, |g x s-g θ s| ≤ L*dist x θ) :
    Tendsto (fun p : ℕ × O => avg (fun i : Fin p.1 => g (fit p) (X i p.2)))
      (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 (∫ s, g θ s ∂P)) := by
  let ℱ := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
  have same i : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have base : IdentDistrib (X 0) id μ P := ⟨(mx 0).aemeasurable,aemeasurable_id,by simp [law]⟩
  have meas (n) : AEStronglyMeasurable (average X (g θ) n) μ := by
    unfold DRSelection.FCLT.BracketULLN.average
    exact (((range n).aemeasurable_sum (fun i _ => (mg.comp (mx i)).aemeasurable)).div_const _).aestronglyMeasurable
  have oracle : Tendsto (fun p : ℕ × O => avg (fun i : Fin p.1 => g θ (X i p.2))) ℱ (𝓝 (∫ s, g θ s ∂P)) := by
    have h := tendstoInMeasure_of_tendsto_ae meas (endpoint_slln μ P X (fun _ _ hij => ind.indepFun hij) same base (g θ) mg ig)
    rw [tendsto_outer_iff]
    intro ε he δ hd
    have eq (n : ℕ) (o : O) : avg (fun i : Fin n => g θ (X i o)) = DRSelection.FCLT.BracketULLN.average X (g θ) n o := by
      rw [avg_eq, Fin.sum_univ_eq_sum_range (fun i => g θ (X i o)) n]
      rfl
    simpa only [eq] using (h ε he).eventually_le_const (ENNReal.coe_pos.mpr hd)
  have rate : Tendsto (fun p => L*dist (fit p) θ) ℱ (𝓝 0) := by
    simpa only [dist_self,mul_zero] using (con.dist (tendsto_const_nhds (x:=θ))).const_mul L
  let err (p : ℕ × O) := avg (fun i : Fin p.1 => g (fit p) (X i p.2)-g θ (X i p.2))
  have herr : Tendsto err ℱ (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero err).2
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ rate
    filter_upwards [inside] with p hp
    exact avg_abs_le _ (mul_nonneg hL dist_nonneg) (fun i => lip (fit p) hp (X i p.2))
  have eq (p : ℕ × O) : err p + avg (fun i : Fin p.1 => g θ (X i p.2)) =
      avg (fun i : Fin p.1 => g (fit p) (X i p.2)) := by
    simp only [err,avg,expect_sub_distrib,sub_add_cancel]
  simpa only [eq,zero_add] using herr.add oracle

/-- A centered Gaussian multiplier vector, using one common weight for
all rows and an empirically fitted row function at each fixed threshold. -/
noncomputable def finiteScoreDraw {m n : ℕ} {V : Type*} (X : ℕ → O → S) (ψ : Θ → Fin m → S → ℝ)
    (θ : Θ) (o : O) (w : Fin n → V → ℝ) (v : V) (j : Fin m) :=
  Real.sqrt n * DRSelection.Inference.increment (fun i => w i v - (n:ℝ)⁻¹*∑ l, w l v)
    (fun i => ψ θ j (X i.val o))

omit [PseudoMetricSpace Θ] [MeasurableSpace O] [MeasurableSpace S] in
theorem measurable_finiteScoreDraw {m n : ℕ} {V : Type*} [MeasurableSpace V]
    (X : ℕ → O → S) (ψ : Θ → Fin m → S → ℝ) (θ : Θ) (o : O)
    (w : Fin n → V → ℝ) (hw : ∀ i, Measurable (w i)) :
    Measurable (finiteScoreDraw X ψ θ o w) := by
  apply measurable_pi_lambda
  intro j
  unfold finiteScoreDraw DRSelection.Inference.increment
  fun_prop

/-- The covariance of the entire vector is estimated even when the
outcome has atoms at the selected thresholds. No continuity with respect
to the thresholds enters this finite-dimensional argument. -/
theorem finite_fitted_score_limit {m : ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (X : ℕ → O → S) (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (law : ∀ i, μ.map (X i)=P) (K : Set Θ) (θ : Θ) (hθ : θ ∈ K) (fit : ℕ × O → Θ)
    (inside : ∀ᶠ a in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), fit a ∈ K)
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ))
    (ψ : Θ → Fin m → S → ℝ) (mg : ∀ j, Measurable (ψ θ j)) (h2 : ∀ j, MemLp (ψ θ j) 2 P)
    (M L : Fin m → ℝ) (hM : ∀ j, 0 ≤ M j) (hL : ∀ j, 0 ≤ L j)
    (bd : ∀ j x, x ∈ K → ∀ s, |ψ x j s| ≤ M j)
    (lip : ∀ j x, x ∈ K → ∀ s, |ψ x j s-ψ θ j s| ≤ L j*dist x θ)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
      (finiteScoreDraw X ψ (fit (n,o)) o (w n)) (jointGridLaw P (ψ θ) mg h2)) := by
  let ℱ := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
  let a (n : ℕ) (o : O) := observed X (ψ (fit (n,o))) n o
  have first (j : Fin m) : Tendsto (fun p : ℕ × O => avg (a p.1 p.2 j)) ℱ (𝓝 (∫ s, ψ θ j s ∂P)) :=
    fit_mean μ P X mx ind law K θ fit inside con (fun x => ψ x j) (mg j)
      ((h2 j).integrable (by norm_num)) (L j) (hL j) (lip j)
  have second (j l : Fin m) : Tendsto (fun p : ℕ × O => avg (fun i => a p.1 p.2 j i * a p.1 p.2 l i)) ℱ
      (𝓝 (∫ s, ψ θ j s*ψ θ l s ∂P)) := by
    apply fit_mean μ P X mx ind law K θ fit inside con (fun x s => ψ x j s*ψ x l s)
      ((mg j).mul (mg l)) ((h2 j).integrable_mul (h2 l)) (L j*M l+M j*L l) (add_nonneg (mul_nonneg (hL j) (hM l)) (mul_nonneg (hM j) (hL l)))
    intro x hx s
    rw [show ψ x j s*ψ x l s - ψ θ j s*ψ θ l s =
      (ψ x j s-ψ θ j s)*ψ x l s + ψ θ j s*(ψ x l s-ψ θ l s) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (L j*dist x θ)*M l + M j*(L l*dist x θ) := add_le_add
        (mul_le_mul (lip j x hx s) (bd l x hx s) (abs_nonneg _) (mul_nonneg (hL _) dist_nonneg))
        (mul_le_mul (bd j θ hθ s) (lip l x hx s) (abs_nonneg _) (hM _))
      _ = _ := by ring
  have consistent : Tendsto (fun p : ℕ × O => empCov (a p.1 p.2)) ℱ (𝓝 (popCov P (ψ θ))) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l => (second j l).sub ((first j).mul (first l))
  let hV := popCov_psd P (ψ θ) mg h2
  rw [jointGridLaw_eq P (ψ θ) mg h2 hV]
  apply estimated_grid_multiplier_limit (fun _ => μ) Q w hw hi hN a ⟨_,hV⟩
  intro ε hε
  simp only [rootNLoading_eq_centeredFactor,centeredFactor_cov]
  have good := (Metric.tendsto_nhds.mp consistent ε hε).mono (fun p hp => (not_lt_of_ge hp.le))
  simpa only [not_not] using DRSelection.FCLT.Chaining.outer_bad_zero μ
    (fun n o => ¬ε < dist (empCov (a n o)) (popCov P (ψ θ))) good

end DRSelection.FiniteThreshold
