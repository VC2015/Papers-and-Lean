import BLCompactNeighborhood
import MatrixPathMap

/-! Estimated multiplier coefficients can depend on the data. Conditional
convergence of the input law bounds the input norm in multiplier
probability, so consistency of the operators controls their products. -/
open Filter Set MeasureTheory
open DRSelection.Bootstrap DRSelection.HadamardDelta DRSelection.JointScore
open scoped Topology
noncomputable section
namespace DRSelection.JointBootstrap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]

omit [NormedSpace ℝ E] in
private theorem exists_norm_tail (γ : Measure E) [IsProbabilityMeasure γ] {ε : ℝ} (hε : 0 < ε) :
    ∃ R > (0:ℝ), γ.real (Metric.closedBall (0:E) R)ᶜ < ε := by
  let A (n : ℕ) := (Metric.closedBall (0:E) (n:ℝ))ᶜ
  have anti : Antitone A := fun _ _ h => compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast h))
  have empty : ⋂ n, A n = ∅ := by
    apply subset_antisymm _ (empty_subset _)
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact (mem_iInter.1 hx n) (by simpa using hn.le)
  have H := tendsto_measure_iInter_atTop (μ:=γ) (fun n => Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at H
  have real_lim : Tendsto (fun n => γ.real (A n)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp H
  obtain ⟨n,hn,hp⟩ := ((real_lim.eventually_lt_const hε).and (eventually_gt_atTop (0:ℕ))).exists
  exact ⟨n,Nat.cast_pos.2 hp,hn⟩

omit [MeasurableSpace F] [BorelSpace F] in
/-- Consistency of the fitted linear operator controls the coupled
feasible-to-oracle remainder in conditional multiplier probability. -/
theorem conditional_operator_remainder {O : Type*} [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ] {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (γ : Measure E) [IsProbabilityMeasure γ] (X : ∀ n, O → V n → E)
    (mX : ∀ n o, AEMeasurable (X n o) (Q n))
    (weak : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (X n o) γ))
    (A : ℕ → O → E →L[ℝ] F) (L : E →L[ℝ] F)
    (consistent : VanishesInOuterProbability (fun _ => μ) (fun n o => ‖A n o-L‖)) :
    ∀ δ > (0:ℝ), VanishesInOuterProbability (fun _ => μ) (fun n o =>
      (Q n).real {v | δ < dist (A n o (X n o v)) (L (X n o v))}) := by
  intro δ hδ κ hκ
  obtain ⟨R,hR,small⟩ := exists_norm_tail γ (half_pos hκ)
  let K := Metric.closedBall (0:E) R
  let τ := δ/(R+1)
  have hτ : 0<τ := div_pos hδ (by positivity)
  have lim := (consistent τ hτ).add (weak (κ/2) (half_pos hκ))
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa using lim)
  intro n
  refine le_trans (b := μ.real ({o | τ < ‖A n o-L‖} ∪ {o | κ/2 < lawGap (Q n) (X n o) γ}))
    (measureReal_mono ?_) (measureReal_union_le _ _)
  intro o bad
  by_contra! h
  have hA : ‖A n o-L‖ ≤ τ := le_of_not_gt (fun ex => h (Or.inl ex))
  have hgap : lawGap (Q n) (X n o) γ ≤ κ/2 := le_of_not_gt (fun ex => h (Or.inr ex))
  have sub : {v | δ < dist (A n o (X n o v)) (L (X n o v))} ⊆ {v | X n o v ∉ Metric.thickening 1 K} := by
    intro v hv inside
    obtain ⟨u,hu,hd⟩ := Metric.mem_thickening_iff.1 inside
    have normu : ‖u‖ ≤ R := by simpa [K] using hu
    have xv : ‖X n o v‖ ≤ R+1 := by
      have H := dist_triangle (X n o v) u 0
      rw [dist_zero_right,dist_zero_right] at H
      linarith
    have op := (A n o-L).le_opNorm (X n o v)
    change δ < dist (A n o (X n o v)) (L (X n o v)) at hv
    rw [dist_eq_norm] at hv
    have rhs : τ*(R+1) = δ := div_mul_cancel₀ _ (by positivity)
    exact (not_lt_of_ge (op.trans ((mul_le_mul hA xv (norm_nonneg _) hτ.le).trans_eq rhs))) hv
  have tail := bl_neighborhood_bound (Q n) (X n o) (mX n o) γ (K:=K)
    Metric.isClosed_closedBall (r:=1) zero_lt_one
  simp only [min_self,one_mul] at tail
  have bd := (measureReal_mono (μ:=Q n) sub).trans tail
  change κ < (Q n).real {v | δ < dist (A n o (X n o v)) (L (X n o v))} at bad
  change γ.real Kᶜ < κ/2 at small
  linarith


/-- A consistent data-dependent continuous linear operator can replace its
population limit throughout the conditional bootstrap in normed spaces. -/
theorem conditional_fitted_operator {O : Type*} [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ] {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (γ : Measure E) [IsProbabilityMeasure γ] (X : ∀ n, O → V n → E)
    (mX : ∀ n o, AEMeasurable (X n o) (Q n))
    (weak : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (X n o) γ))
    (A : ℕ → O → E →L[ℝ] F) (L : E →L[ℝ] F)
    (consistent : VanishesInOuterProbability (fun _ => μ) (fun n o => ‖A n o-L‖)) :
    VanishesInOuterProbability (fun _ => μ) (fun n o =>
      lawGap (Q n) (fun v => A n o (X n o v)) (γ.map L)) := by
  apply conditional_delta_transfer (fun _ => μ) Q γ L X _ mX
    (fun n o => (A n o).continuous.measurable.comp_aemeasurable (mX n o)) weak
  exact conditional_operator_remainder μ Q γ X mX weak A L consistent

/-- The largest uniform coefficient error controls the operator norm of a
matrix field. The factor counts the number of input coordinates. -/
theorem matrixPathMap_sub_bound {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {d k : ℕ} (A B : Fin k → Fin d → R) :
    ‖matrixPathMap A-matrixPathMap B‖ ≤ (d:ℝ)*‖A-B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖matrixPathMap A z j - matrixPathMap B z j‖ ≤ _
  simp only [matrixPathMap_apply,← Finset.sum_sub_distrib,← sub_mul]
  calc
    _ ≤ ∑ i, ‖(A j i-B j i)*z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖A-B‖*‖z‖ := Finset.sum_le_sum fun i _ =>
      (norm_mul_le _ _).trans (mul_le_mul
        ((norm_le_pi_norm ((A-B) j) i).trans (norm_le_pi_norm (A-B) j))
        (norm_le_pi_norm z i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [mul_assoc]

open DRSelection.IntervalPaths DRSelection.VectorIntervalGrid

/-- Estimated threshold-specific coefficient matrices may act on the fitted
score paths. Uniform entry consistency and the conditional score FCLT
suffice to transfer the law; no multiplier remainder or joint independence
between the fitted matrix and fitted score is assumed. -/
theorem conditional_fitted_matrix {d k : ℕ} {O : Type*} [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ] {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (γ : Measure (Fin d → Path)) [IsProbabilityMeasure γ] (X : ∀ n, O → V n → Fin d → Path)
    (mX : ∀ n o, AEMeasurable (X n o) (Q n))
    (weak : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (X n o) γ))
    (A : ℕ → O → Fin k → Fin d → Path) (B : Fin k → Fin d → Path)
    (consistent : VanishesInOuterProbability (fun _ => μ) (fun n o => ‖A n o-B‖)) :
    VanishesInOuterProbability (fun _ => μ) (fun n o =>
      lawGap (Q n) (fun v => matrixPathMap (A n o) (X n o v)) (γ.map (matrixPathMap B))) := by
  apply conditional_fitted_operator μ Q γ X mX weak (fun n o => matrixPathMap (A n o)) (matrixPathMap B)
  intro ε hε
  have hp : (0:ℝ) < d+1 := by positivity
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (consistent (ε/(d+1)) (div_pos hε hp))
  intro n
  refine measureReal_mono ?_
  intro o ex
  apply (div_lt_iff₀ hp).2
  have h := matrixPathMap_sub_bound (A n o) B
  change ε < ‖matrixPathMap (A n o)-matrixPathMap B‖ at ex
  linarith [norm_nonneg (A n o-B)]

end DRSelection.JointBootstrap
