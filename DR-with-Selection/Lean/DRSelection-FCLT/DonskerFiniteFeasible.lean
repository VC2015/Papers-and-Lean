import FiniteFittedBootstrap
import ConditionalOperatorRemainder
import Mathlib.MeasureTheory.Measure.Dirac

/-! The feasible finite-threshold bootstrap and its oracle approximation
use the same multiplier draw. Their conditional distance is negligible,
so additional empirical covariate coordinates can be retained unchanged. -/
open MeasureTheory ProbabilityTheory Filter Set Finset
open DRSelection.JointScore DRSelection.Inference DRSelection.Bootstrap DRSelection.JointBootstrap
open DRSelection.Fit DRSelection.Model DRSelection.ScoreIncrements DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.FiniteThreshold
variable {O : Type*} [MeasurableSpace O]
variable {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]

/-- A conditional limit concentrated at zero makes the conditional norm
tail vanish at each positive radius. -/
private theorem dirac_weak_tail {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure O) [IsProbabilityMeasure μ] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (X : ∀ n, O → V n → E) (mX : ∀ n o, Measurable (X n o))
    (weak : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (X n o) (Measure.dirac 0))) :
    ∀ δ > (0:ℝ), VanishesInOuterProbability (fun _ => μ)
      (fun n o => (Q n).real {v | δ < ‖X n o v‖}) := by
  intro δ hδ κ hκ
  let c := min δ 1
  have hc : 0<c := lt_min hδ zero_lt_one
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (weak (c*κ) (mul_pos hc hκ))
  intro n
  refine measureReal_mono (μ:=μ) ?_
  intro o ho
  have h := DRSelection.HadamardDelta.bl_neighborhood_bound (Q n) (X n o) (mX n o).aemeasurable
    (Measure.dirac (0:E)) (K:={(0:E)}) isClosed_singleton hδ
  rw [Metric.thickening_singleton] at h
  have zero : (Measure.dirac (0:E)).real ({(0:E)}ᶜ : Set E) = 0 := by
    simp [measureReal_def]
  rw [zero,mul_zero,zero_add] at h
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left ho hc)
  have sub : {v | δ < ‖X n o v‖} ⊆ {v | X n o v ∉ Metric.ball 0 δ} := by
    intro v hv
    change ¬dist (X n o v) 0 < δ
    rw [dist_zero_right]
    exact not_lt_of_ge (le_of_lt hv)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=Q n) sub) hc.le).trans h

/-- With zero population rows the Gaussian target is a point mass, even
when the other coordinates of a larger process are nondegenerate. -/
private theorem zero_joint_grid {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (d : ℕ) (g : Fin d → S → ℝ) (z : ∀ j t, g j t = 0)
    (mg : ∀ i, Measurable (g i)) (lg : ∀ i, MemLp (g i) 2 P) :
    (jointGridLaw P g mg lg : Measure (Fin d → ℝ)) = Measure.dirac 0 := by
  have psd := popCov_psd P g mg lg
  rw [jointGridLaw_eq P g mg lg psd]
  have eq : (0 : Matrix (Fin d) (Fin d) ℝ)^2 = GridConsistency.popCov P g := by
    ext i j
    simp [GridConsistency.popCov,z]
  have root := Matrix.PosSemidef.eq_sqrt_of_sq_eq (A:=(0:Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.zero psd eq
  rw [← root,gridGaussianLaw]
  have tr : gridTransform (0:Matrix (Fin d) (Fin d) ℝ) = fun _ => (0:Fin d → ℝ) := by
    funext x j
    simp [gridTransform]
  simp [tr,Measure.map_const]

/-- Uniform consistency of the fitted parameters and Lipschitz scores
suffices to remove fitting from the finite multiplier vector on the same
draw. The weak limit of the score difference is the point mass at zero. -/
theorem finite_score_same_draw {Θ S : Type*} [PseudoMetricSpace Θ] [MeasurableSpace S]
    {d : ℕ} (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (X : ℕ → O → S) (mx : ∀ i, Measurable (X i)) (iid : iIndepFun X μ) (law : ∀ i, μ.map (X i)=P)
    (K : Set Θ) (θ : Θ) (hθ : θ ∈ K) (fit : ℕ × O → Θ)
    (inside : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), fit p ∈ K)
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ))
    (ψ : Θ → Fin d → S → ℝ) (M L : Fin d → ℝ) (hM : ∀ j, 0 ≤ M j) (hL : ∀ j, 0 ≤ L j)
    (bd : ∀ j x, x ∈ K → ∀ s, |ψ x j s| ≤ M j) (lip : ∀ j x, x ∈ K → ∀ s, |ψ x j s-ψ θ j s| ≤ L j*dist x θ)
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i))
    (hi : ∀ n, iIndepFun (w n) (Q n)) (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∀ δ > (0:ℝ), VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real {v |
      δ < dist (finiteScoreDraw X ψ (fit (n,o)) o (w n) v) (finiteScoreDraw X ψ θ o (w n) v)}) := by
  let r := fun x j t => ψ x j t - ψ θ j t
  have zero (j t) : r θ j t = 0 := sub_self _
  have m (j) : Measurable (r θ j) := by simp [r]
  have lp (j) : MemLp (r θ j) 2 P := by simp [r]
  have b (j x) (hx : x∈K) (s : S) : |r x j s| ≤ 2*M j :=
    (abs_sub (ψ x j s) (ψ θ j s)).trans (by linarith [bd j x hx s,bd j θ hθ s])
  have l (j x) (hx : x∈K) (s : S) : |r x j s - r θ j s| ≤ L j * dist x θ := by
    simpa only [zero,sub_zero] using lip j x hx s
  have weak := finite_fitted_score_limit μ P X mx iid law K θ hθ fit inside con r m lp (fun j => 2*M j) L
    (fun j => mul_nonneg (by norm_num) (hM j)) hL b l Q w hw hi hN
  rw [zero_joint_grid P d (r θ) zero m lp] at weak
  have h := dirac_weak_tail μ Q (fun n o => finiteScoreDraw X r (fit (n,o)) o (w n))
    (fun n o => measurable_finiteScoreDraw X r (fit (n,o)) o (w n) (hw n)) weak
  have id (n : ℕ) (o : O) (v : V n) : finiteScoreDraw X r (fit (n,o)) o (w n) v =
      finiteScoreDraw X ψ (fit (n,o)) o (w n) v - finiteScoreDraw X ψ θ o (w n) v := by
    ext j
    simp only [finiteScoreDraw,increment,r,mul_sub,Finset.sum_sub_distrib,Pi.sub_apply]
  simpa only [id,dist_eq_norm] using h

variable {d k : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Uniformly on the finite set of cutoffs, the actual update is
conditionally close to the population linearization at the very same
Gaussian draw, so its covariance with resampled covariate moments is
retained. -/
theorem finite_bootstrap_same_draw (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (y : Fin d → ℝ) (θ : Vec d) (bx : InBox θ) (fit : ℕ × O → Vec d)
    (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ))
    (det : (jacobian P D Y A a s dir reg y θ).det ≠ 0)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let ψ := row (D:=D) (Y:=Y) A a s (fun i => [dir i]) reg y
    let H := jacobian P D Y A a s dir reg y θ
    ∀ δ > (0:ℝ), VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real {v |
      δ < dist (fittedUpdate X D Y A a s dir reg y fit o (w n) v)
        (-matrixPathMap (fun i j => H⁻¹ i j) (finiteScoreDraw X ψ θ o (w n) v))}) := by
  intro ψ H
  let m := row_measurable D hD Y hY A a s (fun i => [dir i]) reg mr y θ
  let lp := row_memLp P D hD Y hY A a s (fun i => [dir i]) reg mr S hS supp y θ bx
  let rc (i : Fin d) := regular_likelihood_entries (A i) (a i) (s i) [dir i] reg mr S hS supp
  have bd (i : Fin d) (x : Vec d) (hx : InBox x) (z : Z × W) : |ψ x i z| ≤ (rc i).B := by
    change |observedEntry (A i) (a i) (s i) [dir i] reg D Y (y i) x z| ≤ _
    unfold observedEntry score
    split_ifs <;> exact (rc i).bounded _ x hx z.1
  have lip (i : Fin d) (x : Vec d) (hx : InBox x) (z : Z × W) : |ψ x i z-ψ θ i z| ≤ (rc i).L * dist x θ :=
    fixed_cell_lipschitz D Y _ (rc i) (y i) x θ hx bx z
  let Zfit (n : ℕ) (o : O) := finiteScoreDraw X ψ (fit (n,o)) o (w n)
  have weak := finite_fitted_score_limit μ P X mx ind law {x | InBox x} θ bx fit fbox con ψ m lp
    (fun i => (rc i).B) (fun i => (rc i).L) (fun i => (rc i).hB) (fun i => (rc i).hL) bd lip Q w hw hi hN
  let J (p : ℕ × O) := (sampleJacobian X D Y A a s dir reg y p (fit p))⁻¹
  have inv := finite_matrix_fit_inverse μ P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx fit fbox con det
  have Jcon : Tendsto (fun p => (fun i j => J p i j)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 (fun i j => H⁻¹ i j)) := inv
  have e : VanishesInOuterProbability (fun _ => μ) (fun n o => ‖-matrixPathMap (fun i j => J (n,o) i j) - (-matrixPathMap (fun i j => H⁻¹ i j))‖) := by
    intro ε hε
    have hp : (0:ℝ) < d+1 := by positivity
    have good : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), ¬ ε < ‖-matrixPathMap (fun i j => J p i j) - (-matrixPathMap (fun i j => H⁻¹ i j))‖ := by
      filter_upwards [Metric.tendsto_nhds.mp Jcon (ε/(d+1)) (div_pos hε hp)] with p hp'
      rw [neg_sub_neg,norm_sub_rev]
      apply not_lt_of_ge
      apply (matrixPathMap_sub_bound (fun i j => J p i j) (fun i j => H⁻¹ i j)).trans
      rw [dist_eq_norm] at hp'
      have le := (lt_div_iff₀ hp).mp hp'
      have nn := norm_nonneg (fun i j => J p i j-H⁻¹ i j)
      change (d:ℝ)*‖fun i j => J p i j-H⁻¹ i j‖ ≤ ε
      change ‖fun i j => J p i j-H⁻¹ i j‖*((d:ℝ)+1) < ε at le
      linarith
    simpa only [not_not] using DRSelection.FCLT.Chaining.outer_bad_zero μ
      (fun n o => ¬ε < ‖-matrixPathMap (fun i j => J (n,o) i j) - (-matrixPathMap (fun i j => H⁻¹ i j))‖) good
  let L := -matrixPathMap (fun i j => H⁻¹ i j)
  let Z0 (n : ℕ) (o : O) := finiteScoreDraw X ψ θ o (w n)
  have fixed := conditional_operator_remainder μ Q (jointGridLaw P (ψ θ) m lp : Measure (Vec d)) Zfit
    (fun n o => (measurable_finiteScoreDraw X ψ (fit (n,o)) o (w n) (hw n)).aemeasurable) weak
    (fun n o => -matrixPathMap (fun i j => J (n,o) i j)) L e
  have close := finite_score_same_draw μ P X mx ind law {x | InBox x} θ bx fit fbox con ψ
    (fun i => (rc i).B) (fun i => (rc i).L) (fun i => (rc i).hB) (fun i => (rc i).hL) bd lip Q w hw hi hN
  have projected : ∀ δ > (0:ℝ), VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real
      {v | δ < dist (L (Zfit n o v)) (L (Z0 n o v))}) := by
    intro δ hδ κ hκ
    let C := ‖L‖+1
    have hc : 0 < C := by dsimp [C]; positivity
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (close (δ/C) (div_pos hδ hc) κ hκ)
    intro n
    apply measureReal_mono (h₂:=measure_ne_top _ _)
    intro o bad
    change κ < (Q n).real {v | δ < dist (L (Zfit n o v)) (L (Z0 n o v))} at bad
    change κ < (Q n).real {v | δ/C < dist (Zfit n o v) (Z0 n o v)}
    apply bad.trans_le
    apply measureReal_mono (h₂:=measure_ne_top _ _)
    intro v hv
    change δ < dist (L (Zfit n o v)) (L (Z0 n o v)) at hv
    apply (div_lt_iff₀ hc).mpr
    have hh : dist (L (Zfit n o v)) (L (Z0 n o v)) ≤ ‖L‖ * dist (Zfit n o v) (Z0 n o v) := by
      simpa only [dist_eq_norm,←L.map_sub] using L.le_opNorm (Zfit n o v-Z0 n o v)
    exact hv.trans_le ((hh.trans (by dsimp [C]; nlinarith [dist_nonneg (x:=Zfit n o v) (y:=Z0 n o v)])) :
      dist (L (Zfit n o v)) (L (Z0 n o v)) ≤ dist (Zfit n o v) (Z0 n o v)*C)
  exact conditional_remainder_add (fun _ => μ) Q _ _ _ fixed projected

end DRSelection.FiniteThreshold
