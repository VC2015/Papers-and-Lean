import ExtremalQR.LevelScores
import ExtremalQR.IntermediateRegression

/-! At finitely many quantile levels the fitted coefficients have a common
linear representation in the scores. Combining the approximations on their
original sample space preserves the correlations between levels in (5.8). -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev idx {k d : ℕ} := @finProdFinEquiv k d

noncomputable def blockInverse {d k : ℕ} (H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ)) (c : ℝ)
    (v : V (k*d)) (i : Fin k) : V d := inverseScore H c (fun a => v (idx (i,a)))

theorem continuous_blockInverse {d k : ℕ} (H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ)) (c : ℝ) :
    Continuous (@blockInverse d k H c) := continuous_pi fun _ =>
      (inverseScore H c).continuous_of_finiteDimensional.comp (continuous_pi fun _ => continuous_apply _)

theorem jointly_close {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] {k : ℕ}
    (P : Measure Ω) (z b : ℕ → Ω → Fin k → E)
    (h : ∀ i r, 0 < r → Tendsto (fun n => P {w | r ≤ dist (z n w i) (b n w i)}) atTop (𝓝 0)) :
    ∀ r > 0, Tendsto (fun n => P {w | r ≤ dist (z n w) (b n w)}) atTop (𝓝 0) := by
  intro r hr
  let A := fun i n => {w | r ≤ dist (z n w i) (b n w i)}
  have ht : Tendsto (fun n => ∑ i, P (A i n)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun i _ => h i r hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => zero_le _)) (Eventually.of_forall fun n => ?_)
  apply le_trans _ (measure_iUnion_fintype_le P (fun i => A i n))
  apply measure_mono
  intro w hw
  by_contra hn
  have small : ∀ i, dist (z n w i) (b n w i) < r := fun i =>
    lt_of_not_ge fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
  exact (not_lt_of_ge hw) ((dist_pi_lt_iff hr).mpr small)

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]

/-- The joint estimator limit (5.7)–(5.8), under population normalization
(5.3). The score covariance is the design second moment times the displayed
level factor. Applying the same inverse Hessian to each block gives the joint
law of the fitted regression quantiles. -/
theorem joint_intermediate_symmetric (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    {d k : ℕ} (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (l : Fin k → ℝ) (hl : ∀ i, 0 < l i) (mq : ∀ i n, Measurable (fun x => q x (S.p n*l i)))
    (β : ℝ → V d) (hβ : ∀ i n x, q x (S.p n*l i) = designFunctional (row x) (β (S.p n*l i)))
    (fit : Fin k → ℕ → Ω → V d) (mfit : ∀ i n, Measurable (fit i n))
    (minim : ∀ i n w t, ∑ j, Extreme.checkLoss (S.p n*l i)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit i n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*l i) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    {m : ℝ} (hm : 1 < m) (ref : V d)
    (spacing : ∀ i, ∀ᶠ n in atTop, Q (m*(S.p n*l i))-Q (S.p n*l i) =
      designFunctional ref (β (m*(S.p n*l i))-β (S.p n*l i))) :
    let J := fun v : Fin (k*d) => (idx.symm v).1
    let a := fun v : Fin (k*d) => (idx.symm v).2
    let D := fun u v => (∫ x, row x (a u)*row x (a v) ∂μ)*
      min (l (J u)) (l (J v))/Real.sqrt (l (J u)*l (J v))
    let c := ExtremalQR.Intermediate.curvature m ξ
    let z := fun n w i => (Real.sqrt ((S.p n*l i)*S.T n) /
      designFunctional ref (β (m*(S.p n*l i))-β (S.p n*l i))) • (fit i n w-β (S.p n*l i))
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ u v, H u v = H v u) ∧ (∀ t, H t t = ∫ x, (∑ j, row x j*t j)^2/(K x)^ξ ∂μ) ∧
      ∃ G : ProbabilityMeasure (V (k*d)),
      (∀ t : V (k*d), (∫ v : V (k*d), Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      ∃ mz : ∀ n, Measurable (z n), Tendsto (fun n => P.map (mz n).aemeasurable) atTop
        (𝓝 (G.map (continuous_blockInverse (k := k) H c).measurable.aemeasurable)) := by
  intro J a D c z
  let L := fun i => S.atLevel (l i) (hl i) (mq i)
  obtain ⟨H,hs,hc,hM⟩ := S.exists_design_hessian row meas mK B bound rank
  let U := fun n w v => (L (J v)).scoreVector row n w (a v)
  obtain ⟨G,hG,mU,hU⟩ := S.stacked_scores row meas B bound a (fun v => l (J v))
    (fun v => hl (J v)) (fun v => mq (J v))
  let b := fun n w => blockInverse H c (U n w)
  have mb n : Measurable (b n) := (continuous_blockInverse H c).measurable.comp (mU n)
  let ν := G.map (continuous_blockInverse (k := k) H c).measurable.aemeasurable
  have hb : Tendsto (fun n => P.map (mb n).aemeasurable) atTop (𝓝 ν) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ G hU (continuous_blockInverse H c)).congr
    intro n
    apply Subtype.ext
    exact Measure.map_map (continuous_blockInverse H c).measurable (mU n)
  have mz n : Measurable (z n) := by
    apply measurable_pi_lambda
    intro i
    exact ((mfit i n).sub (measurable_const (a := β (S.p n*l i)))).const_smul
      (Real.sqrt ((S.p n*l i)*S.T n)/designFunctional ref (β (m*(S.p n*l i))-β (S.p n*l i)))
  refine ⟨H,hs,hM,G,hG,mz,ExtremalQR.StochasticArgmin.weak_of_close P z b mz mb ν hb (jointly_close P.toMeasure z b ?_)⟩
  intro i
  obtain ⟨_,_,_,close,_⟩ := (L i).iid_regression_weak row meas B bound (fun n => β (S.p n*l i))
    (hβ i) (fit i) (mfit i) (minim i) hm H hs hc (fun t => by simpa only [designFunctional_apply] using hM t)
  intro r hr
  apply (close r hr).congr'
  filter_upwards [spacing i] with n hn
  have he (w) : b n w i = inverseScore H c ((L i).scoreVector row n w) := by
    unfold b blockInverse
    congr 1
    ext j
    simp only [U,J,a,Equiv.symm_apply_apply]
  apply congrArg P.toMeasure
  ext w
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,he]
  have esc : (L i).scale m n = Real.sqrt ((S.p n*l i)*S.T n)/
      designFunctional ref (β (m*(S.p n*l i))-β (S.p n*l i)) := by
    change Real.sqrt ((S.p n*l i)*S.T n)/(Q (m*(S.p n*l i))-Q (S.p n*l i)) = _
    rw [hn]
  rw [esc]

/-- Joint weak law under the selected sampling model. -/
theorem iid_joint_intermediate_regression (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    {d k : ℕ} (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (l : Fin k → ℝ) (hl : ∀ i, 0 < l i) (mq : ∀ i n, Measurable (fun x => q x (S.p n*l i)))
    (β : ℝ → V d) (hβ : ∀ i n x, q x (S.p n*l i) = designFunctional (row x) (β (S.p n*l i)))
    (fit : Fin k → ℕ → Ω → V d) (mfit : ∀ i n, Measurable (fit i n))
    (minim : ∀ i n w t, ∑ j, Extreme.checkLoss (S.p n*l i)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit i n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*l i) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    {m : ℝ} (hm : 1 < m) (ref : V d)
    (spacing : ∀ i, ∀ᶠ n in atTop, Q (m*(S.p n*l i))-Q (S.p n*l i) =
      designFunctional ref (β (m*(S.p n*l i))-β (S.p n*l i))) :
    let J := fun v : Fin (k*d) => (idx.symm v).1
    let a := fun v : Fin (k*d) => (idx.symm v).2
    let D := fun u v => (∫ x, row x (a u)*row x (a v) ∂μ)*
      min (l (J u)) (l (J v))/Real.sqrt (l (J u)*l (J v))
    let c := ExtremalQR.Intermediate.curvature m ξ
    let z := fun n w i => (Real.sqrt ((S.p n*l i)*S.T n) /
      designFunctional ref (β (m*(S.p n*l i))-β (S.p n*l i))) • (fit i n w-β (S.p n*l i))
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ t, H t t = ∫ x, (∑ j, row x j*t j)^2/(K x)^ξ ∂μ) ∧
      ∃ G : ProbabilityMeasure (V (k*d)),
      (∀ t : V (k*d), (∫ v : V (k*d), Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      ∃ mz : ∀ n, Measurable (z n), Tendsto (fun n => P.map (mz n).aemeasurable) atTop
        (𝓝 (G.map (continuous_blockInverse (k := k) H c).measurable.aemeasurable)) := by
  intro J a D c z
  obtain ⟨H,_,hM,G,hG,mz,hz⟩ := S.joint_intermediate_symmetric row meas mK B bound rank l hl mq β hβ
    fit mfit minim hm ref spacing
  exact ⟨H,hM,G,hG,mz,hz⟩

end ExtremalQR.Curvature.IntermediateSample
