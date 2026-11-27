import IntervalInference
import FiniteMomentFunctional
import FiniteCovariateDelta
import MeasurableCellMomentDraw

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.JointBootstrap DRSelection.JointScore DRSelection.TwoStep DRSelection.Fit
open DRSelection.ScoreCovariates DRSelection.HadamardDelta DRSelection.Bootstrap
open scoped ProbabilityTheory Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR
set_option maxHeartbeats 4000000

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k l : ℕ}

private theorem covariateFst : MeasurePreserving (Prod.fst : Z × W → Z) (P ⊗ₘ κ) P :=
  ⟨measurable_fst,Measure.fst_compProd P κ⟩

theorem covariate_row_L2 {m : Z → ℝ} (h : MemLp m 2 P) : MemLp (fun z : Z × W => m z.1) 2 (P ⊗ₘ κ) :=
  h.comp_measurePreserving covariateFst

private theorem covariate_row_mean {m : Z → ℝ} (h : Measurable m) :
    (∫ z : Z × W, m z.1 ∂(P ⊗ₘ κ)) = ∫ z, m z ∂P := by
  have eq := integral_map (μ:=P ⊗ₘ κ) (f:=m) measurable_fst.aemeasurable h.aestronglyMeasurable
  rw [(covariateFst (P:=P) (κ:=κ)).map_eq] at eq
  exact eq.symm

/-- The parameter and moment coordinates live in their natural product:
the full coefficient path and the vector of population covariate means. -/
noncomputable def parameterAndMoments (s : Design μ P κ r q k) (m : Fin l → Z → ℝ) :
    (Fin (r+q) → Path) × (Fin l → ℝ) := (chartPaths s.truth,fun j => ∫ z, m j z ∂P)

noncomputable def estimatedMomentChange (s : Design μ P κ r q k) (e : Estimator s) (m : Fin l → Z → ℝ)
    (n : ℕ) (o : Ω) : (Fin (r+q) → Path) × (Fin l → ℝ) :=
  (estimatedChange s e n o,fun j => (Real.sqrt n)⁻¹ * ∑ i : Fin n, (m j (s.X i.val o).1-∫ z, m j z ∂P))

/-- At positive sample sizes, perturbing the population pair by its scaled
empirical direction gives exactly the fitted curves and sample means. -/
theorem estimated_moment_argument (s : Design μ P κ r q k) (e : Estimator s)
    (m : Fin l → Z → ℝ) {n : ℕ} (hn : 0<n) (o : Ω) :
    parameterAndMoments s m + (Real.sqrt n)⁻¹ • estimatedMomentChange s e m n o =
      (chartPaths (e.fitted (n,o)), fun j => FCLT.Chaining.sampleMean (fun i : Fin n => m j (s.X i.val o).1)) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := (Real.sqrt_pos.mpr hp).ne'
  apply Prod.ext
  · change chartPaths s.truth + (Real.sqrt n)⁻¹ • (Real.sqrt n • _) = _
    rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    abel
  · funext j
    change (∫ z, m j z ∂P) + (Real.sqrt n)⁻¹ * ((Real.sqrt n)⁻¹ * ∑ i : Fin n,
      (m j (s.X i.val o).1-∫ z, m j z ∂P)) = (∑ i : Fin n, m j (s.X i.val o).1) / (n:ℝ)
    have hsq : Real.sqrt n * Real.sqrt n = (n:ℝ) := Real.mul_self_sqrt hp.le
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←mul_assoc,←mul_inv_rev,hsq]
    field_simp [hp.ne']
    ring

noncomputable def multiplierMomentChange (s : Design μ P κ r q k) (e : Estimator s) (m : Fin l → Z → ℝ)
    {n : ℕ} {V : Type*} (w : Fin n → V → ℝ) (o : Ω) (v : V) : (Fin (r+q) → Path) × (Fin l → ℝ) :=
  (multiplierChange s e w o v, fun j => FCLT.Chaining.projection (fun i : Fin n => m j (s.X i.val o).1) w v)

/-- A functional of the two fitted coefficient curves and finitely many
covariate means has a common ordinary and feasible multiplier limit.
The covariance uses the same covariate and observed outcome in each row.
The derivative acts on continuous coefficient directions and arbitrary
Euclidean moment directions. -/
theorem fitted_interval_moment_delta (s : Design μ P κ r q k) (e : Estimator s)
    (m : Fin l → Z → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : ((Fin (r+q) → Path) × (Fin l → ℝ)) → F) (mf : Measurable f)
    {D : Set ((Fin (r+q) → Path) × (Fin l → ℝ))}
    {L : ((Fin (r+q) → Path) × (Fin l → ℝ)) →L[ℝ] F}
    (deriv : HasTangentialDeriv f D ((range (vectorEmbed (r+q))) ×ˢ (univ : Set (Fin l → ℝ)))
      (parameterAndMoments s m) L) :
    let t := fun n : ℕ => (Real.sqrt n)⁻¹
    let x := parameterAndMoments s m
    let base := estimatedMomentChange s e m
    let B := fun n o => multiplierMomentChange s e m (w n) o
    Tendsto (fun n => (μ : Measure Ω) {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
    VanishesInOuterProbability (fun _ => (μ : Measure Ω))
      (fun n o => (Q n).real {v | x+t n • base n o+t n • B n o v ∉ D}) →
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0)
      (ν : ProbabilityMeasure (Fin ((r+q)+l) → C(Interval,ℝ))),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      Marginals (P ⊗ₘ κ) (withMoments (e:=fun _ => r+q) G (fun j z => m j z.1)
        (fun j => (hm j).comp measurable_fst) (fun j => covariate_row_L2 (lp j))) ν ∧
      let rawLaw := (ν : Measure (Fin ((r+q)+l) → C(Interval,ℝ))).map (vectorEmbed ((r+q)+l))
      let target := (rawLaw.map (liftWithMoments (embeddedMatrixOp (-(inversePathField H hn))) l)).map
        (L.comp (extractMoments (r+q) l (node 0 0)))
      (∀ h : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (μ : Measure Ω) (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target)) ∧
        Tendsto (fun n => OuterWeak.lower (μ : Measure Ω) (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o =>
        lawGap (Q n) (fun v => change f (x+t n • base n o) (t n) (B n o v)) target) := by
  intro t x base B dom domB
  obtain ⟨G,H,hn,_,hG,hH,_,_,_,rep,repB⟩ := fitted_interval_experiment s e Q w mw wi wn
  let M := fun j (z : Z × W) => m j z.1
  have hM (j : Fin l) : Measurable (M j) := (hm j).comp measurable_fst
  have h2 (j : Fin l) : MemLp (M j) 2 (P ⊗ₘ κ) := covariate_row_L2 (κ:=κ) (lp j)
  let g := withMoments (e:=fun _ => r+q) G M hM h2
  let T := extractMoments (r+q) l (node 0 0)
  let xx := Fin.append (chartPaths s.truth) (fun j => BoundedContinuousFunction.const Time (∫ z, m j z ∂P))
  let X := fun n o => Fin.append (estimatedChange s e n o)
    (secondBlock (a:=r+q) (b:=l) (fun i => (g i).empirical s.X n o))
  let ZB := fun n o v => Fin.append (multiplierChange s e (w n) o v)
    (secondBlock (a:=r+q) (b:=l) (multiplierPaths (P ⊗ₘ κ) g s.X n o (w n) v))
  have hx : T xx = x := extractMoments_append _ _ _
  have hbase (n : ℕ) (o : Ω) : T (X n o) = base n o := by
    dsimp only [X,g]
    rw [ordinary_moment_block (d:=r+q) (k:=l) (e:=fun _ => r+q) G M hM h2]
    unfold M
    simp only [covariate_row_mean (hm _)]
    exact extractMoments_append _ _ _
  have hb (n : ℕ) (o : Ω) (v : V n) : T (ZB n o v) = B n o v := by
    dsimp only [ZB,g]
    rw [multiplier_moment_block (d:=r+q) (k:=l) (e:=fun _ => r+q) G M hM h2]
    exact extractMoments_append _ _ _
  have hd : HasTangentialDeriv (f ∘ T) (T ⁻¹' D) (range (vectorEmbed ((r+q)+l))) xx (L.comp T) :=
    finite_moment_tangential_deriv (node 0 0) (hx.symm ▸ deriv)
  have ht : Tendsto t atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
      simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact tendsto_inv_atTop_zero.comp hs
  have pos : ∀ᶠ n in atTop, 0<t n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h))
  have mz (n : ℕ) (o : Ω) : Measurable (ZB n o) :=
    measurable_cell_moment_draw s.X s.D s.Y s.scoreCells s.jacobianCells _ g o (w n) (mw n)
  have my (n : ℕ) (o : Ω) :
      AEMeasurable (fun v => change (f ∘ T) (xx+t n • X n o) (t n) (ZB n o v)) (Q n) := by
    let a := xx + t n • X n o
    have hc : Continuous (fun z : Fin ((r+q)+l) → Path => T (a+t n • z)) := by fun_prop
    have hp := mf.comp (hc.measurable.comp (mz n o))
    exact (((continuous_const_smul (t n)⁻¹).measurable).comp
      ((continuous_sub_right (f (T a))).measurable.comp hp)).aemeasurable
  have h := fitted_finite_covariate_delta (d:=r+q) (q:=r+q) (k:=l) (e:=fun _ => r+q)
    (μ : Measure Ω) (P ⊗ₘ κ) s.X s.measurableX s.iid s.law G M hM h2 Q w mw wi wn
    (-(inversePathField H hn)) (estimatedChange s e) (fun n o => multiplierChange s e (w n) o) hd ht pos
  dsimp only [X,g] at hbase
  dsimp only [ZB,g] at hb
  obtain ⟨ν,marg,res⟩ := h (by simpa only [ordinary_score_block] using rep)
    (by simpa only [multiplier_score_block] using repB) (fun n o => (mz n o).aemeasurable) my
    (by simpa only [mem_preimage,map_add,map_smul,hx,hbase] using dom)
    (by simpa only [mem_preimage,map_add,map_smul,hx,hbase,hb] using domB)
  refine ⟨G,H,hn,ν,hG,hH,marg,?_⟩
  simpa only [change_precomp_linear,map_add,map_smul,hx,hbase,hb] using res

end DRSelection.IntervalDR
