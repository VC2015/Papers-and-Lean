import UnrestrictedProbit

/-! A concave sample criterion can have tied maximizers only if its score
Jacobian at a maximizer is singular. Indeed, every point of the segment
joining two maximizers would be optimal, so the score derivative vanishes
along their difference. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.Fit DRSelection.Model DRSelection.StochasticZ DRSelection.IntervalDR
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Selection
variable {r k : ℕ} {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]

omit [MeasurableSpace Ω] in
private theorem unique_at_nondegenerate_max (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → Ω → Z × W) (p : ℕ × Ω) (t : Interval) (x y : Vec r)
    (mx : IsMaxOn (empiricalEntry A a .selection [] reg D Y X p t) univ x)
    (my : IsMaxOn (empiricalEntry A a .selection [] reg D Y X p t) univ y)
    (hn : Matrix.det (fun i j : Fin r => empiricalEntry A a .selection [Pi.single j 1,Pi.single i 1] reg D Y X p t x) ≠ 0) : y=x := by
  let f := empiricalEntry A a .selection [] reg D Y X p t
  let g u := fun i : Fin r => empiricalEntry A a .selection [Pi.single i 1] reg D Y X p t u
  let H : Matrix (Fin r) (Fin r) ℝ := fun i j => empiricalEntry A a .selection [Pi.single j 1,Pi.single i 1] reg D Y X p t x
  let h := y-x
  have seg (b : ℝ) (hb : b ∈ Icc 0 1) : IsMaxOn f univ (x+b • h) := by
    have eq : f y = f x := le_antisymm (mx (mem_univ y)) (my (mem_univ x))
    have hj := (empirical_probit_concave A a reg D Y X p t).ge_on_segment'
      (mem_univ x) (mem_univ y) (sub_nonneg.mpr hb.2) hb.1 (show (1-b)+b=1 by ring)
    change min (f x) (f y) ≤ f ((1-b) • x+b • y) at hj
    rw [eq,min_self,show (1-b) • x+b • y=x+b • h by dsimp [h]; module] at hj
    exact fun z _ => (mx (mem_univ z)).trans hj
  have zero (b : ℝ) (hb : b ∈ Icc 0 1) : g (x+b • h) = 0 := by
    funext i
    exact interior_block_score_zero A a .selection reg D Y X p t univ (x+b • h) (by simp)
      id id (by intros; rfl) (seg b hb) (Pi.single i 1)
  have chord : HasDerivAt (fun b : ℝ => x+b • h) h 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const h).const_add x)
  have hd : HasFDerivAt g (JointScore.matrixPathMap H) (x+(0:ℝ) • h) := by
    simpa only [zero_smul,add_zero] using sample_score_fderiv A a (fun _ : Fin r => Stage.selection)
      (fun i => [Pi.single i 1]) reg D Y t x X p.1 p.2
  have onSeg := (hd.comp_hasDerivAt 0 chord).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have other : HasDerivWithinAt (fun b : ℝ => g (x+b • h)) (0 : Vec r) (Icc 0 1) 0 :=
    (hasDerivWithinAt_const (x:=(0:ℝ)) (s:=Icc 0 1) (c:=(0:Vec r))).congr zero (zero _ (by norm_num))
  have uq : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) 0 := uniqueDiffOn_Icc_zero_one _ (by norm_num)
  have eq : JointScore.matrixPathMap H h = 0 := (onSeg.derivWithin uq).symm.trans (other.derivWithin uq)
  have null : H.mulVec h = 0 := by
    funext i
    simpa only [JointScore.matrixPathMap_apply,Matrix.mulVec,dotProduct] using congrFun eq i
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hn null)

theorem unrestricted_first_stage_unique {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P]
    {κ : Kernel Z W} [IsMarkovKernel κ] {q : ℕ} (s : Design μ P κ r q k) (e : Estimator s) :
    ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure Ω).toOuterMeasure), ∀ x,
      IsMaxOn (empiricalEntry (selectionDesign r q s.A) s.a .selection [] s.reg s.D s.Y s.X p ⟨0,by norm_num⟩) univ x ↔
        x = e.selection p := by
  let A := selectionDesign r q s.A
  let B := fun (i j : Fin r) => TwoStep.gaussianRow A s.a Stage.selection [Pi.single j 1,Pi.single i 1] s.reg
  have regular i j : CellRegular (B i j) := regular_likelihood_entries A s.a _ _ s.reg s.measurableReg s.support s.compactSupport s.inSupport
  have con := selection_consistent s e
  have uni : TendstoUniformly (fun p (_ : Interval) => e.selection p) (fun _ => s.π)
      (outerFilter atTop (fun _ : ℕ => (μ : Measure Ω).toOuterMeasure)) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp con ε hε] with p hp t
    simpa only [dist_comm] using hp
  let t : Interval := ⟨0,by norm_num⟩
  have mt := (fitted_matrix_converges (μ : Measure Ω) (P ⊗ₘ κ) s.X s.D s.Y s.sample B regular
    (fun _ => s.π) (fun _ => s.box₁ _ (interior_subset s.interior₁)) (fun p _ => e.selection p)
    (.of_forall fun p _ => s.box₁ _ (e.admissible p).1) uni).tendsto_at t
  have detcont : Continuous (Matrix.det : Matrix (Fin r) (Fin r) ℝ → ℝ) := continuous_id.matrix_det
  have detlim := detcont.continuousAt.tendsto.comp mt
  have hn := detlim.eventually_ne s.firstHessian
  filter_upwards [hn,unrestricted_first_stage s e] with p hp glob x
  exact ⟨fun hx => unique_at_nondegenerate_max A s.a s.reg s.D s.Y s.X p t (e.selection p) x glob hx hp,
    fun eq => eq ▸ glob⟩

end DRSelection.Selection
