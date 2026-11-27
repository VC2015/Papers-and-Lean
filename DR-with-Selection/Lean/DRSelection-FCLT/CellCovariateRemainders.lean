import CommonCellEquation
import ConditionalOperatorRemainder

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.JointScore DRSelection.Bootstrap
open DRSelection.FCLT.Brackets DRSelection.TwoStep DRSelection.ScoreIncrements DRSelection.Fit
open DRSelection.StochasticZ DRSelection.VectorIntervalGrid
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap
variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W] {d : ℕ}

theorem embeddedMatrixOp_neg {j k : ℕ} (H : Fin j → Fin k → C(Interval,ℝ)) :
    embeddedMatrixOp (-H) = -embeddedMatrixOp H := by
  unfold embeddedMatrixOp
  have h : (fun i j => embed ((-H) i j)) = -(fun i j => embed (H i j)) := rfl
  rw [h,matrixPathMap_neg]

private theorem conditional_linear_remainder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (L : E →L[ℝ] F) (X Y : ∀ n, Ω → V n → E)
    (close : ∀ δ > 0, VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real
      {v | δ < dist (X n o v) (Y n o v)})) : ∀ δ > 0, VanishesInOuterProbability (fun _ => μ)
      (fun n o => (Q n).real {v | δ < dist (L (X n o v)) (L (Y n o v))}) := by
  intro δ hδ κ hκ
  let C := ‖L‖+1
  have hp : 0<C := by dsimp [C]; positivity
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (close (δ/C) (div_pos hδ hp) κ hκ)
  intro n
  apply measureReal_mono (h₂:=measure_ne_top _ _)
  intro o bad
  change κ < (Q n).real {v | δ/C < dist (X n o v) (Y n o v)}
  change κ < (Q n).real {v | δ < dist (L (X n o v)) (L (Y n o v))} at bad
  apply bad.trans_le
  apply measureReal_mono (h₂:=measure_ne_top _ _)
  intro v hv
  apply (div_lt_iff₀ hp).mpr
  have hh : dist (L (X n o v)) (L (Y n o v)) ≤ ‖L‖*dist (X n o v) (Y n o v) := by
    simpa only [dist_eq_norm, ← L.map_sub] using L.le_opNorm (X n o v-Y n o v)
  exact hv.trans_le (hh.trans (by dsimp [C]; nlinarith [dist_nonneg (x:=X n o v) (y:=Y n o v)]))

/-- Both asymptotic linear representations use the same signed inverse of
the full population Jacobian. The multiplier approximation compares the
computed draw and the oracle draw on the same realization of its weights. -/
theorem cell_equation_remainders
    (μ : ProbabilityMeasure Ω) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X (μ : Measure Ω))
    (law : ∀ i, (μ : Measure Ω).map (X i) = P)
    (D : Set W) (Y : W → ℝ) (data : CellSample (μ : Measure Ω) P X D Y)
    (G : Fin d → OracleCoordinate d (Z × W) P)
    (c : Fin d → Fin 3 → (Fin d → ℝ) → Z → ℝ) (B : BlockCells d d d Z)
    (reg : ∀ i j, CellRegular (B i j)) (truth : Fin d → Path) (fit : ℕ → Ω → Fin d → Path)
    (box : ∀ t, InBox (values truth ⟨t⟩)) (ct : Continuous (fun t : Interval => values truth ⟨t⟩))
    (fitBox : ∀ n o t, InBox (values (fit n o) ⟨t⟩))
    (con : TendstoUniformly (fun (p : ℕ × Ω) (t : Interval) => values (fit p.1 p.2) ⟨t⟩)
      (fun t => values truth ⟨t⟩) (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)))
    (trueIndex : ∀ i, (G i).θ = fun t => values truth ⟨t⟩)
    (row : ∀ i (t : Interval) x, InBox x →
      marked ((G i).a x) ((G i).b x) (G i).D (G i).Y t.val = score D Y (c i) t x)
    (center : ∀ i t, (∫ v, (G i).eval t v ∂P) = 0)
    (root : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ (t : Interval) i, empiricalCell X D Y (c i) p t (values (fit p.1 p.2) ⟨t⟩) = 0)
    (jac : ∀ p (t : Interval) x, HasFDerivAt (fun y i => empiricalCell X D Y (c i) p t y)
      (matrixPathMap (fun i j => empiricalCell X D Y (B i j) p t x)) x)
    (H : Fin d → Fin d → C(Interval,ℝ))
    (hH : ∀ i j t, H i j t = population P D Y (B i j) t (values truth ⟨t⟩))
    (hn : ∀ t, (pathMatrix H t).det ≠ 0)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let L := embeddedMatrixOp (-(inversePathField H hn))
    (∀ δ > 0, Tendsto (fun n => (μ : Measure Ω) {o | δ ≤ dist (L (ordinaryPaths P G X n o))
      (Real.sqrt n • (fit n o-truth))}) atTop (𝓝 0)) ∧
    (∀ δ > 0, VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => (Q n).real {v |
      δ < dist (cellEquationDraw X D Y c B fit o (w n) v) (L (oracleStack G X o (w n) v))})) := by
  intro L
  obtain ⟨ν,_,marg⟩ := oracle_marginals_exist P G
  let K := inversePathField H hn
  let Kb := fun i j => embed (K i j)
  let A := sampleInverseField X D Y B fit
  let γ := (ν : Measure (Fin d → C(Interval,ℝ))).map (vectorEmbed d)
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_map (vectorEmbed_continuous d).measurable.aemeasurable
  have agree (i : Fin d) (t : Interval) : (G i).eval t = score D Y (c i) t (values truth ⟨t⟩) := by
    unfold OracleCoordinate.eval
    rw [trueIndex]
    exact row i t _ (box t)
  constructor
  · intro δ hδ
    let T := fun (n : ℕ) o => Real.sqrt n • (fit n o-truth)
    let M := embeddedMatrixOp K
    have rep := (fitted_cell_equation_fclt μ P X mX ind law D Y data G ν marg c B reg truth fit box
      (Eventually.of_forall (fun p => fitBox p.1 p.2)) con agree center root jac
      (fun i j => embed (H i j)) (fun i j t => hH i j t.val) M (matrixPathMap_inverse_left H hn)).1
    have hr := outer_norm_tails μ (fun n o => T n o + M (ordinaryPaths P G X n o)) rep hδ
    have hd (a b : Fin d → Path) : dist (-a) b = ‖b+a‖ := by rw [dist_comm,dist_eq_norm,sub_neg_eq_add]
    simpa only [L,embeddedMatrixOp_neg,ContinuousLinearMap.neg_apply,hd,T,M,K] using hr
  · let xf := fun (n : ℕ) (o : Ω) (_ : Fin d) (t : Interval) => values (fit n o) ⟨t⟩
    let bfit := fun n o (_ : Fin d) => fitBox n o
    let Zfit (n : ℕ) (o : Ω) := fittedStack G X o (xf n o) (bfit n o) (w n)
    let Zraw (n : ℕ) (o : Ω) := oracleStack G X o (w n)
    have index (i : Fin d) := index_outer_consistency (μ : Measure Ω)
      (fun (p : ℕ × Ω) t => values (fit p.1 p.2) ⟨t⟩) (fun t => values truth ⟨t⟩) con
    have weak := fitted_bootstrap_of_marginals (μ : Measure Ω) P X mX ind law G xf bfit
      (fun i => (trueIndex i).symm ▸ index i) Q w hw hi hN ν marg
    have scoreRem (δ : ℝ) (hδ : 0<δ) := fitted_joint_score_remainder (μ : Measure Ω) P X mX ind law
      G xf bfit (fun i => (trueIndex i).symm ▸ index i) Q w hw hi hN hδ
    have hA : VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => ‖-A n o - (-Kb)‖) := by
      simpa only [neg_sub_neg,norm_sub_rev] using
        (sampleInverseField_consistency μ P X D Y data B reg truth fit box ct fitBox con H hH hn).2
    have op : VanishesInOuterProbability (fun _ => (μ : Measure Ω))
        (fun n o => ‖matrixPathMap (-A n o) - matrixPathMap (-Kb)‖) := by
      intro ε hε
      have hp : (0:ℝ) < d+1 := by positivity
      apply squeeze_zero (fun _ => measureReal_nonneg) _ (hA (ε/(d+1)) (div_pos hε hp))
      intro n
      apply measureReal_mono (h₂:=measure_ne_top _ _)
      intro o bad
      apply (div_lt_iff₀ hp).mpr
      have bound := matrixPathMap_sub_bound (-A n o) (-Kb)
      change ε < ‖matrixPathMap (-A n o)-matrixPathMap (-Kb)‖ at bad
      linarith [norm_nonneg (-A n o - (-Kb))]
    have fixed := conditional_operator_remainder (μ : Measure Ω) Q γ Zfit
      (fun n o => (measurable_jointPathSum _ (w n) (hw n)).aemeasurable) weak
      (fun n o => matrixPathMap (-A n o)) (matrixPathMap (-Kb)) op
    have param := conditional_linear_remainder (μ : Measure Ω) Q (matrixPathMap (-Kb)) Zfit Zraw scoreRem
    have sum := conditional_remainder_add (fun _ => (μ : Measure Ω)) Q _ _ _ fixed param
    have coeff : L = matrixPathMap (-Kb) := rfl
    simpa only [coeff,cellEquationDraw_eq X D Y c B G fit fitBox row] using sum

end DRSelection.JointBootstrap
