import GaussianChartRoots
import LikelihoodMatrix
import SegmentJacobian

open Filter MeasureTheory ProbabilityTheory Set Metric
open DRSelection.Fit DRSelection.Model DRSelection.ScoreIncrements DRSelection.StochasticZ
open DRSelection.FCLT.BracketULLN
open scoped Topology BigOperators ENNReal
noncomputable section
namespace DRSelection.FiniteThreshold
variable {d m b k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

/-- Different rows may use different fixed outcome cutoffs and different
designs on the common stacked coefficient vector. -/
noncomputable def row {D : Set W} {Y : W → ℝ} (A : Fin m → Fin 3 → Fin k → Fin d → ℝ)
    (a : Fin m → Fin 3 → Fin k → ℝ) (s : Fin m → Stage) (dirs : Fin m → List (Vec d))
    (reg : Z → Vec k) (y : Fin m → ℝ) (θ : Vec d) (i : Fin m) : Z × W → ℝ :=
  observedEntry (A i) (a i) (s i) (dirs i) reg D Y (y i) θ

theorem row_measurable (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin m → Fin 3 → Fin k → Fin d → ℝ) (a : Fin m → Fin 3 → Fin k → ℝ)
    (s : Fin m → Stage) (dirs : Fin m → List (Vec d)) (reg : Z → Vec k) (mr : Measurable reg)
    (y : Fin m → ℝ) (θ : Vec d) (i : Fin m) : Measurable (row (D:=D) (Y:=Y) A a s dirs reg y θ i) := by
  unfold row observedEntry
  apply measurable_score hD hY
  intro j u
  exact ((smooth_likelihoodEntry (A i) (a i) (s i) (dirs i) j).continuous.comp
    (continuous_const.prodMk continuous_id)).measurable.comp mr

theorem row_memLp (P : Measure (Z × W)) [IsProbabilityMeasure P] (D : Set W) (hD : MeasurableSet D)
    (Y : W → ℝ) (hY : Measurable Y) (A : Fin m → Fin 3 → Fin k → Fin d → ℝ)
    (a : Fin m → Fin 3 → Fin k → ℝ) (s : Fin m → Stage) (dirs : Fin m → List (Vec d))
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (y : Fin m → ℝ) (θ : Vec d) (box : InBox θ) (i : Fin m) :
    MemLp (row (D:=D) (Y:=Y) A a s dirs reg y θ i) 2 P := by
  classical
  let rc := regular_likelihood_entries (A i) (a i) (s i) (dirs i) reg mr S hS supp
  apply MemLp.of_bound (row_measurable D hD Y hY A a s dirs reg mr y θ i).aestronglyMeasurable rc.B
  apply ae_of_all
  intro w
  unfold row observedEntry score
  split_ifs <;> exact rc.bounded _ θ box w.1

/-- For finite thresholds the indicator in each observation is fixed.
Consequently the empirical derivative along the whole fitted segment is
controlled by its finite-dimensional strong law at the truth. -/
theorem finite_segment_error (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (c : Fin m → Fin b → Fin 3 → Vec d → Z → ℝ) (hc : ∀ i j, CellRegular (c i j))
    (y : Fin m → ℝ) (θ : Vec d) (bx : InBox θ) (fit : ℕ × O → Vec d)
    (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ)) :
    let B := fun p x i j => average X (score D Y (c i j) (y i) x) p.1 p.2
    let H := fun i j => ∫ w, score D Y (c i j) (y i) θ w ∂P
    ∃ e : ℕ × O → ℝ, (∀ p, 0 ≤ e p) ∧ Tendsto e (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 0) ∧
      ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), ∀ x ∈ segment ℝ θ (fit p), ∀ i j, |B p x i j-H i j| ≤ e p := by
  classical
  intro B H
  let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
  let T := Vec d × Fin m × Fin b
  let f (p : ℕ × O) (v : T) := |B p v.1 v.2.1 v.2.2-H v.2.1 v.2.2|
  have Piid (i : ℕ) : IdentDistrib (X i) (X 0) μ μ := ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩
  have P0 : IdentDistrib (X 0) id μ P := ⟨(mx 0).aemeasurable,aemeasurable_id,by simp [law]⟩
  have slln (i : Fin m) (j : Fin b) : Tendsto (fun p => B p θ i j) l (𝓝 (H i j)) := by
    let g := score D Y (c i j) (y i) θ
    have mg : Measurable g := Measurable.ite (hD.preimage measurable_snd)
      (Measurable.ite (measurableSet_le (hY.comp measurable_snd) measurable_const)
        (((hc i j).measurable 0 θ bx).comp measurable_fst) (((hc i j).measurable 1 θ bx).comp measurable_fst))
      (((hc i j).measurable 2 θ bx).comp measurable_fst)
    have meas (n) : AEStronglyMeasurable (average X g n) μ := by
      unfold DRSelection.FCLT.BracketULLN.average
      exact (((Finset.range n).aemeasurable_sum (fun k _ => (mg.comp (mx k)).aemeasurable)).div_const _).aestronglyMeasurable
    have tend := tendstoInMeasure_of_tendsto_ae meas (endpoint_slln μ P X (fun _ _ h => ind.indepFun h)
      Piid P0 g mg (cell_integrable P D hD Y hY _ (hc i j) (y i) θ bx))
    rw [tendsto_outer_iff]
    intro ε he δ hd
    exact (tend ε he).eventually_le_const (ENNReal.coe_pos.mpr hd)
  have cv : Convex ℝ (univ.pi fun _ : Fin d => Icc (0:ℝ) 1) := convex_pi (fun _ _ => convex_Icc _ _)
  have control (i : Fin m) (j : Fin b) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ p in l, ∀ x ∈ segment ℝ θ (fit p), |B p x i j - H i j| < ε := by
    let C := (hc i j).L
    have hC : 0 ≤ C := (hc i j).hL
    have δ : 0 < ε / (2*(C+1)) := div_pos he (by linarith)
    filter_upwards [fbox,Metric.tendsto_nhds.mp con _ δ,Metric.tendsto_nhds.mp (slln i j) (ε/2) (half_pos he)]
      with p pb pc ps x hx
    have xBox : InBox x := fun l => cv.segment_subset (fun j _ => bx j) (fun j _ => pb j) hx l (mem_univ _)
    have sep : dist x θ ≤ dist (fit p) θ := by
      apply (convex_closedBall θ (dist (fit p) θ)).segment_subset (mem_closedBall_self dist_nonneg) ?_ hx
      exact mem_closedBall.mpr le_rfl
    have bnd (l : ℕ) := (fixed_cell_lipschitz D Y (c i j) (hc i j) (y i) x θ xBox bx (X l p.2)).trans
      (mul_le_mul_of_nonneg_left sep hC)
    have avg : |B p x i j - B p θ i j| ≤ C*dist (fit p) θ := by
      by_cases hn : p.1 = 0
      · simp [B,DRSelection.FCLT.BracketULLN.average,hn,mul_nonneg hC dist_nonneg]
      · change |(∑ l ∈ Finset.range p.1, _)/_ - (∑ l ∈ Finset.range p.1, _)/_| ≤ _
        rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg p.1 : (0:ℝ) ≤ p.1)]
        apply (div_le_iff₀ (show 0 < (p.1:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact (Finset.sum_le_sum (s:=Finset.range p.1) (fun l _ => bnd l)).trans_eq (by simp [C,mul_comm])
    apply (abs_sub_le _ (B p θ i j) _).trans_lt
    have close := (lt_div_iff₀ (by linarith : 0 < 2*(C+1))).mp pc
    change |B p θ i j-H i j| < ε/2 at ps
    nlinarith [dist_nonneg (x:=fit p) (y:=θ)]
  obtain ⟨e,h0,lim,eb⟩ := exists_vanishing_envelope l (fun p (v : T) => v.1 ∈ segment ℝ θ (fit p)) f (by
    intro ε he
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => control i j ε he))] with p hp v hv
    exact hp v.2.1 v.2.2 v.1 hv)
  refine ⟨e,h0,lim,?_⟩
  filter_upwards [eb] with p hp x hx i j
  exact hp (x,i,j) hx

end DRSelection.FiniteThreshold
