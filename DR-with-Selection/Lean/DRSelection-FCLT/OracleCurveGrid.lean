import MultiplierThresholdPath
import OuterScoreEquicontinuity
open MeasureTheory ProbabilityTheory Set Filter Finset
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.FCLT.Chaining
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.OracleBootstrap

/-- Centered Gaussian weighted sum of bounded response paths, with the
realized observations kept fixed during the multiplier draw. -/
noncomputable def pathSum {V : Type*} {n : ℕ} (f : Fin n → Path) (w : Fin n → V → ℝ) (v : V) : Path :=
  ∑ i, (Real.sqrt n * (n:ℝ)⁻¹ * (w i v - (n:ℝ)⁻¹ * ∑ l, w l v)) • f i

theorem pathSum_increment {V : Type*} {n : ℕ} (f : Fin n → Path) (w : Fin n → V → ℝ) (v : V) (t : Time) :
    pathSum f w v t = Real.sqrt n * DRSelection.Inference.increment
      (fun i => w i v - (n:ℝ)⁻¹ * ∑ l, w l v) (fun i => f i t) := by
  simp only [pathSum,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,
    DRSelection.Inference.increment,←mul_assoc,mul_sum]

theorem pathSum_projection {V : Type*} {n : ℕ} (f : Fin n → Path) (w : Fin n → V → ℝ) (v : V) (t : Time) :
    pathSum f w v t = DRSelection.FCLT.Chaining.projection (fun i => f i t) w v := by
  rw [pathSum_increment,center_either_factor]
  simp only [DRSelection.Inference.increment,←mul_assoc,mul_sum,DRSelection.FCLT.Chaining.projection]
  apply sum_congr rfl
  intro i _
  have hs : Real.sqrt n*(n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    by_cases hn : n=0
    · simp [hn]
    · have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))).ne'
      field_simp
  simp only [loading,sampleMean,div_eq_mul_inv,←mul_sum,hs]
  ring

theorem measurable_pathSum {V : Type*} [MeasurableSpace V] {n : ℕ} (f : Fin n → Path)
    (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i)) : Measurable (pathSum f w) := by
  let F := fun z : Fin n → ℝ => ∑ i, (Real.sqrt n*(n:ℝ)⁻¹*(z i - (n:ℝ)⁻¹ * ∑ l, z l)) • f i
  have hc : Continuous F := by unfold F; fun_prop
  exact hc.measurable.comp (measurable_pi_lambda _ mw)

theorem finite_grid {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (G : S → Path) (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (m : ℕ) (L : Measure C(Interval,ℝ)) [IsProbabilityMeasure L]
    (lawGrid : ∃ hV : Matrix.PosSemidef (popCov P (fun j s => G s (node m j))),
      L.map (fun g j => g (node m j).val) = gridGaussianLaw hV.sqrt) :
    VanishesInOuterProbability (fun _ => μ) (fun n d =>
      lawGap (Q n) (readGrid (node m) ∘ pathSum (fun i : Fin n => G (W i.val d)) (w n))
        ((L.map embed).map (readGrid (node m)))) := by
  let ψ := fun (j : Fin (32^m+1)) (s : S) => G s (node m j)
  let f (n : ℕ) (d : O) := observed W ψ n d
  have mf (n : ℕ) (j : Fin (32^m+1)) (i : Fin n) : Measurable (fun d => f n d j i) := (mg _).comp (mw i.val)
  have fit : TendstoInMeasure μ (fun n d => meanSqError (f n d) (observed W ψ n d)) atTop 0 := by
    intro ε hε
    simp [f,meanSqError,avg_eq,not_le.mpr hε]
  obtain ⟨hV,hCLT⟩ := iid_fitted_grid_multiplier_limit μ P W ind same law ψ (fun _ => mg _) (fun _ => h2 _)
    f mf fit Q w hw hi hN
  obtain ⟨_,hlaw⟩ := lawGrid
  have hlaw' : (L.map embed).map (readGrid (node m)) = gridGaussianLaw hV.sqrt :=
    (Measure.map_map (readGrid_lipschitz _).continuous.measurable measurable_embed).trans hlaw
  have heq (n : ℕ) (d : O) : readGrid (node m) ∘ pathSum (fun i : Fin n => G (W i.val d)) (w n) =
      (fun v j => Real.sqrt n * DRSelection.Inference.increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v) (f n d j)) := by
    funext v j
    exact pathSum_increment _ _ _ _
  simp only [heq,hlaw']
  exact hCLT

end DRSelection.OracleBootstrap
