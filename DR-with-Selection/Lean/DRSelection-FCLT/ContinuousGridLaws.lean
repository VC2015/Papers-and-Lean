import GaussianTargetLaw
import FiniteGridGaussianLimit
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A continuous target path is determined at arbitrary thresholds by its
laws on the nested grids. Continuity of the feature map gives convergence of
the Gram covariances. Their positive semidefinite square roots can be
applied to the same finite vector of independent normals, including when
the covariance is singular. -/

open MeasureTheory ProbabilityTheory Filter Set Matrix DRSelection.Inference
open scoped NNReal Topology RealInnerProductSpace

noncomputable section
namespace DRSelection.GaussianDyadic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The score feature vectors determine the covariance at each pair of
thresholds through their Hilbert inner product. -/
noncomputable def featureGram {k : ℕ} (v : Fin k → H) : GridPSD k :=
  ⟨fun i j => ⟪v i,v j⟫,by
    constructor
    · ext i j
      simp [Matrix.conjTranspose_apply,real_inner_comm]
    · intro a
      have hn : 0 ≤ ⟪∑ i, a i • v i,∑ i, a i • v i⟫ := real_inner_self_nonneg
      simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right] at hn
      simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm,real_inner_comm] using hn⟩

theorem gridNode_tendsto (t : Interval) :
    Tendsto (fun m => gridNode m (index m t) (index_le m t)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun m : ℕ => (1/32:ℝ)^m) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  intro m
  have hN : 0 < (32:ℝ)^m := by positivity
  have lo : (index m t : ℝ) ≤ (32:ℝ)^m*t.val := Nat.floor_le (mul_nonneg hN.le t.property.1)
  have hi : (32:ℝ)^m*t.val < (index m t : ℝ)+1 := Nat.lt_floor_add_one _
  change |(index m t : ℝ)/(32:ℝ)^m - t.val| ≤ _
  change |(index m t : ℝ)/(32:ℝ)^m - t.val| ≤ (1/32:ℝ)^m
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hN).mpr (by linarith))),one_div,inv_pow]
  rw [← one_div,neg_sub,sub_le_iff_le_add, ← add_div,le_div_iff₀ hN]
  linarith

private theorem law_tendsto {W G : Type*} [MeasurableSpace W] [MetricSpace G]
    [MeasurableSpace G] [BorelSpace G] (Q : Measure W) [IsProbabilityMeasure Q]
    (X : ℕ → W → G) (Y : W → G) (hX : ∀ m, AEMeasurable (X m) Q) (hY : AEMeasurable Y Q)
    (conv : ∀ w, Tendsto (fun m => X m w) atTop (𝓝 (Y w))) :
    Tendsto (β := ProbabilityMeasure G) (fun m => (⟨Q.map (X m), isProbabilityMeasure_map (hX m)⟩ : ProbabilityMeasure G))
      atTop (@nhds (ProbabilityMeasure G) inferInstance ⟨Q.map Y,isProbabilityMeasure_map hY⟩) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  change Tendsto (fun m => ∫ y, g y ∂(Q.map (X m))) atTop (𝓝 (∫ y, g y ∂(Q.map Y)))
  simp_rw [integral_map (hX _) g.continuous.aestronglyMeasurable,
    integral_map hY g.continuous.aestronglyMeasurable]
  exact tendsto_integral_filter_of_norm_le_const
    (.of_forall fun m => (g.continuous.measurable.comp_aemeasurable (hX m)).aestronglyMeasurable)
    ⟨‖g‖,.of_forall fun m => ae_of_all _ (fun w => g.norm_coe_le_norm _)⟩
    (ae_of_all _ (fun w => (g.continuous.tendsto _).comp (conv w)))

private theorem gram_limit {k : ℕ} (a : ℕ → Fin k → H) (b : Fin k → H)
    (conv : ∀ i, Tendsto (fun m => a m i) atTop (𝓝 (b i))) :
    Tendsto (fun m => featureGram (a m)) atTop (𝓝 (featureGram b)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun m => ⟪a m i,a m j⟫) atTop (𝓝 ⟪b i,b j⟫)
  exact (conv i).inner (conv j)

private noncomputable def continuousGridLawsLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] continuousGridLawsLocalInstance0
private noncomputable def continuousGridLawsLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] continuousGridLawsLocalInstance1

/-- Continuous coordinates with a common Gaussian grid law retain their full
joint Gram covariance at possibly different off-grid evaluation points. -/
theorem off_grid_coordinate_law {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (Q : Measure Ω) [IsProbabilityMeasure Q] (F : Fin k → Ω → C(Interval,ℝ)) (hF : ∀ j, AEMeasurable (F j) Q)
    (f : Fin k → Interval → H) (hf : ∀ j, Continuous (f j))
    (onGrid : ∀ m (a : Fin k → Fin (32^m+1)),
      Q.map (fun w j => F j w (gridNode m (a j).val (by have := (a j).isLt; omega))) =
        gridGaussianLaw (featureGram (fun j => f j (gridNode m (a j).val (by have := (a j).isLt; omega)))).property.sqrt)
    (t : Fin k → Interval) :
    Q.map (fun w j => F j w (t j)) = gridGaussianLaw (featureGram (fun j => f j (t j))).property.sqrt := by
  let a (m : ℕ) (j : Fin k) : Fin (32^m+1) := ⟨index m (t j),Nat.lt_succ_of_le (index_le m (t j))⟩
  let u (m : ℕ) (j : Fin k) := gridNode m (index m (t j)) (index_le m (t j))
  let v m := featureGram (fun j => f j (u m j))
  let V := featureGram (fun j => f j (t j))
  have hm (s : Fin k → Interval) : AEMeasurable (fun w j => F j w (s j)) Q :=
    aemeasurable_pi_lambda _ (fun j => (continuous_eval_const (F := C(Interval,ℝ)) (s j)).measurable.comp_aemeasurable (hF j))
  have pathLim := law_tendsto Q (fun m w j => F j w (u m j)) (fun w j => F j w (t j))
    (fun m => hm _) (hm _) (fun w => tendsto_pi_nhds.mpr (fun j =>
      ((F j w).continuous.tendsto _).comp (gridNode_tendsto (t j))))
  have roots : Tendsto (fun m => (v m).property.sqrt) atTop (𝓝 V.property.sqrt) :=
    (continuous_psd_sqrt.tendsto V).comp (gram_limit _ _ (fun j => ((hf j).tendsto _).comp (gridNode_tendsto (t j))))
  let N := Measure.pi (fun _ : Fin k => gaussianReal 0 1)
  have gaussLim := law_tendsto N (fun m => gridTransform (v m).property.sqrt) (gridTransform V.property.sqrt)
    (fun m => (gridTransform_measurable _).aemeasurable) (gridTransform_measurable _).aemeasurable (fun w => by
      apply tendsto_pi_nhds.mpr
      intro j
      exact tendsto_finset_sum _ (fun i _ => ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp roots j)) i).mul_const _))
  have same (m : ℕ) : (⟨Q.map (fun w j => F j w (u m j)), isProbabilityMeasure_map (hm _)⟩ : ProbabilityMeasure _) =
      ⟨N.map (gridTransform (v m).property.sqrt),isProbabilityMeasure_map (gridTransform_measurable _).aemeasurable⟩ :=
    ProbabilityMeasure.toMeasure_injective (onGrid m (a m))
  simp_rw [same] at pathLim
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique pathLim gaussLim)

/-- Given the Gaussian finite-vector laws on a common base-32 grid, the
reconstructed continuous process has the canonical joint Gaussian law at
every finite sequence of thresholds, with the specified Gram covariance. -/
theorem off_grid_gaussian_law {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (Q : Measure Ω) [IsProbabilityMeasure Q] (F : Ω → C(Interval,ℝ)) (hF : AEMeasurable F Q)
    (f : Interval → H) (hf : Continuous f)
    (onGrid : ∀ m (a : Fin k → Fin (32^m+1)),
      Q.map (fun w j => F w (gridNode m (a j).val (by have := (a j).isLt; omega))) =
        gridGaussianLaw (featureGram (fun j => f (gridNode m (a j).val (by have := (a j).isLt; omega)))).property.sqrt)
    (t : Fin k → Interval) :
    Q.map (fun w j => F w (t j)) = gridGaussianLaw (featureGram (fun j => f (t j))).property.sqrt :=
  off_grid_coordinate_law Q (fun _ => F) (fun _ => hF) (fun _ => f) (fun _ => hf) onGrid t

end DRSelection.GaussianDyadic
