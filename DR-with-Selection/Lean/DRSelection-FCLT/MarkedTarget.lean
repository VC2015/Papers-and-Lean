import MarkedHilbert
import MarkedThresholdGridCLT
import IntervalGramLaw

open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.Empirical DRSelection.CountableGaussian DRSelection.CLT
open scoped Topology RealInnerProductSpace
noncomputable section
namespace DRSelection.MarkedLimit
variable {S : Type*} [MeasurableSpace S]

private noncomputable def markedTargetLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] markedTargetLocalInstance0
private noncomputable def markedTargetLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] markedTargetLocalInstance1

private noncomputable def markedFeature (μ : Measure S) [IsProbabilityMeasure μ] (Y mark : S → ℝ)
    (hy : Measurable Y) (hm : Measurable mark) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, |mark z| ≤ M) (t : ℝ) : Lp ℝ 2 μ :=
  centeredLp μ (Y ⁻¹' Iic t) mark (cell_memLp μ _ (hy measurableSet_Iic) mark hm hM hb)

private theorem feature_row_cov (μ : Measure S) [IsProbabilityMeasure μ] (Y mark : S → ℝ)
    (hy : Measurable Y) (hm : Measurable mark) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, |mark z| ≤ M) {k : ℕ} (t : Fin k → ℝ) :
    featureGram (markedFeature μ Y mark hy hm hM hb ∘ t) =
      (⟨_,gridMoment_psd _ (markedRow_L2 μ Y mark hy hm hM hb t)⟩ : GridPSD k) := by
  apply Subtype.ext
  funext j l
  change inner (markedFeature μ Y mark hy hm hM hb (t j)) (markedFeature μ Y mark hy hm hM hb (t l)) =
    ∫ x : Fin k → ℝ, x j*x l ∂μ.map (markedRow μ Y mark t)
  rw [integral_map (measurable_markedRow μ Y mark hy hm t).aemeasurable
    ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable]
  exact cell_inner μ mark _ _

private theorem feature_row_law (μ : Measure S) [IsProbabilityMeasure μ] (Y mark : S → ℝ)
    (hy : Measurable Y) (hm : Measurable mark) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, |mark z| ≤ M) {k : ℕ} (t : Fin k → ℝ) :
    gridGaussianLaw (featureGram (markedFeature μ Y mark hy hm hM hb ∘ t)).property.sqrt =
      (markedGridGaussian μ Y mark hy hm hM hb t : Measure (Fin k → ℝ)) :=
  by
    unfold markedGridGaussian populationGaussian
    change gridGaussianLaw _ = gridGaussianLaw (gridMoment_psd _ (markedRow_L2 μ Y mark hy hm hM hb t)).sqrt
    rw [feature_row_cov μ Y mark hy hm hM hb t]

private theorem map_evaluation (F : (ℕ → ℝ) → C(Interval,ℝ)) (hF : AEMeasurable F draws)
    {k : ℕ} (t : Fin k → Interval) :
    (draws.map F).map (fun u j => u (t j)) = draws.map (fun w j => F w (t j)) := by
  let ev : C(Interval,ℝ) → Fin k → ℝ := fun u j => u (t j)
  have hm : Measurable ev :=
    measurable_pi_lambda _ fun j => (continuous_eval_const (F := C(Interval,ℝ)) (t j)).measurable
  exact AEMeasurable.map_map_of_aemeasurable (g := ev) (f := F) hm.aemeasurable hF

/-- On the unit threshold interval the marked empirical law has an actual
tight Gaussian target. Its finite marginals are those of the iid grid CLT. -/
theorem marked_target (μ : Measure S) [IsProbabilityMeasure μ] (Y mark : S → ℝ)
    (hy : Measurable Y) (hm : Measurable mark) {M L : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, |mark z| ≤ M)
    (strip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ.real (Y ⁻¹' Ioc a b) ≤ L*(b-a)) :
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet { (ν : Measure C(Interval,ℝ)) } ∧
      ∀ (k : ℕ) (t : Fin k → Interval),
        (ν : Measure C(Interval,ℝ)).map (fun u j => u (t j)) =
          (markedGridGaussian μ Y mark hy hm hM hb (fun j => (t j : ℝ)) : Measure _) := by
  let f := markedFeature μ Y mark hy hm hM hb
  have hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f s - f t‖^2 ≤ (M^2*L)*|s-t| :=
    marked_curve_bound μ Y mark hy hm hM hb strip
  obtain ⟨F,hF,hp,ht,hg⟩ := interval_gram_law f (M^2*L) hr
  let ν : ProbabilityMeasure C(Interval,ℝ) := ⟨draws.map F,hp⟩
  refine ⟨ν,ht,?_⟩
  intro k t
  exact (map_evaluation F hF t).trans ((hg k t).trans (feature_row_law μ Y mark hy hm hM hb (fun j => (t j : ℝ))))

end DRSelection.MarkedLimit
