import IntervalGramLaw
import ScoreCurveGridLaw
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Variance
import Mathlib.Order.Interval.Set.ProjIcc

/-! Centering places each score in the subspace of mean-zero square-integrable
functions. The Hilbert distance between two centered scores is the standard
deviation of their difference, so a raw second-moment bound supplies the
increment estimate for a continuous Gaussian process. -/

open MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.CountableGaussian DRSelection.Inference
open scoped Topology RealInnerProductSpace

noncomputable section
namespace DRSelection.ScoreLimit
variable {W : Type*} [MeasurableSpace W]
variable (P : Measure W) [IsProbabilityMeasure P]

noncomputable def centeredFeature (f : W → ℝ) (hf : MemLp f 2 P) : Lp ℝ 2 P :=
  (hf.sub (memLp_const _)).toLp (fun z => f z - ∫ u, f u ∂P)

private theorem center_ae (f : W → ℝ) (hf : MemLp f 2 P) :
    (centeredFeature P f hf : W → ℝ) =ᵐ[P] (fun z => f z - ∫ u, f u ∂P) :=
  (hf.sub (memLp_const _)).coeFn_toLp

private theorem center_integral_inner (f g : W → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner (centeredFeature P f hf) (centeredFeature P g hg) =
      ∫ z, (f z - ∫ u, f u ∂P) * (g z - ∫ u, g u ∂P) ∂P := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [center_ae P f hf, center_ae P g hg] with z h₁ h₂
  change centeredFeature P g hg z * centeredFeature P f hf z = _
  rw [h₁,h₂,mul_comm]

/-- Centering can only decrease the raw second moment of a score increment. -/
theorem centered_feature_increment (f g : W → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖centeredFeature P f hf - centeredFeature P g hg‖ ^ 2 ≤ ∫ z, (f z - g z)^2 ∂P := by
  have d : MemLp (fun z => f z - g z) 2 P := hf.sub hg
  have id : ‖centeredFeature P f hf - centeredFeature P g hg‖ ^ 2 = variance (fun z => f z-g z) P := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
        variance_eq_integral d.aestronglyMeasurable.aemeasurable,
        integral_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (centeredFeature P f hf) (centeredFeature P g hg),
      center_ae P f hf, center_ae P g hg] with z h h₁ h₂
    rw [h]
    change (centeredFeature P f hf z - centeredFeature P g hg z) *
      (centeredFeature P f hf z - centeredFeature P g hg z) = _
    rw [h₁,h₂]
    ring
  exact id.le.trans (variance_le_expectation_sq d.aestronglyMeasurable)

private noncomputable def centeredCurveTargetLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] centeredCurveTargetLocalInstance0
private noncomputable def centeredCurveTargetLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] centeredCurveTargetLocalInstance1

private theorem centered_curve_gram (S : Interval → W → ℝ) (hLp : ∀ t, MemLp (S t) 2 P)
    (C : ℝ) (inc : ∀ s t : Interval, (∫ z, (S s z - S t z)^2 ∂P) ≤ C*|s.val-t.val|) :
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      ∀ (k : ℕ) (t : Fin k → Interval), (ν : Measure C(Interval,ℝ)).map (fun u j => u (t j)) =
        gridGaussianLaw (featureGram (fun j => centeredFeature P (S (t j)) (hLp (t j)))).property.sqrt := by
  let v (x : Interval) := centeredFeature P (S x) (hLp x)
  let f (x : ℝ) := v (projIcc (0:ℝ) 1 zero_le_one x)
  have agree (t : Interval) : f t.val = v t := by
    dsimp only [f]
    rw [projIcc_of_mem _ t.property]
  have hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f s - f t‖^2 ≤ C*|s-t| := by
    intro s hs t ht
    let s' : Interval := ⟨s,hs⟩
    let t' : Interval := ⟨t,ht⟩
    change ‖f s'.val - f t'.val‖^2 ≤ _
    rw [agree, agree]
    exact (centered_feature_increment P _ _ (hLp s') (hLp t')).trans (inc s' t')
  obtain ⟨F,hF,hP,hT,hgrid⟩ := interval_gram_law f C hr
  let ν : ProbabilityMeasure C(Interval,ℝ) := ⟨draws.map F,hP⟩
  refine ⟨ν,hT,?_⟩
  intro k t
  let ev (u : C(Interval,ℝ)) := fun j => u (t j)
  have hm : Measurable ev := measurable_pi_lambda _ fun j =>
    (continuous_eval_const (F := C(Interval,ℝ)) (t j)).measurable
  have map := AEMeasurable.map_map_of_aemeasurable (g := ev) (f := F) hm.aemeasurable hF
  have eq : (fun j => f (t j).val) = fun j => v (t j) := funext fun j => agree (t j)
  exact map.trans ((hgrid k t).trans (congrArg (fun x => gridGaussianLaw (featureGram x).property.sqrt) eq))

private theorem centered_feature_law (S : Interval → W → ℝ) (hS : ∀ t, Measurable (S t))
    (hLp : ∀ t, MemLp (S t) 2 P) {k : ℕ} (t : Fin k → Interval) :
    gridGaussianLaw (featureGram (fun j => centeredFeature P (S (t j)) (hLp (t j)))).property.sqrt =
      (centeredGridLaw P S hS hLp t : Measure _) := by
  let V := featureGram (fun j => centeredFeature P (S (t j)) (hLp (t j)))
  have eq : V.val = GridConsistency.popCov P (fun j => S (t j)) := by
    funext j l
    change inner (centeredFeature P _ (hLp (t j))) (centeredFeature P _ (hLp (t l))) = _
    exact (center_integral_inner P _ _ (hLp (t j)) (hLp (t l))).trans
      (integral_centered_product P _ _ (hLp (t j)) (hLp (t l)))
  have hV : Matrix.PosSemidef (GridConsistency.popCov P (fun j => S (t j))) := eq ▸ V.property
  have heq : V = ⟨_,hV⟩ := Subtype.ext eq
  change gridGaussianLaw V.property.sqrt = _
  rw [heq]
  exact (centeredGridLaw_eq P S hS hLp t hV).symm

/-- The centered score has a tight Gaussian law on continuous paths. At every
finite list of thresholds its joint law agrees with the square-integrable
iid grid limit, including when the covariance matrix is singular. -/
theorem centered_curve_target (S : Interval → W → ℝ) (hS : ∀ t, Measurable (S t))
    (hLp : ∀ t, MemLp (S t) 2 P) (C : ℝ)
    (inc : ∀ s t : Interval, (∫ z, (S s z-S t z)^2 ∂P) ≤ C*|s.val-t.val|) :
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      ∀ (k : ℕ) (t : Fin k → Interval), (ν : Measure C(Interval,ℝ)).map (fun u j => u (t j)) =
        (centeredGridLaw P S hS hLp t : Measure _) := by
  obtain ⟨ν, ht, hgrid⟩ := centered_curve_gram P S hLp C inc
  exact ⟨ν, ht, fun k t => (hgrid k t).trans (centered_feature_law P S hS hLp t)⟩

end DRSelection.ScoreLimit
