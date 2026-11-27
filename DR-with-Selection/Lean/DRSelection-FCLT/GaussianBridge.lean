import GaussianIdentification
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint probability for a pair constructed from independent standard normals. -/
open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace DRSelection.Gaussian

/-- Joint probability that the first coordinate falls below a cutoff and the
second coordinate falls below an observed function of the first. -/
private theorem probability_under_graph {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ℝ → ℝ) (mh : Measurable h) (c : ℝ) :
    (μ.prod ν).real {p : ℝ × ℝ | p.1 ≤ c ∧ p.2 ≤ h p.1} =
    ∫ v in Iic c, ν.real (Iic (h v)) ∂μ := by
  let E := {p : ℝ × ℝ | p.1 ≤ c ∧ p.2 ≤ h p.1}
  have me : MeasurableSet E :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd (mh.comp measurable_fst))
  change (μ.prod ν).real E = _
  rw [← integral_indicator_one me]
  have hi : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod ν) :=
    (integrable_const (μ := μ.prod ν) (1 : ℝ)).indicator me
  rw [integral_prod _ hi]
  rw [← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  by_cases hv : v ≤ c
  · rw [indicator_of_mem (show v ∈ Iic c from hv)]
    rw [← integral_indicator_one measurableSet_Iic]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    by_cases hu : u ≤ h v
    · simp [E, Set.indicator, hv, hu]
    · simp [E, Set.indicator, hv, hu]
  · rw [indicator_of_not_mem (show v ∉ Iic c from hv)]
    simp [E, Set.indicator, hv]

/-- The conditional-normal integral is the actual lower-orthant probability
of the pair (rV + √(1−r²)U, V), for independent standard normals V, U. -/
theorem phi2_eq_lowerOrthant (m c r : ℝ) (hr : |r| < 1) :
    Phi2 m c r =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | r*p.1 + Real.sqrt (1-r^2)*p.2 ≤ m ∧ p.1 ≤ c} := by
  let s := Real.sqrt (1-r^2)
  have hs : 0 < s := by
    apply Real.sqrt_pos.mpr
    obtain ⟨hl,hu⟩ := abs_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+r by linarith)]
  let h := fun v : ℝ => m/s + (-r/s)*v
  have mh : Measurable h := (continuous_const.add (continuous_const.mul continuous_id)).measurable
  have set_eq : {p : ℝ × ℝ | r*p.1 + Real.sqrt (1-r^2)*p.2 ≤ m ∧ p.1 ≤ c} =
      {p : ℝ × ℝ | p.1 ≤ c ∧ p.2 ≤ h p.1} := by
    ext p
    change (r*p.1+s*p.2 ≤ m ∧ p.1 ≤ c) ↔ (p.1 ≤ c ∧ p.2 ≤ h p.1)
    have arg : h p.1 = (m-r*p.1)/s := by
      dsimp [h]; ring
    rw [arg, le_div_iff₀ hs]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> first | assumption | linarith [mul_comm s p.2]
  rw [set_eq, probability_under_graph h mh c]
  unfold Phi2
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  change Phi (h v) = (gaussianReal 0 1).real (Iic (h v))
  exact phi_eq_gaussian_probability _

/-- Identification from two actual selection probabilities under the
independent-standard-normal construction of the bivariate Gaussian pair. -/
theorem identifyLowerOrthant {m r M R c d : ℝ}
    (hr : |r| < 1) (hR : |R| < 1) (cuts : c < d)
    (same : ∀ t ∈ ({c,d} : Set ℝ),
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | r*p.1 + Real.sqrt (1-r^2)*p.2 ≤ m ∧ p.1 ≤ t} =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | R*p.1 + Real.sqrt (1-R^2)*p.2 ≤ M ∧ p.1 ≤ t}) :
    m = M ∧ r = R := by
  apply identify hr hR cuts
  · simpa only [phi2_eq_lowerOrthant m c r hr, phi2_eq_lowerOrthant M c R hR] using
      same c (by simp)
  · simpa only [phi2_eq_lowerOrthant m d r hr, phi2_eq_lowerOrthant M d R hR] using
      same d (by simp)

def lowerOrthant (m c r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ c ∧ r*p.1 + Real.sqrt (1-r^2)*p.2 ≤ m}

theorem phi2_eq_product_probability (m c r : ℝ) (hr : |r| < 1) :
    Phi2 m c r = ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (lowerOrthant m c r) := by
  rw [phi2_eq_lowerOrthant m c r hr]
  congr 1
  ext p
  exact and_comm

end DRSelection.Gaussian
#print axioms DRSelection.Gaussian.phi2_eq_lowerOrthant
#print axioms DRSelection.Gaussian.identifyLowerOrthant
