import SignMaximal
import ProjectionControl

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal
noncomputable section
namespace DRSelection.Inference

/-- A Rademacher projection obeys the same edge estimate used in the
Gaussian chain, even when all its loadings vanish. -/
theorem rademacher_edge_tail {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {n : ℕ} (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hS : ∀ i, Q.map (w i) = signLaw) (b : Fin n → ℝ) (σ u : ℝ) (hσ : 0 < σ)
    (hv : (∑ i, b i^2) ≤ σ^2) :
    Q.real {ω | σ*u < |∑ i, b i * w i ω|} ≤ 2 * Real.exp (1/2-u) := by
  let H := fun c : Fin n → ℝ => {ω | σ*u ≤ ∑ i, c i * w i ω}
  have hup (c : Fin n → ℝ) (hc : (∑ i, c i^2) ≤ σ^2) : Q.real (H c) ≤ Real.exp (1/2-u) := by
    have hI := hi.comp (fun i x => c i*x) (fun i => measurable_const.mul measurable_id)
    have mg := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hI
      (fun i _ => sign_subgaussian Q (w i) (hw i) (hS i) (c i))
    have h := measure_ge_le_exp_mul_mgf (σ*u) (inv_nonneg.mpr hσ.le) (mg.integrable_exp_mul σ⁻¹)
    apply (h.trans (mul_le_mul_of_nonneg_left (mg.mgf_le σ⁻¹) (Real.exp_pos _).le)).trans
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [NNReal.coe_sum, NNReal.coe_mk]
    have h1 : σ⁻¹*σ = 1 := inv_mul_cancel₀ hσ.ne'
    have h2 : σ^2*σ⁻¹^2 = 1 := by rw [←mul_pow,mul_comm σ,h1,one_pow]
    have hp := mul_le_mul_of_nonneg_right hc (sq_nonneg σ⁻¹)
    rw [h2] at hp
    rw [neg_mul,←mul_assoc,h1,one_mul]
    linarith
  have hn := hup (-b) (by simpa only [Pi.neg_apply,neg_sq] using hv)
  have hs : {ω | σ*u < |∑ i, b i * w i ω|} ⊆ H b ∪ H (-b) := by
    intro ω h
    change σ*u < |∑ i, b i * w i ω| at h
    rcases lt_abs.mp h with h|h
    · exact Or.inl h.le
    · right
      change σ*u ≤ ∑ i, (-b) i * w i ω
      simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
      linarith
  exact ((measureReal_mono (μ := Q) hs).trans (measureReal_union_le _ _)).trans
    ((add_le_add (hup b hv) hn).trans (le_of_eq (by ring)))

end DRSelection.Inference

namespace DRSelection.FCLT.Chaining
open DRSelection.Inference

/-- The symmetrized empirical process uses the uncentered observed score
values with the ordinary square-root sample normalization. -/
noncomputable def rawProjection {Ω : Type*} {N : ℕ} (f : Fin N → ℝ) (w : Fin N → Ω → ℝ) (ω : Ω) :=
  ∑ i, (f i/Real.sqrt N)*w i ω

theorem rawProjection_sub {Ω : Type*} {N : ℕ} (f g : Fin N → ℝ) (w : Fin N → Ω → ℝ) (ω : Ω) :
    rawProjection (f-g) w ω = rawProjection f w ω - rawProjection g w ω := by
  simp only [rawProjection, Pi.sub_apply,sub_div,sub_mul,sum_sub_distrib]

private theorem rawEnergy {N : ℕ} (f : Fin N → ℝ) : ∑ i, (f i/Real.sqrt N)^2 = sampleSq f := by
  simp only [sampleSq, div_pow, Real.sq_sqrt (Nat.cast_nonneg N), sum_div]

/-- Conditional on a fixed sample, independent fair signs control every
uncentered edge of the ordinary symmetrized score process. -/
theorem rademacher_projectionControl {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (w : Fin N → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hS : ∀ i, Q.map (w i) = signLaw) :
    ProjectionControl Q (fun f => rawProjection f w) := by
  constructor
  · intro ω
    refine ⟨Real.sqrt (∑ i, w i ω^2),fun f g s hs he => ?_⟩
    rw [←rawProjection_sub]
    have nn : 0 ≤ ∑ i, w i ω^2 := sum_nonneg fun _ _ => sq_nonneg _
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => (f-g) i / Real.sqrt N) (fun i => w i ω)
    rw [rawEnergy] at cs
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hs)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt nn,mul_comm]
    exact cs.trans (mul_le_mul_of_nonneg_right he nn)
  · intro f g σ u hσ he
    simp_rw [←rawProjection_sub]
    exact rademacher_edge_tail Q w hw hi hS (fun i => (f-g) i/Real.sqrt N) σ u hσ ((rawEnergy _).le.trans he)

end DRSelection.FCLT.Chaining
