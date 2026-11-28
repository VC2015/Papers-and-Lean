import ExtremalQR.MixingCrossingVariance
import ExtremalQR.RegressionCrossings

/-! The dependent case of (9.68) for the actual fitted regression criterion. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.Curvature
open Inversion PointProcess Intermediate
noncomputable section

/-- Equation (9.68). The marginal conditional law and R3 provide the
crossing event in (9.69). The decay and level rate are those of Lemma 9.6(ii). -/
theorem QuantileDensities.stationary_remainder_variance {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
    (D : QuantileDensities Q q K ξ) (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X ℝ) [IsMarkovKernel κ]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → X × ℝ) (marg : ∀ i, MeasurePreserving (Z i) P (μ ⊗ₘ κ))
    (p : ℕ → ℝ) (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hN : Tendsto (fun n : ℕ => p n*n) atTop atTop)
    (M γ φ : ℝ) (hmix : 0 ≤ M) (hg : 0 < γ) (hg' : γ < 1) (decay : 1/(1-γ) < φ)
    (rate : Tendsto (fun n : ℕ => p n^(1-2/γ)/(n:ℝ)) atTop (𝓝 0))
    (mix : ∀ i s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic i)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (i+s))] V →
      |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (b : X → ℝ) (hb : Measurable b) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, |b x| ≤ B)
    (hq : ∀ n, Measurable (fun x => q x (p n))) {m : ℝ} (hm : 1 < m) :
    let L := fun n : ℕ => Real.sqrt (p n*n)
    let a := fun n => L n/(Q (m*p n)-Q (p n))
    Tendsto (fun n => variance ((L n)⁻¹ • ∑ i ∈ Finset.range n,
      fittedRemainder b (fun x => q x (p n)) (a n) ∘ Z i) P) atTop (𝓝 0) := by
  intro L a
  let g := fun n => fittedRemainder b (fun x => q x (p n)) (a n)
  have hL : Tendsto L atTop atTop := by
    simp only [L,Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
  have pp := (tendsto_nhdsWithin_iff.mp hp).2
  obtain ⟨C,hC,ev⟩ := D.fitted_crossing_support μ κ cut hlo bound id p hp hN b hB hbB hq hm
  apply mixing_crossing_variance P _ Z marg g (fun n => measurable_fittedRemainder _ hb (hq n))
    (B+1) (by positivity) (fun n z => ((crossingRemainder_bound _ _).trans (hbB z.1)).trans (by linarith))
    p (fun n => p n/L n) pp (pp.mono fun n hn => div_nonneg hn.le (Real.sqrt_nonneg _)) _
    C M γ φ hC hmix hg hg' decay (crossing_rate pp hg rate) _ mix
  · apply (tendsto_inv_atTop_zero.comp hL).congr'
    filter_upwards [pp,hL.eventually_gt_atTop 0] with n hn hLn
    change (L n)⁻¹ = p n/L n/p n
    field_simp [ne_of_gt (show 0 < p n from hn),hLn.ne']
  · filter_upwards [ev] with n ⟨A,ma,pr,zero⟩
    exact ⟨A,ma,by rwa [← mul_div_assoc],zero⟩
end
end ExtremalQR.Curvature
