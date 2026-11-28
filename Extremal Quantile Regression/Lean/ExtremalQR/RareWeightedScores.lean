import ExtremalQR.BoundedMixingScores

/-! Off-diagonal score covariances under (9.67). The two score
coordinates may have different weights and different hit thresholds.
Both are dominated by the same marginal tail event. -/
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

theorem rare_weighted_lag_sum {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) (Z : ℕ → Ω → E)
    (marg : ∀ i, MeasurePreserving (Z i) P ν) (B : ℕ → Set E) (mb : ∀ n, MeasurableSet (B n))
    (p : ℕ → ℝ) (prob : ∀ n, ν.real (B n) = p n) (small : Tendsto p atTop (𝓝 0))
    (pos : ∀ᶠ n in atTop, 0 < p n) (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V) - P.real U * P.real V| ≤ M*(s:ℝ)^(-φ))
    (joint : ∀ᶠ n in atTop, ∀ t s : ℕ, 0 < s →
      P.real ((Z t ⁻¹' B n) ∩ (Z (t+s) ⁻¹' B n)) ≤ C*(p n)^2)
    (f g : ℕ → E → ℝ) (mf : ∀ n, Measurable (f n)) (mg : ∀ n, Measurable (g n))
    (uf : ∀ n x, f n x ∈ Icc 0 1) (ug : ∀ n x, g n x ∈ Icc 0 1)
    (sf : ∀ n x, x ∉ B n → f n x = 0) (sg : ∀ n x, x ∉ B n → g n x = 0)
    (start : ℕ → ℕ) :
    Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n,
       |(∫ w, f n (Z (start n) w)*g n (Z (start n+s) w) ∂P) -
        (∫ w, f n (Z (start n) w) ∂P)*(∫ w, g n (Z (start n+s) w) ∂P)|)/p n)
      atTop (𝓝 0) := by
  have mass n t : P.real (Z t ⁻¹' B n) = p n :=
    (congrArg ENNReal.toReal ((marg t).measure_preimage (mb n).nullMeasurableSet)).trans (prob n)
  apply rare_lag_sum small pos _ (C+1) M φ (by positivity) hM rate
  · filter_upwards [joint,pos] with n jp hp
    intro s hs
    apply covariance_of_level_sets P _ _ ((mf n).comp (marg _).measurable) ((mg n).comp (marg _).measurable)
      (fun w => uf n _) (fun w => ug n _)
    intro t ht u hu
    let A := {w | t ≤ f n (Z (start n) w)}
    let D := {w | u ≤ g n (Z (start n+s) w)}
    have subA : A ⊆ Z (start n) ⁻¹' B n := by
      intro w hw
      by_contra h
      exact (not_le_of_gt ht.1) ((show t ≤ f n _ from hw).trans_eq (sf n _ h))
    have subD : D ⊆ Z (start n+s) ⁻¹' B n := by
      intro w hw
      by_contra h
      exact (not_le_of_gt hu.1) ((show u ≤ g n _ from hw).trans_eq (sg n _ h))
    have ap := (measureReal_mono (μ := P) subA).trans_eq (mass _ _)
    have dp := (measureReal_mono (μ := P) subD).trans_eq (mass _ _)
    have jp' := (measureReal_mono (μ := P) (inter_subset_inter subA subD)).trans (jp _ _ hs)
    change |P.real (A ∩ D)-P.real A*P.real D| ≤ _
    rw [abs_le]
    have product := mul_le_mul ap dp (measureReal_nonneg (μ := P) (s := D)) hp.le
    constructor <;> nlinarith [measureReal_nonneg (μ := P) (s := A ∩ D),
      mul_nonneg (measureReal_nonneg (μ := P) (s := A)) (measureReal_nonneg (μ := P) (s := D)),
      mul_nonneg hC (sq_nonneg (p n)),sq_nonneg (p n)]
  · exact .of_forall fun n s hs => by
      apply covariance_of_level_sets P _ _ ((mf n).comp (marg _).measurable) ((mg n).comp (marg _).measurable)
        (fun w => uf n _) (fun w => ug n _)
      intro t _ u _
      exact mix _ _ hs _ (field_hit Z (I := Iic (start n)) (show start n ≤ start n from le_rfl)
        (measurableSet_le measurable_const (mf n))) _
        (field_hit Z (I := Ici (start n+s)) (show start n+s ≤ start n+s from le_rfl)
        (measurableSet_le measurable_const (mg n)))
end
end ExtremalQR.PointProcess
