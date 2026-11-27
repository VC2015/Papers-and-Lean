import IidProjectionLaw
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Variance

/-! Uniform tightness of the normalized, centered finite grid under finite second moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace DRSelection.CLT

/-- Uniform tightness of the sampling laws of the centered iid normalized
grid sum. Each coordinate requires only its own finite second moment. -/
theorem isTightMeasureSet_scaledGridSum {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin k → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (hLp : ∀ j : Fin k, MemLp (fun x => x j) 2 μ)
    (hmean : ∀ j : Fin k, (∫ x, x j ∂μ) = 0) :
    IsTightMeasureSet (Set.range (fun n => P.map (scaledGridSum X n))) := by
  classical
  let V := fun j : Fin k => ∫ x, (x j)^2 ∂μ
  let coord := fun j (i : ℕ) (w : Ω) => X i w j
  have hcm (j : Fin k) (i : ℕ) : Measurable (coord j i) :=
    (measurable_pi_apply j).comp (hX i)
  have hclp (j : Fin k) (i : ℕ) : MemLp (coord j i) 2 P := by
    have h := hLp j
    rw [← hlaw i] at h
    exact h.comp_of_map (hX i).aemeasurable
  have hcmn (j : Fin k) (i : ℕ) : (∫ w, coord j i w ∂P) = 0 := by
    rw [← hmean j, ← hlaw i, integral_map (hX i).aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  have hvar (j : Fin k) (i : ℕ) : variance (coord j i) P = V j := by
    rw [variance_of_integral_eq_zero (hcm j i).aemeasurable (hcmn j i)]
    dsimp [V]
    rw [← hlaw i, integral_map (hX i).aemeasurable ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable]
  have tails (j : Fin k) (n : ℕ) (r : ℝ) (hr : 0 < r) :
      P {w | r ≤ |scaledGridSum X n w j|} ≤ ENNReal.ofReal (V j / r^2) := by
    let S : Ω → ℝ := ∑ i : Fin n, coord j i
    let c := (Real.sqrt (n : ℝ))⁻¹
    have hp : MemLp S 2 P := memLp_finset_sum' _ (fun i _ => hclp j i.val)
    have hind := (hi.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)).precomp
      (Fin.val_injective (n := n))
    have hs : variance S P = (n : ℝ) * V j := by
      dsimp [S]
      rw [IndepFun.variance_sum (X := fun i : Fin n => coord j i.val) (s := Finset.univ) (fun i _ => hclp j i.val)
        (fun i _ l _ hil => hind.indepFun hil)]
      simp [hvar]
    have hsm : ∫ w, S w ∂P = 0 := by
      simp only [S, Finset.sum_apply]
      rw [integral_finset_sum _ (fun i _ => (hclp j i.val).integrable one_le_two)]
      simp [hcmn]
    have hnorm : (c^2 * ((n:ℝ)*V j)) ≤ V j := by
      by_cases hn : n = 0
      · simp only [hn, Nat.cast_zero, zero_mul, mul_zero]
        exact integral_nonneg (fun x : Fin k → ℝ => sq_nonneg (x j))
      · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    have hc := meas_ge_le_variance_div_sq (hp.const_mul c) hr
    rw [integral_const_mul, hsm, mul_zero, variance_mul, hs] at hc
    simp only [sub_zero] at hc
    have hc' : P {w | r ≤ |scaledGridSum X n w j|} ≤ ENNReal.ofReal (c^2 * (n*V j) / r^2) := by
      simpa only [scaledGridSum, S, c, Finset.sum_apply, coord] using hc
    exact hc'.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hnorm (sq_nonneg _)))
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hlim : Tendsto (fun r : ℝ => ∑ j, ENNReal.ofReal (V j / r^2)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin k))]
    apply tendsto_finset_sum
    intro j _
    have h := (tendsto_const_nhds (x := V j)).div_atTop
      (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  obtain ⟨r,hr,hεr⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually_le_const hε)).exists
  let K : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc (-r) r)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨K,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (measurable_scaledGridSum X hX n) hK.isClosed.measurableSet.compl]
  have hsub : (scaledGridSum X n) ⁻¹' Kᶜ ⊆ ⋃ j, {w | r ≤ |scaledGridSum X n w j|} := by
    intro w hw
    by_contra hn
    apply hw
    intro j _
    have hl : |scaledGridSum X n w j| < r := lt_of_not_ge
      (fun hz => hn (mem_iUnion.mpr ⟨j,hz⟩))
    exact abs_le.mp hl.le
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum (fun j _ => tails j n r hr)).trans hεr))

end DRSelection.CLT
