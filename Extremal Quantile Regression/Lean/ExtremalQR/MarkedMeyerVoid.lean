import ExtremalQR.MarkedInterpolation
import ExtremalQR.StationaryBlocks
import Mathlib.Probability.Independence.Basic

/-! Scalar void probabilities on the rectangle ring of Section 9.4.
For a stationary sequence the comparison of different normalizations
is derived on the common raw observations. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology symmDiff ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem stationary_marked_proxy_void {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (cut : ℕ → ℝ → ℝ) (endpoint : ∀ v B, MeasurableSet B → ∃ c : ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n v) ×ˢ B)) atTop (𝓝 c))
    (B C : ℕ → Set (ℝ × D)) (mB : ∀ n, MeasurableSet (B n))
    (row : MarkedRows cut C) (same : ∀ᶠ n in atTop, B n =ᵐ[ν] C n)
    (c : ℝ) (rate : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (B n)) atTop (𝓝 c))
    (p q : ℕ → ℕ) (hp : ∀ n, 0 < p n)
    (gap : Tendsto (fun n => (q n:ℝ)/p n) atTop (𝓝 0))
    (succ : Tendsto (fun n => (p (n+1):ℝ)/p n) atTop (𝓝 1))
    (α : ℕ → ℝ) (nn : ∀ n, 0 ≤ α n) (r : ℝ) (hr : 1 ≤ r)
    (decay : Tendsto (fun n : ℕ => (n:ℝ)^r * α n) atTop (𝓝 0)) :
    let t := fun n => n*(p n+q n)
    let A := fun n i => Z i ⁻¹' B n
    (∀ n k U, MeasurableSet[hitField (A (t n)) (Iic k)] U →
      ∀ V, MeasurableSet[hitField (A (t n)) (Ici (k+q n))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α n) →
    Tendsto (fun n : ℕ => (n:ℝ)*∑ l ∈ Finset.range (p n),
      ((p n-(l+1):ℕ):ℝ)*P.real (A (t n) 0 ∩ A (t n) (l+1))) atTop (𝓝 0) →
    Tendsto (fun n => P.real (chunkVoid (A n) 0 n)) atTop (𝓝 (Real.exp (-c))) := by
  intro t A mix pairs
  let d := fun n l => P.real (A (t n) 0 ∩ A (t n) l)
  have hm (n i) : P.real (A n i) = ν.real (B n) :=
    congrArg ENNReal.toReal ((marg i).measure_preimage (mB n).nullMeasurableSet)
  have hc := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0:ℝ))) rate
    (fun n => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  apply meyer_full_sequence_void P A (fun n i => (marg i).measurable (mB n))
    p q hp gap succ _ α d c hc hm rate
  · exact fun n i j h => stationary_pair_lag P Z (fun i => (marg i).measurable) stationary _ (mB _) _ _ h.le
  · exact fun n j => stationary_chunk P Z (fun i => (marg i).measurable) stationary _ (mB _) _ _
  · exact fun n j _ => indicator_block_mixing P _ _ _ _ (nn n) (mix n) j
  · exact linear_mixing_rate_of_power α nn r hr decay
  · exact pairs
  · let s := fun n => t (precedingBlockIndex t n)
    have ge (n) : n ≤ t n := Nat.le_mul_of_pos_right _ (show 0 < p n+q n by have := hp n; omega)
    obtain ⟨hi,hs,_,ratio⟩ := preceding_block_rows t (by simp [t]) ge
      (block_row_successive_ratio p q hp gap succ)
    have lim := marked_rows_interpolate ν cut endpoint s
      ((tendsto_atTop_mono ge tendsto_id).comp hi) hs ratio row
    apply lim.congr'
    filter_upwards [same,((tendsto_atTop_mono ge tendsto_id).comp hi).eventually same] with n h₁ h₂
    have single (i) : P.real (A n i ∆ A (s n) i) = ν.real (B n ∆ B (s n)) := by
      unfold A
      rw [← preimage_symmDiff]
      exact congrArg ENNReal.toReal ((marg i).measure_preimage ((mB n).symmDiff (mB _)).nullMeasurableSet)
    change (s n:ℝ)*ν.real (C n ∆ C (s n)) = ∑ i ∈ Finset.range (s n), P.real (A n i ∆ A (s n) i)
    simp only [single,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    change B (s n) =ᵐ[ν] C (s n) at h₂
    exact congrArg (fun x : ℝ≥0∞ => (s n:ℝ)*x.toReal) (measure_congr (h₁.symmDiff h₂)).symm

theorem stationary_marked_void {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (cut : ℕ → ℝ → ℝ) (endpoint : ∀ v B, MeasurableSet B → ∃ c : ℝ,
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n v) ×ˢ B)) atTop (𝓝 c))
    (B : ℕ → Set (ℝ × D)) (row : MarkedRows cut B)
    (c : ℝ) (rate : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (B n)) atTop (𝓝 c))
    (p q : ℕ → ℕ) (hp : ∀ n, 0 < p n)
    (gap : Tendsto (fun n => (q n:ℝ)/p n) atTop (𝓝 0))
    (succ : Tendsto (fun n => (p (n+1):ℝ)/p n) atTop (𝓝 1))
    (α : ℕ → ℝ) (nn : ∀ n, 0 ≤ α n) (r : ℝ) (hr : 1 ≤ r)
    (decay : Tendsto (fun n : ℕ => (n:ℝ)^r * α n) atTop (𝓝 0)) :
    let t := fun n => n*(p n+q n)
    let A := fun n i => Z i ⁻¹' B n
    (∀ n k U, MeasurableSet[hitField (A (t n)) (Iic k)] U →
      ∀ V, MeasurableSet[hitField (A (t n)) (Ici (k+q n))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α n) →
    Tendsto (fun n : ℕ => (n:ℝ)*∑ l ∈ Finset.range (p n),
      ((p n-(l+1):ℕ):ℝ)*P.real (A (t n) 0 ∩ A (t n) (l+1))) atTop (𝓝 0) →
    Tendsto (fun n => P.real (chunkVoid (A n) 0 n)) atTop (𝓝 (Real.exp (-c))) :=
  stationary_marked_proxy_void P ν Z marg stationary cut endpoint B B row.meas row
    (.of_forall fun _ => ae_eq_refl _) c rate p q hp gap succ α nn r hr decay

/-- For independent observations the same row cells use only their own
marginal intensity. The formula also covers zero limiting intensity. -/
theorem independent_marked_void {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → E) (marg : ∀ i, MeasurePreserving (Z i) P ν) (ind : iIndepFun Z P)
    (B : ℕ → Set E) (mb : ∀ n, MeasurableSet (B n)) (c : ℝ)
    (rate : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (B n)) atTop (𝓝 c)) :
    Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' B n) 0 n)) atTop (𝓝 (Real.exp (-c))) := by
  have hp (n) : ν.real (B n) ∈ Icc 0 1 := ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _) (measure_ne_top ν _)).trans_eq measureReal_univ_eq_one⟩
  apply (tendsto_noHitPower _ c (le_of_tendsto_of_tendsto' tendsto_const_nhds rate
    (fun n => mul_nonneg (Nat.cast_nonneg _) (hp n).1)) hp rate).congr
  intro n
  have form := ind.measure_inter_preimage_eq_mul (Finset.range n) (sets := fun _ => (B n)ᶜ)
    (fun _ _ => (mb n).compl)
  apply Eq.symm
  unfold chunkVoid Measure.real
  simp only [Nat.zero_add,compl_iUnion,← preimage_compl,form,ENNReal.toReal_prod]
  have one (i) : (P (Z i ⁻¹' (B n)ᶜ)).toReal = 1-ν.real (B n) := by
    rw [(marg i).measure_preimage (mb n).compl.nullMeasurableSet]
    exact (measureReal_compl (mb n)).trans (by rw [measureReal_univ_eq_one])
  simp only [one,Finset.prod_const,Finset.card_range,measureReal_def]

end
end ExtremalQR.PointProcess
