import ExtremalQR.ApproximateBand
import ExtremalQR.OpenTestVoid

/-! Transfer a void limit from the finite unions of admissible open boxes
to the rectangles needed for the count approximation. The intensities of
the approximants are determined by their marginal probabilities. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical symmDiff
namespace ExtremalQR.PointProcess
noncomputable section

theorem transfer_test_void {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (Z : ℕ → Ω → E) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (B : ℕ → Set E) (mB : ∀ n, MeasurableSet (B n)) (I : ℝ)
    (rate : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (B n)) atTop (𝓝 I))
    (approx : ∀ ε > (0:ℝ), ∃ (C : ℕ → Set E) (c : ℝ), (∀ n, MeasurableSet (C n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)*ν.real (B n ∆ C n) < ε) ∧
      Tendsto (fun n : ℕ => (n:ℝ)*ν.real (C n)) atTop (𝓝 c) ∧
      Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' C n) 0 n)) atTop (𝓝 (Real.exp (-c)))) :
    Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' B n) 0 n)) atTop (𝓝 (Real.exp (-I))) := by
  let d := fun j : ℕ => ((j:ℝ)+1)⁻¹
  have dp (j) : 0 < d j := by dsimp [d]; positivity
  have dz : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose C c mc err lim void using fun j => approx (d j) (dp j)
  refine void_from_continuity_class P ν Z marg B mB C mc c I ?_ void ?_
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [dz.eventually_lt_const he] with j hj
    apply lt_of_le_of_lt _ hj
    apply le_of_tendsto ((lim j).dist rate)
    filter_upwards [err j] with n hn
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_measureReal_symmDiff
      (mB n).nullMeasurableSet (mc j n).nullMeasurableSet) (Nat.cast_nonneg _)).trans hn.le
  · intro ε he
    exact (dz.eventually_lt_const he).mono fun j hj => (err j).mono fun n hn => (hn.trans hj).le

/-- The class of open boxes is specified in normalized coordinates. The
map from a raw observation to those coordinates may vary with sample size. -/
theorem basis_band_union_void {Ω D ι : Type*} [MeasurableSpace Ω] [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν] (κ : Measure D) [IsFiniteMeasure κ]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (stationary : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (cut : ℕ → ℝ → ℝ) (order : ∀ᶠ n in atTop, Monotone (cut n))
    (ep : ∀ s B, MeasurableSet B → Tendsto (fun n : ℕ => (n:ℝ)*ν.real (Iic (cut n s) ×ˢ B))
      atTop (𝓝 (Real.exp s*κ.real B))) {F : Set ℝ} (dense : Dense F)
    {basis : Set (Set D)} (base : TopologicalSpace.IsTopologicalBasis basis)
    (face : ∀ u ∈ F, ∀ᶠ n in atTop, ∀ᵐ z ∂ν, z.1 ≠ cut n u)
    (h : ℝ → ℝ) (norm : ℕ → ℝ × D → ℝ × D) (mn : ∀ n, Measurable (norm n))
    (pre : ∀ a : TestBox D, ∀ᶠ n in atTop, norm n ⁻¹' a.openRow h = a.openRow (cut n))
    (J : Finset ι) (b : ι → MarkedBand D) (I : ℝ)
    (rate : Tendsto (fun n : ℕ => (n:ℝ)*ν.real (⋃ j ∈ J, (b j).region (cut n))) atTop (𝓝 I))
    (meyer : ∀ a : ι → TestBox D, (∀ j ∈ J, (a j).lo ∈ F ∧ (a j).hi ∈ F ∧ BasisUnion basis (a j).marks) →
      MeyerConditions P (fun n i => Z i ⁻¹' (norm n ⁻¹' (⋃ j ∈ J, (a j).openRow h)))) :
    Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' (⋃ j ∈ J, (b j).region (cut n))) 0 n))
      atTop (𝓝 (Real.exp (-I))) := by
  classical
  let B := fun n => ⋃ j ∈ J, (b j).region (cut n)
  apply transfer_test_void P ν Z marg B (fun n => (marked_union_rows J b cut).meas n) I rate
  intro ε he
  let δ := ε/(J.card+1:ℝ)
  have hd : 0 < δ := div_pos he (by positivity)
  choose a lo hi marks acc using fun j => approximate_marked_band ν κ cut ep dense base (b j) hd
  let C := fun n => norm n ⁻¹' (⋃ j ∈ J, (a j).openRow h)
  have mc (n) : MeasurableSet (C n) := mn n (MeasurableSet.biUnion J.countable_toSet
    fun j _ => measurableSet_Ioo.prod (a j).meas)
  have matchRow : ∀ᶠ n in atTop, C n = ⋃ j ∈ J, (a j).openRow (cut n) := by
    filter_upwards [(Filter.eventually_all_finset J).mpr (fun j _ => pre (a j))] with n hn
    simp only [C,preimage_iUnion]
    exact iUnion₂_congr fun j hj => hn j hj
  obtain ⟨c,cr,cv⟩ := open_test_union_void P ν Z marg stationary cut order
    (fun s M hm => ⟨_,ep s M hm⟩) J a (fun j _ => face _ (hi j)) C mc matchRow
    (meyer a (fun j _ => ⟨lo j,hi j,marks j⟩))
  refine ⟨C,c,mc,?_,cr,cv⟩
  filter_upwards [matchRow,(Filter.eventually_all_finset J).mpr (fun j _ => acc j),
    (Filter.eventually_all_finset J).mpr (fun j _ => face _ (hi j))] with n eq hn faces
  have same : C n =ᵐ[ν] ⋃ j ∈ J, (a j).closedRow (cut n) := by
    rw [eq]
    filter_upwards [(Filter.eventually_all_finset J).mpr (fun j hj => (a j).ae_faces ν _ (faces j hj))] with z hz
    apply propext
    change (z ∈ ⋃ j ∈ J, (a j).openRow (cut n)) ↔ (z ∈ ⋃ j ∈ J, (a j).closedRow (cut n))
    simpa only [mem_iUnion] using exists₂_congr (fun j hj => iff_of_eq (hz j hj))
  have mass := congrArg ENNReal.toReal (measure_congr ((ae_eq_refl (B n)).symmDiff same))
  rw [show ν.real (B n ∆ C n) = _ from mass]
  have incl : B n ∆ (⋃ j ∈ J, (a j).closedRow (cut n)) ⊆
      ⋃ j ∈ J, (b j).region (cut n) ∆ (a j).closedRow (cut n) := biSup_symmDiff_biSup_le
  have bd := (measureReal_mono (μ := ν) incl).trans (measureReal_biUnion_finset_le _ _)
  apply (mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans_lt
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun j hj => (hn j hj).le)).trans_lt
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hpos : 0 < (J.card:ℝ)+1 := by positivity
  have rel := (div_mul_cancel₀ ε hpos.ne' : δ*((J.card:ℝ)+1) = ε)
  nlinarith
end
end ExtremalQR.PointProcess
