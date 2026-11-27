import CommonMarkedFCLT
import SelectedThreshold
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.Empirical DRSelection.CLT
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ThresholdLimit

/-- Values outside the selection event make no contribution to a marked
threshold, including when an unselected outcome is exactly at the threshold. -/
theorem selected_cell_identity {S : Type*} (D : Set S) (Y b : S → ℝ) (t : ℝ) :
    (Y ⁻¹' Iic t).indicator (D.indicator b) = (D ∩ Y ⁻¹' Iic t).indicator b := by
  classical
  funext x
  by_cases h : x ∈ D <;> by_cases h' : x ∈ Y ⁻¹' Iic t <;>
    simp [h,h',Set.indicator_of_mem,Set.indicator_of_not_mem]

theorem selected_mark_bound {S : Type*} (D : Set S) (b : S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s ∈ D, |b s| ≤ B) (s : S) : |D.indicator b s| ≤ B := by
  by_cases h : s ∈ D
  · simpa only [indicator_of_mem h] using hb s h
  · simpa only [indicator_of_not_mem h,abs_zero] using hB

private theorem encoded_cell {S : Type*} (D : Set S) [DecidablePred (· ∈ D)] (Y b : S → ℝ) (t : ℝ) :
    (selectedOutcome D Y ⁻¹' Iic t).indicator (D.indicator b) = (Y ⁻¹' Iic t).indicator (D.indicator b) := by
  funext s
  by_cases h : s ∈ D
  · by_cases h' : Y s ≤ t <;> simp [indicator,selectedOutcome,h,h',mem_Iic]
  · simp [indicator,selectedOutcome,h]

private theorem populationGaussian_congr {k : ℕ} (P Q : Measure (Fin k → ℝ))
    (hP : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 P)
    (hQ : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 Q) (he : P=Q) :
    populationGaussian P hP = populationGaussian Q hQ := by subst Q; rfl

/-- The two functional limit theorems for the observable selected-outcome
contribution. Only the selected joint law is subject to the strip bound;
the unselected outcome law is arbitrary. -/
theorem selected_common_marked_threshold_fclts {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (ind : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (D : Set S) (hD : MeasurableSet D)
    (Y b : S → ℝ) (hY : Measurable Y) (mb : Measurable b)
    {B M : ℝ} (hB : 0 ≤ B) (hb : ∀ s ∈ D, |b s| ≤ B) (hM : 0 < M)
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (D ∩ Y ⁻¹' Ioc l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let c := D.indicator b
    let hc := selected_mark_bound D b hB hb
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      (∀ (k : ℕ) (t : Fin k → Interval), (ν : Measure C(Interval,ℝ)).map (fun z j => z (t j)) =
        (markedGridGaussian P Y c hY (mb.indicator hD) hB hc (fun j => (t j : ℝ)) : Measure _)) ∧
      (∀ test : Path →ᵇ ℝ,
        Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun d => test (markedPath P Y c hY (mb.indicator hD) hB hc W n d)))
          atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) ∧
        Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun d => test (markedPath P Y c hY (mb.indicator hD) hB hc W n d)))
          atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
        (multiplierPath (sampleY W Y n d) (sampleY W c n d) (w n)) ((ν : Measure C(Interval,ℝ)).map embed)) := by
  classical
  let out := selectedOutcome D Y
  let c := D.indicator b
  have mOut : Measurable out := hY.ite hD measurable_const
  have mc : Measurable c := mb.indicator hD
  have hbound := selected_mark_bound D b hB hb
  have strip (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
      P.real (out ⁻¹' Ioc l u) ≤ M*(u-l) := by
    have he : out ⁻¹' Ioc l u = D ∩ Y ⁻¹' Ioc l u := by
      ext s
      by_cases h : s ∈ D
      · simp [out,selectedOutcome,h]
      · simp [out,selectedOutcome,h,Set.mem_Ioc,not_lt.mpr hl]
    rw [he]
    exact strips _ _ hl hlu hu
  obtain ⟨ν,hν,marg,emp,boot⟩ := common_marked_threshold_fclts μ P W mw ind law out c mOut mc
    hB hbound hM strip Q w hw hi hN
  have hcell (t : ℝ) : centeredCell P (out ⁻¹' Iic t) c = centeredCell P (Y ⁻¹' Iic t) c := by
    unfold centeredCell
    rw [show (out ⁻¹' Iic t).indicator c = (Y ⁻¹' Iic t).indicator c from encoded_cell D Y b t]
  refine ⟨ν,hν,?_,?_,?_⟩
  · intro k t
    let times (j : Fin k) := (t j).val
    have hr : markedRow P out c times = markedRow P Y c times := by
      funext s j
      exact congrFun (hcell (times j)) s
    have hg : markedGridGaussian P out c mOut mc hB hbound times = markedGridGaussian P Y c hY mc hB hbound times :=
      populationGaussian_congr _ _ _ _ (congrArg (Measure.map · P) hr)
    exact (marg k t).trans (congrArg ProbabilityMeasure.toMeasure hg)
  · have hpath (n : ℕ) (d : O) : markedPath P out c mOut mc hB hbound W n d =
        markedPath P Y c hY mc hB hbound W n d := by
      ext t
      change (∑ i ∈ Finset.range n, centeredCell P (out ⁻¹' Iic t.val.val) c (W i d)) / Real.sqrt n =
        (∑ i ∈ Finset.range n, centeredCell P (Y ⁻¹' Iic t.val.val) c (W i d)) / Real.sqrt n
      rw [hcell]
    simpa only [hpath] using emp
  · have hp (n : ℕ) (d : O) : multiplierPath (sampleY W out n d) (sampleY W c n d) (w n) =
        multiplierPath (sampleY W Y n d) (sampleY W c n d) (w n) := by
      funext v
      ext t
      simp only [multiplierPath_apply,centered_eq_root_increment]
      congr 2
      funext i
      have hv := congrFun (encoded_cell D Y b t.val.val) (W i.val d)
      simpa only [cut,sampleY,Set.indicator,mem_preimage,mem_Iic,c,out] using hv
    simpa only [hp] using boot

end DRSelection.ThresholdLimit
