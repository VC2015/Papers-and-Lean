import ExtremalQR.BandCountMoments

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem MarkedBand.region_affine {D : Type*} [MeasurableSpace D] (b : MarkedBand D)
    (h : ℝ → ℝ) (c a : ℝ) (ha : 0 < a) :
    b.region (fun s => c+a*h s) = (fun y : ℝ × D => ((y.1-c)/a,y.2)) ⁻¹' b.region h := by
  let norm := fun y : ℝ × D => ((y.1-c)/a,y.2)
  have cut (v) : Iic (c+a*h v) ×ˢ b.marks = norm ⁻¹' (Iic (h v) ×ˢ b.marks) := by
    ext y
    change (y.1 ≤ c+a*h v ∧ _) ↔ ((y.1-c)/a ≤ h v ∧ _)
    rw [div_le_iff₀ ha,mul_comm (h v)]
    constructor <;> rintro ⟨p,q⟩ <;> exact ⟨by linarith,q⟩
  change b.region _ = norm ⁻¹' b.region h
  cases e : b.lo <;> simp [MarkedBand.region,e,cut,preimage_diff]

theorem arrivalBand_iff_pos {D : Type*} [MeasurableSpace D] (b : MarkedBand D)
    (K : D → ℝ) (hk : ∀ x, 0 < K x) (h : ℝ → ℝ) (mh : StrictMono h) (z : ℝ × D) :
    z ∈ arrivalBand b K ↔ 0 < z.1 ∧ (h (Real.log (z.1/K z.2)),z.2) ∈ b.region h := by
  constructor
  · intro hit
    have lo : 0 ≤ b.lo.elim 0 Real.exp := by cases b.lo <;> simp [Real.exp_nonneg]
    have pos := (mul_nonneg (hk z.2).le lo).trans_lt hit.2.1
    exact ⟨pos,(in_arrivalBand b K hk h mh _ pos _).mp hit⟩
  · rintro ⟨hp,hit⟩
    exact (in_arrivalBand b K hk h mh _ hp _).mpr hit

theorem arrivalBand_leaf_partition {D : Type*} [MeasurableSpace D] (b : MarkedBand D)
    (K : D → ℝ) (hk : ∀ x, 0 < K x) (h : ℝ → ℝ) (mh : StrictMono h) (n : ℕ) :
    (⋃ w : Fin n → Bool, arrivalBand (b.leaf n w) K) = arrivalBand b K ∧
      Pairwise (fun u v : Fin n → Bool => Disjoint (arrivalBand (b.leaf n u) K) (arrivalBand (b.leaf n v) K)) := by
  obtain ⟨cover,dis⟩ := b.leaf_partition h mh.monotone n
  constructor
  · ext z
    simp only [mem_iUnion,arrivalBand_iff_pos _ K hk h mh,← cover,exists_and_left]
  · intro u v ne
    apply Set.disjoint_left.mpr
    intro z hu hv
    exact Set.disjoint_left.mp (dis ne)
      ((arrivalBand_iff_pos _ K hk h mh _).mp hu).2 ((arrivalBand_iff_pos _ K hk h mh _).mp hv).2

theorem stoppedCount_union {D ι : Type*} (B : ι → Set (ℝ × D)) (dis : Pairwise (Function.onFun Disjoint B))
    (s : Finset ι) (T : ℝ) (z : ℕ → ℝ × D) :
    stoppedCount (⋃ i ∈ s, B i) T z = ∑ i ∈ s, stoppedCount (B i) T z := by
  let obs := fun i (_ : Unit) => (markedArrivalTime z (i+1),(z i).2)
  exact windowCount_union obs B dis s ((),windowSize (fun i => markedArrivalTime z (i+1)) T)

theorem stopped_band_void {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure D) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ × D) (mz : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (hk : ∀ x, 0 < K x) (h : ℝ → ℝ) (mh : StrictMono h)
    (T : ℝ) (b : MarkedBand D) (cap : ∀ x ∈ b.marks, K x*Real.exp b.hi ≤ T) :
    ∀ᵐ w ∂P, stoppedCount (arrivalBand b K) T (fun i => Z i w) = 0 ↔
      ∀ i, (h (Real.log (markedArrivalTime (fun j => Z j w) (i+1)/K (Z i w).2)),(Z i w).2) ∉ b.region h := by
  filter_upwards [marked_arrival_paths P μ Z mz ind law] with w hw
  let z := fun i => Z i w
  let S := fun i => markedArrivalTime z (i+1)
  let N := windowSize S T
  have inc : Monotone (markedArrivalTime z) := monotone_nat_of_le_succ fun i => by
    simp only [markedArrivalTime,Finset.sum_range_succ,le_add_iff_nonneg_right]; exact (hw.1 i).le
  have pos (i) : 0 < S i := by
    unfold S markedArrivalTime
    rw [Finset.sum_range_succ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hw.1 j).le) (hw.1 i)
  have crossed : T < S N := ((windowSize_eq T (hw.2.eventually_gt_atTop T).exists N).mp rfl).1
  change (∑ i ∈ Finset.range N, (arrivalBand b K).indicator (fun _ => (1:ℕ)) (S i,(z i).2)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro zero i hit
    have mem := (in_arrivalBand b K hk h mh _ (pos i) _).mpr hit
    have before : i < N := lt_of_not_ge fun ge =>
      (not_le_of_gt (crossed.trans_le (inc (Nat.succ_le_succ ge)))) (mem.2.2.trans (cap _ mem.1))
    have bad := zero i (Finset.mem_range.mpr before)
    have hm : (S i,(z i).2) ∈ arrivalBand b K := mem
    rw [indicator_of_mem hm] at bad
    exact Nat.one_ne_zero bad
  · intro empty i _
    exact indicator_of_not_mem (fun hit => empty i ((in_arrivalBand b K hk h mh _ (pos i) _).mp hit)) _

end
end ExtremalQR.PointProcess
