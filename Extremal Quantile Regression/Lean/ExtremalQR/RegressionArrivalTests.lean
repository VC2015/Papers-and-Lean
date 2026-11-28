import ExtremalQR.TailWindows

/-! For finitely many coefficients a single compact window contains all
the nonzero cut hinges. Consequently the compact-window limit can be
read coordinate by coordinate as the full integral in (9.35). -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.Extreme
noncomputable section
open PointProcess

/-- The actual sums along the marked exponential process agree, on one
probability-one event, with the coordinates of a single continuous,
compactly supported test on the marked time space. -/
theorem joint_hinge_window {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [TopologicalSpace D] [CompactSpace D] {l : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure D) [IsProbabilityMeasure ν] (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z P) (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    {J : ℝ → ℝ} {lo hi : ℝ} (win : TailWindow J lo hi) (K : D → ℝ) (cK : Continuous K)
    (hK : ∀ x, 0 < K x) (M : ℝ) (hM : 0 < M) (boundK : ∀ x, K x ≤ M)
    (δ : ℝ) (v : Fin l → D → ℝ) (cv : ∀ i, Continuous (v i))
    (low : ∀ i x, lo ≤ v i x) (high : ∀ i x, v i x ≤ hi) (dl : lo ≤ -δ) (dh : -δ ≤ hi) :
    let T := M*win.horizon
    let W := (Icc (-1) T) ×ˢ (univ : Set D)
    ∃ G : ℝ × D → EuclideanSpace ℝ (Fin l), Continuous G ∧ IsCompact W ∧
      (∀ y ∉ W, G y = 0) ∧ (∀ t > 0, ∀ x i, G (t,x) i = cutHinge δ (J (t/K x)) (v i x)) ∧
      (∀ᵐ w ∂P, ∀ i, (stoppedArrivalSum (Function.curry G) T (fun j => Z j w)) i =
        ∑' j, cutHinge δ (J (markedArrivalTime (fun a => Z a w) (j+1)/K (Z j w).2)) (v i (Z j w).2)) := by
  intro T W
  choose g cg _ same off using fun i => marked_cut_window win K (v i) cK (cv i) hK M hM boundK
    δ (low i) (high i) dl dh
  let G := fun y : ℝ × D => (WithLp.equiv 2 (Fin l → ℝ)).symm (fun i => g i y)
  have cont : Continuous G := (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi cg)
  have out (y : ℝ × D) (h : y ∉ W) : G y = 0 := by
    ext i
    apply off i y
    exact fun ht => h ⟨ht,Set.mem_univ _⟩
  refine ⟨G,cont,isCompact_Icc.prod isCompact_univ,out,(fun t ht x i => same i t ht x),?_⟩
  filter_upwards [marked_arrival_paths P ν Z mZ ind law] with w hw
  let z := fun j => Z j w
  have positive (j) : 0 < markedArrivalTime z (j+1) := by
    rw [markedArrivalTime,Finset.sum_range_succ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ => (hw.1 a).le) (hw.1 j)
  intro i
  have eq := stopped_eq_infinite (fun t x => g i (t,x)) T z (fun j => (hw.1 j).le)
    (hw.2.eventually_gt_atTop T).exists (fun t ht x => off i (t,x) (fun h => (not_le_of_gt ht) h.2))
  calc
    _ = stoppedArrivalSum (fun t x => g i (t,x)) T z := by
      unfold stoppedArrivalSum
      exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l => ℝ) i)
        (fun j : ℕ => G (markedArrivalTime z (j+1),(z j).2))
        (Finset.range (windowSize (fun j => markedArrivalTime z (j+1)) T))
    _ = _ := eq.trans (tsum_congr fun j => same i _ (positive j) _)

end
end ExtremalQR.Extreme
