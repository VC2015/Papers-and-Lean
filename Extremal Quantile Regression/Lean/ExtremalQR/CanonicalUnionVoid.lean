import ExtremalQR.RegressionUnionVoid
import ExtremalQR.RegressionMarkedWindow
import ExtremalQR.StoppedArrivals

/-! The void exponent for a union of response rectangles agrees with the
probability that none of the actual marked exponential arrivals in (4.6)
lies in that union. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

def arrivalBand {D : Type*} [MeasurableSpace D] (b : MarkedBand D) (K : D → ℝ) :=
  markedSlab b.marks (fun x => K x * b.lo.elim 0 Real.exp) (fun x => K x*Real.exp b.hi)

theorem in_arrivalBand {D : Type*} [MeasurableSpace D] (b : MarkedBand D)
    (K : D → ℝ) (hk : ∀ x, 0 < K x) (shape : ℝ → ℝ) (mono : StrictMono shape)
    (t : ℝ) (ht : 0 < t) (x : D) :
    (t,x) ∈ arrivalBand b K ↔ (shape (Real.log (t/K x)),x) ∈ b.region shape := by
  have pos := div_pos ht (hk x)
  have up (s) : shape (Real.log (t/K x)) ≤ shape s ↔ t ≤ K x*Real.exp s := by
    rw [mono.le_iff_le,Real.log_le_iff_le_exp pos,div_le_iff₀ (hk x),mul_comm]
  cases h : b.lo with
  | none =>
    simp only [arrivalBand,markedSlab,mem_setOf_eq,mem_Ioc,MarkedBand.region,h,Option.elim_none,
      mul_zero,ht,true_and,diff_empty,mem_prod,mem_Iic,up,and_comm]
  | some a =>
    simp only [arrivalBand,markedSlab,mem_setOf_eq,mem_Ioc,MarkedBand.region,h,Option.elim_some,
      mem_diff,mem_prod,mem_Iic,up,← not_le]
    tauto

theorem canonical_union_void {Ω D ι : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure D) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ × D) (mz : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (mK : Measurable K) (hk : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (shape : ℝ → ℝ) (mono : StrictMono shape) (J : Finset ι) (b : ι → MarkedBand D)
    (disjoint : PairwiseDisjoint (J : Set ι) (fun j => (b j).region shape)) :
    P.real {w | ∀ i, (shape (Real.log (markedArrivalTime (fun j => Z j w) (i+1)/K (Z i w).2)),
      (Z i w).2) ∉ ⋃ j ∈ J, (b j).region shape} =
      Real.exp (-(∑ j ∈ J, (b j).mass μ K)) := by
  classical
  let T := (max H 0+1)*(1+∑ j ∈ J, Real.exp (b j).hi)
  have hT : 0 < T := by dsimp [T]; positivity
  let B := fun j => arrivalBand (b j) K
  have ml (j) := mK.mul_const ((b j).lo.elim 0 Real.exp)
  have mh (j) := mK.mul_const (Real.exp (b j).hi)
  have mB (j) : MeasurableSet (B j) := measurable_markedSlab (b j).measurable_marks (ml j) (mh j)
  have lo (j) : 0 ≤ (b j).lo.elim 0 Real.exp := by cases (b j).lo <;> simp [Real.exp_nonneg]
  have hi (j) : (b j).lo.elim 0 Real.exp ≤ Real.exp (b j).hi := by
    cases h : (b j).lo with
    | none => exact (Real.exp_pos _).le
    | some a => exact Real.exp_le_exp.mpr ((b j).ordered a h)
  have cap (j) (hj : j ∈ J) (x) : K x * Real.exp (b j).hi ≤ T := by
    have le := Finset.single_le_sum (fun i (_ : i ∈ J) => (Real.exp_pos (b i).hi).le) hj
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity : 0 ≤ max H 0+1)
    · linarith [(bound x).trans (le_max_left H 0)]
    · linarith
  have dis : PairwiseDisjoint (J : Set ι) B := by
    intro i hi' j hj ne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have ht : 0 < z.1 := (mul_nonneg (hk z.2).le (lo i)).trans_lt hz.2.1
    exact Set.disjoint_left.mp (disjoint hi' hj ne)
      ((in_arrivalBand (b i) K hk shape mono _ ht _).mp hz)
      ((in_arrivalBand (b j) K hk shape mono _ ht _).mp hz')
  have prob := canonical_marked_void P μ Z mz ind law (⋃ j ∈ J, B j) (MeasurableSet.biUnion J.countable_toSet (fun j _ => mB j))
    (miss_finite_union B (fun j => miss_markedSlab _ (b j).measurable_marks _ _ (ml j) (mh j)) J).some T hT
  have sum : T*(windowLocation μ 0 T).real (⋃ j ∈ J, B j) = ∑ j ∈ J, (b j).mass μ K := by
    letI : IsFiniteMeasure (cond volume (Ioc 0 T)) := by infer_instance
    rw [measureReal_biUnion_finset dis (fun j _ => mB j) (fun _ _ => by unfold windowLocation; apply measure_ne_top),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => regression_window_mass μ K mK _ (b j).measurable_marks _ _ T
      hT (lo j) (hi j) (fun x _ => (hk x).le) (fun x _ => cap j hj x)
  dsimp only [Finset.mem_coe] at prob
  rw [sum] at prob
  rw [← prob]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [marked_arrival_paths P μ Z mz ind law] with w hw
  apply propext
  let S := fun i => markedArrivalTime (fun j => Z j w) (i+1)
  have pos (i) : 0 < S i := by
    unfold S markedArrivalTime
    rw [Finset.sum_range_succ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hw.1 j).le) (hw.1 i)
  change (∀ i, (shape (Real.log (S i/K (Z i w).2)),(Z i w).2) ∉ _) ↔
    (∀ i, S i ≤ T → (S i,(Z i w).2) ∉ _)
  simp only [mem_iUnion,not_exists]
  constructor
  · intro h i _ j hj hit
    exact h i j hj ((in_arrivalBand _ K hk shape mono _ (pos i) _).mp hit)
  · intro h i j hj hit
    have inside := (in_arrivalBand _ K hk shape mono _ (pos i) _).mpr hit
    exact h i (inside.2.2.trans (cap j hj _)) j hj inside

end
end ExtremalQR.PointProcess
