import ExtremalQR.ArrivalCountLaw
import ExtremalQR.BandRefinement

/-! A single horizon serves all fine cells in a bounded family of response
bands. Compute the expected canonical count using the uniform-window law. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem band_count_moments {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure D) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (mK : Measurable K) (hk : ∀ x, 0 < K x)
    (T : ℝ) (hT : 0 < T) (b : MarkedBand D) (cap : ∀ x ∈ b.marks, K x*Real.exp b.hi ≤ T) :
    let count := fun w => stoppedCount (arrivalBand b K) T (fun i => Z i w)
    Integrable (fun w => (count w:ℝ)) P ∧ (∫ w, (count w:ℝ) ∂P) = b.mass μ K ∧
      P.real {w | count w = 0} = Real.exp (-(b.mass μ K)) := by
  intro count
  let loc := windowLocation μ 0 T
  letI : IsProbabilityMeasure (cond volume (Ioc 0 T)) := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr hT).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  letI : IsProbabilityMeasure loc := by unfold loc windowLocation; infer_instance
  let Q := Measure.infinitePi (fun _ : ℕ => loc)
  let Y := fun (i : ℕ) (w : ℕ → ℝ × D) => w i
  obtain ⟨hy,iy⟩ := iid_coordinates loc
  let r : NNReal := ⟨T,hT.le⟩
  let B := arrivalBand b K
  have mB : MeasurableSet B := measurable_markedSlab b.measurable_marks (mK.mul_const _) (mK.mul_const _)
  have mp (i) : Q.real (Y i ⁻¹' B) = loc.real B := congrArg ENNReal.toReal
    ((hy i).measure_preimage mB.nullMeasurableSet)
  have same := slab_count_identDistrib P Q μ Z mZ ind law T hT Y hy iy b.marks b.measurable_marks
    _ _ (mK.mul_const (b.lo.elim 0 Real.exp)) (mK.mul_const (Real.exp b.hi))
  change IdentDistrib (fun w => (count w:ℝ)) (fun z => (windowCount Y B z:ℝ)) P (Q.prod (poissonMeasure r)) at same
  have lo : 0 ≤ b.lo.elim 0 Real.exp := by cases b.lo <;> simp [Real.exp_nonneg]
  have ord : b.lo.elim 0 Real.exp ≤ Real.exp b.hi := by
    cases h : b.lo with
    | none => exact (Real.exp_pos _).le
    | some a => exact Real.exp_le_exp.mpr (b.ordered a h)
  have mass : (r:ℝ)*loc.real B = b.mass μ K :=
    regression_window_mass μ K mK _ b.measurable_marks _ _ T hT lo ord (fun x _ => (hk x).le) cap
  refine ⟨same.integrable_iff.mpr (integrable_windowCount Q r (fun i => (hy i).measurable) mB),
    same.integral_eq.trans ((mean_windowCount Q r (fun i => (hy i).measurable) mB mp).trans mass),?_⟩
  have zero := congrArg ENNReal.toReal (same.measure_mem_eq (measurableSet_singleton (0:ℝ)))
  change P.real {w | (count w:ℝ) ∈ ({0}:Set ℝ)} =
    (Q.prod (poissonMeasure r)).real {z | (windowCount Y B z:ℝ) ∈ ({0}:Set ℝ)} at zero
  simp only [mem_singleton_iff,Nat.cast_eq_zero] at zero
  rw [zero,void_windowCount Q r (fun i => (hy i).measurable) iy mB mp,mass]

end
end ExtremalQR.PointProcess
