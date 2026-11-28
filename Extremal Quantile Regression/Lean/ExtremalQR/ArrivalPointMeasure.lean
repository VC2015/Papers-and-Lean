import ExtremalQR.AtomicPointLaw
import ExtremalQR.AtomicIntegrals
import ExtremalQR.StoppedArrivals
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Topology ENNReal NNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {D : Type*} [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]

/-- The first coordinate is h(J_i) = Γ_i / K(X_i), with zero included
in the state space. Real.toNNReal is the identity on positive arrivals. -/
def arrivalLocation (K : D → ℝ) (z : ℕ → ℝ × D) (i : ℕ) : ℝ≥0 × D :=
  ((markedArrivalTime z (i+1)/K (z i).2).toNNReal,(z i).2)

def arrivalLabels (z : ℕ → ℝ × D) : Set ℕ :=
  {_i | Tendsto (fun n => markedArrivalTime z (n+1)) atTop atTop}

theorem arrival_locally_finite (K : D → ℝ) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (z : ℕ → ℝ × D) (C : Set (ℝ≥0 × D)) (hc : IsCompact C) :
    (arrivalLabels z ∩ arrivalLocation K z ⁻¹' C).Finite := by
  classical
  by_cases grow : Tendsto (fun n => markedArrivalTime z (n+1)) atTop atTop
  · obtain ⟨b,hb⟩ := (hc.image (NNReal.continuous_coe.comp continuous_fst)).bddAbove
    obtain ⟨N,large⟩ := eventually_atTop.mp (grow.eventually_gt_atTop ((max b 0)*H))
    apply (finite_Iio N).subset
    rintro i ⟨_,hi⟩
    by_contra! h
    have ub : ((arrivalLocation K z i).1:ℝ) ≤ b := hb (mem_image_of_mem _ hi)
    have q := (Real.le_coe_toNNReal _).trans ub
    have lt := large i (le_of_not_gt h)
    exact (not_lt_of_ge (((div_le_iff₀ (pK _)).mp (q.trans (le_max_left b 0))).trans
      (mul_le_mul_of_nonneg_left (bound _) (le_max_right b 0)))) lt
  · apply (finite_empty.subset _)
    intro i hi
    exact grow hi.1

def arrivalPointMeasure (K : D → ℝ) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (z : ℕ → ℝ × D) : VaguePointMeasure (ℝ≥0 × D) :=
  pointOfAtoms (arrivalLabels z) (arrivalLocation K z) (arrival_locally_finite K pK H bound z)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_arrivalPointMeasure [Nonempty D] [SecondCountableTopology D]
    (K : D → ℝ) (mK : Measurable K) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i)) :
    Measurable (fun w => arrivalPointMeasure K pK H bound (fun j => Y j w)) := by
  have mt n : Measurable (fun w => markedArrivalTime (fun j => Y j w) (n+1)) :=
    Finset.measurable_sum _ fun j _ => (mY j).fst
  apply measurable_pointOfAtoms
  · exact fun _ => measurableSet_tendsto atTop mt
  · intro i
    exact (measurable_real_toNNReal.comp ((mt i).div (mK.comp (mY i).snd))).prodMk (mY i).snd

theorem arrivalPointMeasure_representation
    (R : Measure Ω) [IsProbabilityMeasure R] (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y R)
    (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H) :
    ∀ᵐ w ∂ R, let z := fun j => Y j w
      let M := arrivalPointMeasure K pK H bound z
      M.measure = Measure.sum (fun i => Measure.dirac (arrivalLocation K z i)) ∧
      M.Simple ∧ ∀ f : (ℝ≥0 × D) →C_c ℝ, M.eval f = ∑' i, f (arrivalLocation K z i) := by
  classical
  filter_upwards [marked_arrival_paths R μ Y mY ind law] with w hw
  let z := fun j => Y j w
  have labs : arrivalLabels z = univ := eq_univ_of_forall (fun _ => hw.2)
  have inc : StrictMono (markedArrivalTime z) := strictMono_nat_of_lt_succ fun i => by
    simpa [markedArrivalTime,Finset.sum_range_succ] using hw.1 i
  have pos (i : ℕ) : 0 < markedArrivalTime z (i+1) := by
    simpa [markedArrivalTime] using inc (Nat.succ_pos i)
  change (arrivalPointMeasure K pK H bound z).measure = _ ∧ (arrivalPointMeasure K pK H bound z).Simple ∧ ∀ f, (arrivalPointMeasure K pK H bound z).eval f = ∑' i, f (arrivalLocation K z i)
  refine ⟨?_,pointOfAtoms_simple _ _ _ ?_,fun f => ?_⟩
  · change atomMeasure (arrivalLabels z) _ = _
    simp [atomMeasure,labs,z]
  · intro i _ j _ eq
    have marks := congrArg Prod.snd eq
    have v := congrArg (fun x : ℝ≥0 × D => (x.1:ℝ)) eq
    change (z i).2 = (z j).2 at marks
    change ((markedArrivalTime z (i+1)/K (z i).2).toNNReal:ℝ) = ((markedArrivalTime z (j+1)/K (z j).2).toNNReal:ℝ) at v
    rw [Real.coe_toNNReal _ (div_pos (pos i) (pK _)).le,Real.coe_toNNReal _ (div_pos (pos j) (pK _)).le,marks] at v
    exact Nat.succ.inj (inc.injective ((div_left_inj' (pK _).ne').mp v))
  · exact (pointOfAtoms_eval (arrivalLabels z) (arrivalLocation K z) (arrival_locally_finite K pK H bound z) f).trans (by simp [labs])
end
end ExtremalQR.PointProcess
