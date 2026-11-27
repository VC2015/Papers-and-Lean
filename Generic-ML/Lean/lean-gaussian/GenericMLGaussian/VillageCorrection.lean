import GenericMLGaussian.VillageContrast

/-! A degrees-of-freedom factor may depend on the same observations as the
reported statistic. Tightness of the uncorrected statistic converts convergence
of the factor into an additive error, uniformly over the normal cutoffs. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace GenericML.Village
noncomputable section
local instance correctionConvexSpace {d : ℕ} : Convexity.ConvexSpace ℝ (E d) := Convexity.ConvexSpace.ofModule

private theorem cdfIncrement (z r : ℝ) (hr : 0<r) :
    normalCDF (z+r) ≤ normalCDF z + ballGaussianPerimeterConstant 1 * (2*r) := by
  let v : E 1 := PiLp.single 2 0 1
  let G := stdGaussian (E 1)
  have hv : ‖v‖=1 := by simp [v]
  have base (A : Set (E 1)) (_ : MeasurableSet A) (_ : Convexity.IsConvexSet ℝ A) :
      |G.real (id ⁻¹' A)-(stdGaussian _).real A| ≤ 0 := by simp [G]
  have hp := perturbProjection G id base v hv (fun x => inner ℝ v x-r) (2*r) (by linarith) z
  have bad : {w : E 1 | 2*r ≤ |(inner ℝ v w-r)-inner ℝ v (id w)|} = ∅ := by
    ext w
    simp [abs_of_pos hr,show 2*r>r by linarith]
  have pre : {w : E 1 | inner ℝ v w - r < z} = {w | inner ℝ v w < z+r} := by
    ext x; change inner ℝ v x-r < z ↔ inner ℝ v x < z+r; exact sub_lt_iff_lt_add
  rw [bad, measureReal_empty, pre, show G.real {w | inner ℝ v w < z+r} = _ from projectedCDF v hv (z+r)] at hp
  linarith [(abs_le.mp hp).2]

private theorem perturbScalar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) {η r : ℝ} (hr : 0<r)
    (near : ∀ z, |P.real {w | Y w < z} - normalCDF z| ≤ η) (z : ℝ) :
    |P.real {w | X w < z} - normalCDF z| ≤
      η + ballGaussianPerimeterConstant 1*(2*r) + P.real {w | r < |X w - Y w|} := by
  let bad := {w | r < |X w-Y w|}
  have incl (S T : Ω → ℝ) (c : ℝ) (sym : ∀ w, |S w-T w| = |X w-Y w|) :
      {w | S w < c} ⊆ {w | T w < c+r} ∪ bad := by
    intro w h
    by_cases hb : w ∈ bad
    · exact Or.inr hb
    · left
      have e : |X w-Y w| ≤ r := le_of_not_gt hb
      rw [←sym w] at e
      change T w < c+r
      change S w < c at h
      linarith [(abs_le.mp e).1]
  have u := (measureReal_mono (μ:=P) (incl X Y z (fun _ => rfl))).trans (measureReal_union_le _ _)
  have l := (measureReal_mono (μ:=P) (incl Y X (z-r) (fun _ => abs_sub_comm _ _))).trans (measureReal_union_le _ _)
  have q := cdfIncrement (z-r) r hr
  rw [sub_add_cancel] at l q
  change |P.real {w | X w < z} - normalCDF z| ≤ η + ballGaussianPerimeterConstant 1*(2*r) + P.real bad
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (near (z-r))).1],
    by linarith [(abs_le.mp (near (z+r))).2,cdfIncrement z r hr]⟩

/-- On arbitrary varying probability spaces, multiplication by a factor tending
to one in probability preserves the uniform normal approximation in (R1). -/
theorem degreesOfFreedomR1 {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (Y k : ∀ i, Ω i → ℝ) (mY : ∀ i, Measurable (Y i))
    (reference : ∀ e > 0, ∀ᶠ i in l, ∀ z, |(P i).real {w | Y i w < z} - normalCDF z| ≤ e)
    (correction : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (P i).real {w | t < |k i w - 1|} ≤ p) :
    ∀ e > 0, ∀ᶠ i in l, ∀ z, |(P i).real {w | k i w * Y i w < z} - normalCDF z| ≤ e := by
  intro e he
  let p := e/6
  have hp : 0 < p := by dsimp [p]; linarith
  let B := ballGaussianPerimeterConstant 1
  let r := p/(2*(|B|+1))
  have hr : 0 < r := div_pos hp (by positivity)
  have hBr : B*(2*r) ≤ p := by
    have hm : r*(2*(|B|+1)) = p := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) hr.le]
  obtain ⟨M,hM,tail⟩ := referenceTail p hp
  filter_upwards [reference p hp,correction (r/M) (div_pos hr hM) p hp] with i near small
  intro z
  have large := tail (P i) (Y i) (mY i) p near
  have incl : {w | r < |k i w * Y i w-Y i w|} ⊆
      {w | r/M < |k i w-1|} ∪ {w | M < |Y i w|} := by
    intro w hw
    by_contra! hh
    have h₁ : |k i w-1| ≤ r/M := le_of_not_gt (fun h => hh (Or.inl h))
    have h₂ : |Y i w| ≤ M := le_of_not_gt (fun h => hh (Or.inr h))
    change r < |k i w*Y i w-Y i w| at hw
    rw [show k i w*Y i w-Y i w = (k i w-1)*Y i w by ring, abs_mul] at hw
    exact (not_lt_of_ge ((mul_le_mul h₁ h₂ (abs_nonneg _) (div_nonneg hr.le hM.le)).trans_eq
      (div_mul_cancel₀ _ hM.ne'))) hw
  have h := (measureReal_mono (μ:=P i) incl).trans (measureReal_union_le _ _)
  have bound := perturbScalar (P i) (fun w => k i w * Y i w) (Y i) hr near z
  change ballGaussianPerimeterConstant 1*(2*r) ≤ p at hBr
  dsimp only [p] at *
  linarith only [bound,hBr,h,large,small]


/-- A correction applied directly to the sandwich covariance multiplies the
standard error by its square root. Its reciprocal multiplies the statistic. -/
theorem correctedSandwichR1 {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (Y k : ∀ i, Ω i → ℝ) (mY : ∀ i, Measurable (Y i))
    (reference : ∀ e > 0, ∀ᶠ i in l, ∀ z, |(P i).real {w | Y i w < z} - normalCDF z| ≤ e)
    (correction : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (P i).real {w | t < |k i w - 1|} ≤ p) :
    ∀ e > 0, ∀ᶠ i in l, ∀ z,
      |(P i).real {w | Y i w / Real.sqrt (k i w) < z} - normalCDF z| ≤ e := by
  let F : ℝ → ℝ := fun x => (Real.sqrt x)⁻¹
  have unit : F 1 = 1 := by simp [F]
  have cont : ContinuousAt F 1 := Real.continuous_sqrt.continuousAt.inv₀ (by simp)
  have small : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (P i).real {w | t < |F (k i w) - 1|} ≤ p := by
    intro t ht p hp
    obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp cont t ht
    filter_upwards [correction (δ/2) (half_pos hδ) p hp] with i hi
    apply (measureReal_mono (μ:=P i) ?_).trans hi
    intro w hw
    change t < |F (k i w)-1| at hw
    change δ/2 < |k i w - 1|
    by_contra! below
    have h := near (show dist (k i w) 1 < δ by rw [Real.dist_eq]; linarith)
    rw [unit, Real.dist_eq] at h
    exact (not_lt_of_ge hw.le) h
  have bound := degreesOfFreedomR1 P Y (fun i w => F (k i w)) mY reference small
  simpa only [F,div_eq_inv_mul] using bound

end
end GenericML.Village
