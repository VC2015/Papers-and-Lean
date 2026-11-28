import ExtremalQR.ConditionalArrivalLaw

/-! Equality of the projected criterion laws identifies their joint law.
We use the same exponential spacings and marks for all coordinates, as
required for the finite collection of coefficients in (9.35). -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical RealInnerProductSpace
namespace ExtremalQR.PointProcess
noncomputable section

private theorem firstSum_inner {D V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : ℝ → D → V) (n : ℕ) (a : ℝ) (z : Fin (n+1) → ℝ × D) (v : V) :
    firstArrivalSum (fun s x => ⟪g s x, v⟫) n a z = ⟪firstArrivalSum g n a z, v⟫ := by
  induction n generalizing a with
  | zero => simp [firstArrivalSum]
  | succ n ih => simp only [firstArrivalSum,inner_add_left,ih]

/-- On each possible window size, the *joint* law of the sums of a bounded
vector of weights agrees for marked arrivals and uniform Poisson locations.
The weights may have arbitrary measurable dependence on the mark. -/
theorem conditional_joint_arrival_law {D V : Type*} [MeasurableSpace D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure D) [IsProbabilityMeasure ν]
    (a T : ℝ) (ha : a < T) (n : ℕ) (g : ℝ → D → V) (mg : Measurable (Function.uncurry g))
    (cg : ∀ x, Continuous fun u => g u x) (H : ℝ) (hg : ∀ s x, ‖g s x‖ ≤ H) :
    ((Measure.pi (fun _ : Fin (n+1) => (expMeasure 1).prod ν)).restrict (sizeEvent a T n)).map
      (firstArrivalSum g n a) =
    (ENNReal.ofReal (poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n) •
      Measure.pi (fun _ : Fin n => windowLocation ν a T)).map
        (fun z => ∑ i, g (z i).1 (z i).2) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  letI : IsProbabilityMeasure (cond volume (Ioc a T)) := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  letI : IsProbabilityMeasure (windowLocation ν a T) := by unfold windowLocation; infer_instance
  let L := (Measure.pi (fun _ : Fin (n+1) => (expMeasure 1).prod ν)).restrict (sizeEvent a T n)
  let R := ENNReal.ofReal (poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n) •
    Measure.pi (fun _ : Fin n => windowLocation ν a T)
  let X := firstArrivalSum g n a
  let Y := fun z : Fin n → ℝ × D => ∑ i, g (z i).1 (z i).2
  have mX : Measurable X := (measurable_firstSum g mg n).comp (measurable_const.prodMk measurable_id)
  have mY : Measurable Y := Finset.measurable_sum _ (fun i _ => mg.comp (measurable_pi_apply i))
  letI : IsFiniteMeasure R := by
    constructor; simp [R,Measure.smul_apply,ENNReal.ofReal_lt_top]
  change L.map X = R.map Y
  apply Measure.ext_of_charFun
  funext v
  let pr := fun x : V => ⟪x, v⟫
  have pc : Continuous pr := continuous_id.inner continuous_const
  have eq := conditional_arrival_sum_law ν a T ha n (fun s x => pr (g s x))
    (pc.measurable.comp mg) (fun x => pc.comp (cg x)) (H*‖v‖)
    (fun s x => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg s x) (norm_nonneg _)))
  have proj : L.map (pr ∘ X) = R.map (pr ∘ Y) := by
    have left : firstArrivalSum (fun s x => pr (g s x)) n a = pr ∘ X :=
      funext fun z => firstSum_inner g n a z v
    rw [left] at eq
    simpa only [L,R,pr,Y,Function.comp_def,sum_inner] using eq
  have ef (μ : Measure V) : charFun μ v = charFun (μ.map pr) 1 := by
    rw [charFun_apply,charFun_apply_real,integral_map pc.measurable.aemeasurable]
    · simp only [Complex.ofReal_one,one_mul,pr]
    · exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
  rw [ef,ef (R.map Y),Measure.map_map pc.measurable mX,Measure.map_map pc.measurable mY,proj]

end
end ExtremalQR.PointProcess
