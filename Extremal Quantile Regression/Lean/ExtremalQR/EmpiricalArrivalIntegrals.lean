import ExtremalQR.PoissonCriterionLaw
import Mathlib.Probability.ProductMeasure

/-! We remove the auxiliary uniform locations from the compact-window
limit by constructing them on a product probability space. In the
independent sampling case the intensity estimate alone gives the needed
void probabilities. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
namespace ExtremalQR.PointProcess
noncomputable section

theorem iid_coordinates {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] :
    let Q := Measure.infinitePi (fun _ : ℕ => ν)
    let Y := fun (i : ℕ) (w : ℕ → E) => w i
    (∀ i, MeasurePreserving (Y i) Q ν) ∧ iIndepFun Y Q := by
  intro Q Y
  have marginal (i : ℕ) : MeasurePreserving (Y i) Q ν := by
    refine ⟨measurable_pi_apply i,?_⟩
    ext A mA
    rw [Measure.map_apply (measurable_pi_apply i) mA]
    have h := Measure.infinitePi_pi (fun _ : ℕ => ν) (s := {i}) (t := fun _ => A)
      (fun _ _ => mA)
    simpa only [Finset.coe_singleton,Set.singleton_pi,Finset.prod_singleton] using h
  refine ⟨marginal,iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro s B mB
  have eq : (⋂ i ∈ s, Y i ⁻¹' B i) = (s : Set ℕ).pi B := by ext w; simp [Y]
  rw [eq,Measure.infinitePi_pi _ mB]
  exact Finset.prod_congr rfl fun i hi => ((marginal i).measure_preimage (mB i hi).nullMeasurableSet).symm

theorem measurable_stoppedArrivalSum {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [AddCommMonoid V] [MeasurableSpace V] [MeasurableAdd₂ V] (g : ℝ → D → V)
    (mg : Measurable (Function.uncurry g)) (T : ℝ) (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) :
    Measurable (fun w => stoppedArrivalSum g T (fun i => Z i w)) := by
  let S := fun n w => markedArrivalTime (fun i => Z i w) (n+1)
  have ms (n) : Measurable (S n) := Finset.measurable_sum _ fun i _ => (mZ i).fst
  have mf (n) : Measurable (fun w => ∑ i ∈ Finset.range n, g (S i w) (Z i w).2) :=
    Finset.measurable_sum _ fun i _ => mg.comp ((ms i).prodMk (mZ i).snd)
  exact (measurable_from_prod_countable (f := fun p : Ω × ℕ =>
    ∑ i ∈ Finset.range p.2, g (S i p.1) (Z i p.1).2) mf).comp
      (measurable_id.prodMk (measurable_windowSize S ms T))

/-- Under the intensity and void estimates on marked sets, the sample
criterion integrals converge jointly to the sums up to T on the actual
exponential arrival process. No independent uniform reference sample
is required as an input. -/
theorem empirical_arrival_integrals {Ω Ω' D V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [TopologicalSpace D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    (P : Measure Ω) (R : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (ν : Measure D) [IsProbabilityMeasure ν] (A : ℕ → Ω' → ℝ × D) (mA : ∀ i, Measurable (A i))
    (ind : iIndepFun A R) (law : ∀ i, R.map (A i) = (expMeasure 1).prod ν)
    (T : ℝ) (hT : 0 < T)
    (Z : ℕ → ℕ → Ω → ℝ × D) (mZ : ∀ n i, Measurable (Z n i))
    (S : Set (Set (ℝ × D))) (meas : ∀ B ∈ S, MeasurableSet B) (empty : ∅ ∈ S)
    (union : ∀ B ∈ S, ∀ C ∈ S, B ∪ C ∈ S) (diff : ∀ B ∈ S, ∀ C ∈ S, B \ C ∈ S)
    (time : ℝ × D → ℝ) (slices : ∀ B ∈ S, ∀ a b, B ∩ (time ⁻¹' Ioc a b) ∈ S)
    (L : ℝ) (density : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      T*(windowLocation ν 0 T).real (time ⁻¹' Ioc a b) ≤ L*(b-a))
    (p : ℕ → Set (ℝ × D) → ℝ) (marg : ∀ B ∈ S, ∀ n i, P.real (Z n i ⁻¹' B) = p n B)
    (rate : ∀ B ∈ S, Tendsto (fun n : ℕ => (n:ℝ)*p n B) atTop (𝓝 (T*(windowLocation ν 0 T).real B)))
    (sampling : (∀ n, iIndepFun (Z n) P) ∨ (∀ B ∈ S, Tendsto (fun n => P.real (⋂ i ∈ Finset.range n, Z n i ⁻¹' Bᶜ))
      atTop (𝓝 (Real.exp (-(T*(windowLocation ν 0 T).real B))))))
    (W : Set (ℝ × D)) (admW : W ∈ S) (compact : IsCompact W) (within : W ⊆ time ⁻¹' Ioc 0 1)
    (basis : ∀ (x : W) (O : Set W), O ∈ 𝓝 x → ∃ B ∈ S,
      B ⊆ W ∧ ((Subtype.val ⁻¹' B : Set W) ∈ 𝓝 x) ∧ (Subtype.val ⁻¹' B : Set W) ⊆ O)
    (g : ℝ → D → V) (mg : Measurable (Function.uncurry g)) (cg : ∀ x, Continuous fun t => g t x)
    (cont : ContinuousOn (Function.uncurry g) W) (off : ∀ x ∉ W, g x.1 x.2 = 0)
    (f : V →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, f (windowSum (Z n) (Function.uncurry g) (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (stoppedArrivalSum g T (fun i => A i w)) ∂ R)) := by
  let r : ℝ≥0 := ⟨T,hT.le⟩
  let μ := windowLocation ν 0 T
  letI : IsProbabilityMeasure (cond volume (Ioc 0 T)) := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr hT).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  letI : IsProbabilityMeasure μ := by unfold μ windowLocation; infer_instance
  let Q := Measure.infinitePi (fun _ : ℕ => μ)
  let Y := fun (i : ℕ) (w : ℕ → ℝ × D) => w i
  obtain ⟨hy,iy⟩ := iid_coordinates μ
  obtain ⟨H,hH⟩ := (compact.image_of_continuousOn cont.norm).bddAbove
  have bound (t x) : ‖g t x‖ ≤ max H 0 := by
    by_cases h : (t,x) ∈ W
    · exact (hH (Set.mem_image_of_mem _ h)).trans (le_max_left _ _)
    · simp [off (t,x) h]
  have same := canonical_window_sum_law R Q ν A mA ind law T hT Y hy iy g mg cg (max H 0) bound
  have eq := congrArg (fun μ : Measure V => ∫ v, f v ∂μ) same
  dsimp only at eq
  rw [integral_map (measurable_stoppedArrivalSum g mg T A mA).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (measurable_windowSum (fun i => (hy i).measurable) mg).aemeasurable
      f.continuous.aestronglyMeasurable] at eq
  rw [eq]
  have void : ∀ B ∈ S, Tendsto (fun n => P.real (⋂ i ∈ Finset.range n, Z n i ⁻¹' Bᶜ))
      atTop (𝓝 (Real.exp (-(T*(windowLocation ν 0 T).real B)))) := by
    rcases sampling with iid | h
    · exact fun B hB => iid_window_void P Z mZ iid (meas B hB) _ (marg B hB) _ (rate B hB)
    · exact h
  exact compact_integrals_of_void_intensity P Q μ r Z mZ Y hy iy S meas empty union diff time slices L
    density p marg rate void W admW compact within basis _ mg cont off f

end
end ExtremalQR.PointProcess
