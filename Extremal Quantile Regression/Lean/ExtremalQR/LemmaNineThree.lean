import ExtremalQR.CountTopology
import ExtremalQR.OpenCountMeasurable
open Filter Set MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
private theorem count_integrable_of_finite {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C : Ω → ℕ)
    (mc : Measurable C) (hf : (∫⁻ w, (C w : ℝ≥0∞) ∂P) < ∞) : Integrable (fun w => (C w:ℝ)) P := by
  refine ⟨((measurable_of_countable (fun v : ℕ => (v:ℝ))).comp mc).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun w => Nat.cast_nonneg (C w)))]
  simpa using hf

private theorem real_expected_count {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C : Ω → ℕ)
    (mc : Measurable C) :
    (∫ w, (C w:ℝ) ∂P) = (∫⁻ w, (C w:ℝ≥0∞) ∂P).toReal := by
  simpa using integral_toReal ((measurable_of_countable (fun a : ℕ => (a:ℝ≥0∞))).comp mc).aemeasurable
    (ae_of_all P (fun w => (ENNReal.natCast_ne_top (C w)).lt_top))

/-- Lemma 9.3. Convergence of void probabilities and first moments on the
paper's basis implies weak convergence of laws on the space of point
measures with the vague topology. Only the target is required to be
simple. Expected counts are extended integrals with finite limits. -/
theorem lemma_9_3 {E Ω Ω' : Type*} [Nonempty E] [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω') (X : ℕ → Ω → VaguePointMeasure E) (Y : Ω' → VaguePointMeasure E)
    (mX : ∀ n, Measurable (X n)) (mY : Measurable Y) (simple : ∀ᵐ w ∂Q.toMeasure, (Y w).Simple)
    (B : Set (Set E)) (base : IsTopologicalBasis B) (compact : ∀ A ∈ B, IsCompact (closure A))
    (union : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B) (_inter : ∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B)
    (_boundary : ∀ A ∈ B, ∀ᵐ w ∂Q.toMeasure, (Y w).count (frontier A) = 0)
    (void : ∀ A ∈ B, Tendsto (fun n => P.toMeasure.real {w | (X n w).count A = 0}) atTop (𝓝 (Q.toMeasure.real {w | (Y w).count A = 0})))
    (finite : ∀ A ∈ B, (∫⁻ w, ((Y w).count A : ℝ≥0∞) ∂Q) < ∞)
    (mean : ∀ A ∈ B, Tendsto (fun n => ∫⁻ w, ((X n w).count A : ℝ≥0∞) ∂P) atTop (𝓝 (∫⁻ w, ((Y w).count A : ℝ≥0∞) ∂Q))) :
    Tendsto (fun n => P.map (mX n).aemeasurable) atTop (𝓝 (Q.map mY.aemeasurable)) := by
  classical
  letI := vague_hereditarily_lindelof B base compact union
  have mC (A) (ha : A ∈ B) := VaguePointMeasure.measurable_open_count A (base.isOpen ha) (compact _ ha)
  have mx n A (ha : A ∈ B) := (mC A ha).comp (mX n)
  have my A (ha : A ∈ B) := (mC A ha).comp mY
  have ix A (ha : A ∈ B) : ∀ᶠ n in atTop, Integrable (fun w => ((X n w).count A:ℝ)) P.toMeasure :=
    ((mean A ha).eventually_lt_const (finite A ha)).mono fun n h => count_integrable_of_finite _ _ (mx n A ha) h
  have iy A (ha : A ∈ B) := count_integrable_of_finite Q.toMeasure _ (my A ha) (finite A ha)
  have means A (ha : A ∈ B) : Tendsto (fun n => ∫ w, ((X n w).count A:ℝ) ∂P) atTop (𝓝 (∫ w, ((Y w).count A:ℝ) ∂Q)) := by
    have a n := real_expected_count P.toMeasure (fun w => (X n w).count A) (mx n A ha)
    have b := real_expected_count Q.toMeasure (fun w => (Y w).count A) (my A ha)
    simp only [a,b]
    exact (ENNReal.tendsto_toReal (finite A ha).ne).comp (mean A ha)
  apply VaguePointMeasure.weak_of_integral_vectors
  intro s
  have obs := VaguePointMeasure.measurable_tests s
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have law := compact_test_law P.toMeasure Q.toMeasure X Y mX mY B base compact union mx my ix iy means
    (fun k O ho => resnick_joint_counts P.toMeasure Q.toMeasure X Y simple B base compact union mx my ix iy void means O ho)
    (fun i : s => i.1) f
  have read (μ : ProbabilityMeasure (VaguePointMeasure E)) :
      (∫ v, f v ∂(μ.map obs.aemeasurable)) = ∫ ν, f (observe VaguePointMeasure.eval s ν) ∂μ :=
    integral_map obs.aemeasurable f.continuous.aestronglyMeasurable
  have mf := f.continuous.measurable.comp obs
  have a (n : ℕ) : (∫ v, f v ∂((P.map (mX n).aemeasurable).map obs.aemeasurable)) =
      ∫ w, f (fun j : s => (X n w).eval j.1) ∂P :=
    (read _).trans (integral_map (mX n).aemeasurable mf.aestronglyMeasurable)
  have b : (∫ v, f v ∂((Q.map mY.aemeasurable).map obs.aemeasurable)) =
      ∫ w, f (fun j : s => (Y w).eval j.1) ∂Q :=
    (read _).trans (integral_map mY.aemeasurable mf.aestronglyMeasurable)
  simp only [a,b]
  exact law
end
end ExtremalQR.PointProcess
