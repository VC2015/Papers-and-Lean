import GenericMLGaussian.PaperD1
import GenericMLGaussian.TrainingKernel

/-! Lemma D.1 for random training samples. The conditional evaluation row law
is an iid product on regular training samples. An arbitrary measurable
extension of the statistic can be used on singular samples. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology Matrix.Norms.L2Operator
open scoped Matrix.Norms.Elementwise
namespace GenericML.GaussianOLS
open MatrixStudentization GaussianOLSMoments
noncomputable section
local instance trainingConvexSpace {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

def samplePair {d n : ℕ} (w : rowSample d n) := estimatedPair (empirical n (fun i x => x i) w)

def singularSample {d n : ℕ} : Set (rowSample d n) :=
  {w | (samplePair w).1.det = 0} ∪ {w | (sandwich (samplePair w)).det = 0}

def relativeError {d n : ℕ} (P : Measure (Obs d)) (w : rowSample d n) : ℝ :=
  dist (1 : Mat d) (sandwich (samplePair w) * (sandwich (estimatedPair (population P)))⁻¹)

local instance sampleLaw_prob {d n : ℕ} (P : Measure (Obs d)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (sampleLaw n P) := by
  unfold sampleLaw
  infer_instance

private theorem idRows {d n : ℕ} (P : Measure (Obs d)) [IsProbabilityMeasure P] :
    ∀ i : Fin n, IdentDistrib (fun w : rowSample d n => w i) id (sampleLaw n P) P :=
  fun i => ⟨(measurable_pi_apply i).aemeasurable,aemeasurable_id,by
    rw [Measure.map_id]
    exact (measurePreserving_eval (fun _ : Fin n => P) i).map_eq⟩

private theorem indRows {d n : ℕ} (P : Measure (Obs d)) [IsProbabilityMeasure P] :
    iIndepFun (fun (i : Fin n) (w : rowSample d n) => w i) (sampleLaw n P) :=
  iIndepFun_pi (X:=fun _ => id) (fun _ => aemeasurable_id)

theorem uniformRegularCovariance (d : ℕ) {δ c C : ℝ} (hδ : 0<δ) (hc : 0<c)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ n in atTop, ∀ r : RegularLaw d δ c C,
      (sampleLaw n r.law).real {w | e ≤ relativeError r.law w} ≤ p := by
  obtain ⟨N,hN⟩ := relativeSandwich_concentrate d (C:=C) hδ hc he hp
  filter_upwards [eventually_ge_atTop N] with n hn
  intro r
  have w := euclidPrimitiveWeight r.law hδ r.iy r.ix r.moment
  exact hN n hn r.law (sampleLaw n r.law) (fun i x => x i) (idRows _)
    (fun _ _ h => (indRows _).indepFun h) w.1 w.2 r.gramLower r.meatLower

/-- A fixed neighborhood of the identity consists of nonsingular matrices.
The estimated Gram and sandwich are therefore nonsingular with uniformly
high probability. -/
theorem uniformRegularNonsingular (d : ℕ) {δ c C : ℝ} (hδ : 0<δ) (hc : 0<c)
    (p : ℝ) (hp : 0<p) :
    ∀ᶠ n in atTop, ∀ r : RegularLaw d δ c C, (sampleLaw n r.law).real singularSample ≤ p := by
  let U := {A : Mat d | A.det ≠ 0}
  have openU : IsOpen U := isOpen_ne.preimage continuous_id.matrix_det
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.1 openU 1 (by simp [U])
  have half : 0<p/2 := by positivity
  obtain ⟨N,hN⟩ := singularGram_concentrate d (C:=C) hδ hc half
  filter_upwards [eventually_ge_atTop N,uniformRegularCovariance d (C:=C) hδ hc e (p/2) he half]
    with n hn rel
  intro r
  have wr := euclidPrimitiveWeight r.law hδ r.iy r.ix r.moment
  have hg := hN n hn r.law (sampleLaw n r.law) (fun i x => x i) (idRows _)
    (fun _ _ h => (indRows _).indepFun h) wr.1 wr.2 r.gramLower
  have inc : {w : rowSample d n | (sandwich (samplePair w)).det = 0} ⊆
      {w | e ≤ relativeError r.law w} := by
    intro w hw
    by_contra small
    have hlt : relativeError r.law w < e := lt_of_not_ge (fun h => small h)
    have ok := hball (show sandwich (samplePair w) * (sandwich (estimatedPair (population r.law)))⁻¹
        ∈ Metric.ball (1 : Mat d) e by
      rw [Metric.mem_ball,dist_comm]
      exact hlt)
    exact ok (by rw [Matrix.det_mul,show (sandwich (samplePair w)).det = 0 from hw,zero_mul])
  have meat := (measureReal_mono (μ:=sampleLaw n r.law) inc).trans (rel r)
  have union := measureReal_union_le (μ:=sampleLaw n r.law)
    {w : rowSample d n | (samplePair w).1.det = 0} {w | (sandwich (samplePair w)).det = 0}
  change (sampleLaw n r.law).real {w : rowSample d n | (samplePair w).1.det=0} ≤ p/2 at hg
  unfold singularSample
  linarith

private theorem changeOnExceptional {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → E) (bad : Set Ω) (agree : ∀ ω ∉ bad, X ω = Y ω)
    (A : Set E) :
    |μ.real (X ⁻¹' A)-μ.real (Y ⁻¹' A)| ≤ μ.real bad := by
  have inc {F G : Ω → E} (h : ∀ ω ∉ bad, F ω = G ω) : F ⁻¹' A ⊆ G ⁻¹' A ∪ bad := by
    intro ω hω
    by_cases b : ω ∈ bad
    · exact Or.inr b
    · exact Or.inl (by change G ω ∈ A; rw [← h ω b]; exact hω)
  have upper := (measureReal_mono (μ:=μ) (inc agree)).trans (measureReal_union_le _ _)
  have lower := (measureReal_mono (μ:=μ) (inc (fun ω h => (agree ω h).symm))).trans
    (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

section Training
variable {d : ℕ} {δ c C : ℝ} {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (n : ι → ℕ) (hn : Tendsto n l atTop)
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : ∀ i, Kernel (Ω i) (rowSample d (n i))) [∀ i, IsMarkovKernel (κ i)]
    (reg : ∀ i, Set (Ω i)) (hreg : ∀ i, MeasurableSet (reg i))
    (rare : ∀ p : ℝ, 0<p → ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ p)

include hn hreg rare

/-- Both conditional and unconditional Gaussian conclusions of Lemma D.1 for
the actual measurable coefficient statistic and an arbitrary training kernel.
The product-law identity is precisely conditional iid sampling. -/
theorem paperD1Gaussian (hδ : 0<δ) (hc : 0<c) (hC : 0≤C) (b : Bool)
    (T : ∀ i, Ω i × rowSample d (n i) → EuclideanSpace ℝ (Fin d))
    (hT : ∀ i, Measurable (T i))
    (data : ∀ i t, t ∈ reg i → ∃ r : RegularLaw d δ c C,
      κ i t = sampleLaw (n i) r.law ∧ ∀ w ∉ singularSample,
        T i (t,w) = coefficientStatistic b r.law (fun j x => x j) w)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (μ i).real {t | ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧
        Convexity.IsConvexSet ℝ A ∧ e < |(κ i t).real ((fun w => T i (t,w)) ⁻¹' A) -
          (stdGaussian _).real A|} ≤ p ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → Convexity.IsConvexSet ℝ A →
        |((trainingStatisticKernel (κ i) (T i)) ∘ₘ μ i).real A-(stdGaussian _).real A| ≤ e := by
  let D := {A : Set (EuclideanSpace ℝ (Fin d)) // MeasurableSet A ∧ Convexity.IsConvexSet ℝ A}
  let q := fun i => trainingStatisticKernel (κ i) (T i)
  letI : ∀ i, IsMarkovKernel (q i) := fun i => trainingStatistic_markov _ (hT i)
  have row : ∀ z : ℝ, 0<z → ∀ᶠ i in l, ∀ t ∈ reg i, ∀ A : D,
      |(q i t).real A.val - (stdGaussian _).real A.val| ≤ z := by
    intro z hz
    have hz2 : 0<z/2 := by positivity
    filter_upwards [hn.eventually (uniformRegularGaussian d hδ hc hC b hz2),
      hn.eventually (uniformRegularNonsingular d (C:=C) hδ hc _ hz2)] with i gi si
    intro t ht A
    obtain ⟨r,id,agree⟩ := data i t ht
    rw [show (q i t).real A.val = (κ i t).real ((fun w => T i (t,w)) ⁻¹' A.val) from
      trainingStatistic_real _ (hT i) t A.property.1,id]
    have diff := (changeOnExceptional (sampleLaw (n i) r.law) _ _ _ agree A.val).trans (si r)
    have gauss := gi r A.val A.property.1 A.property.2
    exact (abs_sub_le _ _ _).trans (by linarith)
  have all := trainingKernelLimit μ q (fun A : D => A.val) (fun A => A.property.1)
    (fun A => (stdGaussian _).real A.val) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    reg hreg rare row e p he hp
  filter_upwards [all] with i hi
  refine ⟨(measureReal_mono (μ:=μ i) ?_).trans hi.1, fun A mA cA => hi.2 ⟨A,mA,cA⟩⟩
  rintro t ⟨A,mA,cA,fail⟩
  refine ⟨⟨A,mA,cA⟩,?_⟩
  simpa only [q,trainingStatistic_real _ (hT i) t mA] using fail

/-- Conditional and unconditional tails of the actual relative covariance
error for each positive threshold. -/
theorem paperD1Covariance (hδ : 0<δ) (hc : 0<c)
    (T : ∀ i, Ω i × rowSample d (n i) → ℝ) (hT : ∀ i, Measurable (T i))
    (data : ∀ i t, t ∈ reg i → ∃ r : RegularLaw d δ c C,
      κ i t = sampleLaw (n i) r.law ∧ ∀ w ∉ singularSample, T i (t,w) = relativeError r.law w)
    (threshold e p : ℝ) (hthr : 0<threshold) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (μ i).real {t | e < (κ i t).real {w | threshold ≤ T i (t,w)}} ≤ p ∧
      ((trainingStatisticKernel (κ i) (T i)) ∘ₘ μ i).real (Ici threshold) ≤ e := by
  let q := fun i => trainingStatisticKernel (κ i) (T i)
  letI : ∀ i, IsMarkovKernel (q i) := fun i => trainingStatistic_markov _ (hT i)
  have row : ∀ z : ℝ, 0<z → ∀ᶠ i in l, ∀ t ∈ reg i, ∀ _ : Unit,
      |(q i t).real (Ici threshold) - 0| ≤ z := by
    intro z hz
    have hz2 : 0<z/2 := by positivity
    filter_upwards [hn.eventually (uniformRegularCovariance d (C:=C) hδ hc _ _ hthr hz2),
      hn.eventually (uniformRegularNonsingular d (C:=C) hδ hc _ hz2)] with i gi si
    intro t ht _
    obtain ⟨r,id,agree⟩ := data i t ht
    rw [show (q i t).real (Ici threshold) =
      (κ i t).real ((fun w => T i (t,w)) ⁻¹' Ici threshold) from
      trainingStatistic_real _ (hT i) t measurableSet_Ici,id,sub_zero,abs_of_nonneg measureReal_nonneg]
    have diff := (changeOnExceptional (sampleLaw (n i) r.law) _ _ _ agree (Ici threshold)).trans (si r)
    have cov : (sampleLaw (n i) r.law).real ((relativeError r.law) ⁻¹' Ici threshold) ≤ z/2 := gi r
    exact (sub_le_iff_le_add.mp (le_of_abs_le diff)).trans (by linarith)
  have all := trainingKernelLimit μ q (fun _ : Unit => Ici threshold) (fun _ => measurableSet_Ici)
    (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) reg hreg rare row e p he hp
  filter_upwards [all] with i hi
  have mu := hi.2 ()
  rw [sub_zero,abs_of_nonneg measureReal_nonneg] at mu
  refine ⟨(measureReal_mono (μ:=μ i) ?_).trans hi.1,mu⟩
  intro t fail
  refine ⟨(),?_⟩
  change e < |(q i t).real (Ici threshold) - 0|
  rw [show (q i t).real (Ici threshold) = (κ i t).real ((fun w => T i (t,w)) ⁻¹' Ici threshold) from
    trainingStatistic_real _ (hT i) t measurableSet_Ici,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact fail
end Training
end
end GenericML.GaussianOLS
