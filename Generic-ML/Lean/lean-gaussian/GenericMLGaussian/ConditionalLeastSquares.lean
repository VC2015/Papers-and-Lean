import GenericMLGaussian.WeakConvex
import GenericMLGaussian.ConvexApproximation

/-! Uniform convex approximation of statistics on varying probability spaces.
The index can encode the sample size and the regular conditional row law.
The spaces supporting the observations may change with this index. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace GenericML.GaussianOLS
noncomputable section
local instance convexSpaceConditionalLeastSquares {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

abbrev rowLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → E) (hW : AEMeasurable W μ) :
    ProbabilityMeasure E := ⟨μ.map W, μ.isProbabilityMeasure_map hW⟩

section Array
variable {d : ℕ} {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (W : ∀ i, Ω i → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, AEMeasurable (W i) (μ i))

/-- A weak Gaussian limit yields a uniform convex-set limit after a perturbation
that vanishes in probability on the same evaluation sample. -/
theorem studentizedConvexLimit (T : ∀ i, Ω i → EuclideanSpace ℝ (Fin d))
    (weak : Tendsto (fun i => rowLaw (μ i) (W i) (hw i)) l
      (𝓝 (⟨stdGaussian _,inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))))
    (small : ∀ r p : ℝ, 0 < r → 0 < p → ∀ᶠ i in l,
      (μ i).real {ω | r ≤ dist (W i ω) (T i ω)} ≤ p) (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in l, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Convexity.IsConvexSet ℝ A →
      |(μ i).real (T i ⁻¹' A) - (stdGaussian _).real A| < e := by
  let K := ballGaussianPerimeterConstant d
  have hK : 0 ≤ K := by unfold K ballGaussianPerimeterConstant; positivity
  let r := e/(4*(1+K))
  have hr : 0 < r := by dsimp [r]; positivity
  have key : (1+K)*r=e/4 := by
    dsimp [r]
    field_simp [show 1+K≠0 by linarith]
  have p : 0 < e/4 := by positivity
  filter_upwards [weakGaussianUniformConvex _ weak _ p,small r _ hr p] with i hi hs
  intro A hm hc
  have h (B : Set (EuclideanSpace ℝ (Fin d))) (mb : MeasurableSet B)
      (cb : Convexity.IsConvexSet ℝ B) :
      |(μ i).real (W i ⁻¹' B) - (stdGaussian _).real B| ≤ e/4 := by
    have b := (hi B mb cb).le
    change |((μ i).map (W i)).real B - (stdGaussian _).real B| ≤ _ at b
    simpa only [Measure.real,Measure.map_apply_of_aemeasurable (hw i) mb] using b
  apply (perturbConvexGaussian (μ i) (W i) (T i) _ h r hr A hm hc).trans_lt
  change e/4 + K*r + _ < e
  linarith

/-- The Gaussian mass of balls tends to one. Therefore the normalized score
sums are tight along every sequence of regular conditional laws. -/
theorem weakGaussianTight
    (weak : Tendsto (fun i => rowLaw (μ i) (W i) (hw i)) l
      (𝓝 (⟨stdGaussian _,inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))))
    (p : ℝ) (hp : 0 < p) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l, (μ i).real {ω | R ≤ ‖W i ω‖} < p := by
  let E := EuclideanSpace ℝ (Fin d)
  let G : Measure E := stdGaussian _
  let B (k : ℕ) := Metric.ball (0:E) (k:ℝ)
  have inc : Monotone B := fun _ _ h => Metric.ball_subset_ball (by exact_mod_cast h)
  have exhaust : (⋃ k, B k) = univ := Metric.iUnion_ball_nat _
  have conv := tendsto_measure_iUnion_atTop (μ:=G) inc
  rw [exhaust, measure_univ] at conv
  have realconv := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp conv
  have hball : ∀ᶠ k : ℕ in atTop, 1-p/2 < G.real (B k) := by
    apply realconv.eventually_const_lt
    simp only [ENNReal.toReal_one]
    linarith
  obtain ⟨k,hk,nonzero⟩ := (hball.and (eventually_ge_atTop 1)).exists
  refine ⟨k,by exact_mod_cast (show 0<k by omega),?_⟩
  filter_upwards [weakGaussianUniformConvex _ weak (p/2) (by positivity)] with i hi
  have bd := (abs_lt.mp (hi (B k) Metric.isOpen_ball.measurableSet (ball_zero_isConvexSet k))).1
  set ν := rowLaw (μ i) (W i) (hw i)
  have eq : (μ i).real {ω | (k:ℝ) ≤ ‖W i ω‖} = ν.toMeasure.real (B k)ᶜ := by
    change _ = ((μ i).map (W i)).real (B k)ᶜ
    simp only [Measure.real,Measure.map_apply_of_aemeasurable (hw i)
      (show MeasurableSet (B k)ᶜ from Metric.isOpen_ball.measurableSet.compl)]
    congr 2
    ext ω
    simp [B,Metric.mem_ball]
  rw [eq,measureReal_compl Metric.isOpen_ball.measurableSet,probReal_univ]
  change -(p/2) < ν.toMeasure.real (B k) - G.real (B k) at bd
  linarith
/-- A fitted multiplier may be dependent on the score and may be defined
arbitrarily on singular samples. Tightness and the multiplier and singularity
bounds suffice for a coupled approximation. -/
theorem perturbationTendsToZero (T : ∀ i, Ω i → EuclideanSpace ℝ (Fin d))
    (weak : Tendsto (fun i => rowLaw (μ i) (W i) (hw i)) l
      (𝓝 (⟨stdGaussian _,inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))))
    (bad : ∀ i, Set (Ω i)) (err : ∀ i, Ω i → ℝ)
    (dom : ∀ i ω, ω ∉ bad i → dist (W i ω) (T i ω) ≤ err i ω * ‖W i ω‖)
    (rare : ∀ p : ℝ, 0 < p → ∀ᶠ i in l, (μ i).real (bad i) ≤ p)
    (consistent : ∀ q p : ℝ, 0 < q → 0 < p →
      ∀ᶠ i in l, (μ i).real {ω | q ≤ err i ω} ≤ p)
    (r p : ℝ) (hr : 0 < r) (hp : 0 < p) :
    ∀ᶠ i in l, (μ i).real {ω | r ≤ dist (W i ω) (T i ω)} ≤ p := by
  have hthird : 0 < p/3 := by positivity
  obtain ⟨R,hR,hbound⟩ := weakGaussianTight μ W hw weak _ hthird
  filter_upwards [hbound,rare _ hthird,consistent (r/R) _ (div_pos hr hR) hthird]
    with i hW hb hE
  have inc : {ω | r ≤ dist (W i ω) (T i ω)} ⊆
      (bad i ∪ {ω | r/R ≤ err i ω}) ∪ {ω | R ≤ ‖W i ω‖} := by
    intro ω hω
    by_contra no
    have nb : ω ∉ bad i := fun h => no (Or.inl (Or.inl h))
    have errlt : err i ω < r/R := lt_of_not_ge (fun h => no (Or.inl (Or.inr h)))
    have nlt : ‖W i ω‖ ≤ R := (lt_of_not_ge (fun h => no (Or.inr h))).le
    by_cases z : ‖W i ω‖ = 0
    · have zero := dom i ω nb
      rw [z,mul_zero] at zero
      exact (not_lt_of_ge hω) (zero.trans_lt hr)
    · have lt := mul_lt_mul_of_pos_right errlt (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
      have le := mul_le_mul_of_nonneg_left nlt (div_pos hr hR).le
      rw [div_mul_cancel₀ _ hR.ne'] at le
      exact (not_lt_of_ge hω) ((dom i ω nb).trans_lt (lt.trans_le le))
  have b := (measureReal_mono (μ:=μ i) inc).trans (measureReal_union_le _ _)
  linarith [measureReal_union_le (μ:=μ i) (bad i) {ω | r/R ≤ err i ω}]

end Array

/-- The row law and even the space supporting a row may vary with the sample
size. A counterexample to uniformity would choose a failing row at every
sample size where the common bound fails. -/
theorem uniformFromSelections {R : ℕ → Type*} [∀ n, Nonempty (R n)]
    (good : ∀ n, R n → Prop) (hs : ∀ s : (n : ℕ) → R n, ∀ᶠ n in atTop, good n (s n)) :
    ∀ᶠ n in atTop, ∀ r, good n r := by
  classical
  let pick (n : ℕ) : R n := if h : ∃ r, ¬good n r then Classical.choose h else Classical.ofNonempty
  filter_upwards [hs pick] with n h
  intro r
  by_contra no
  have ex : ∃ r, ¬good n r := ⟨r,no⟩
  exact (Classical.choose_spec ex) (by simpa only [pick,dif_pos ex] using h)

end
end GenericML.GaussianOLS
