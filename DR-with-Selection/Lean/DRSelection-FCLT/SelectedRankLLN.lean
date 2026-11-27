import ScoreULLN
import EmpiricalRanks

/-! Uniform empirical selected ranks on a threshold interval. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Brackets

variable {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]

noncomputable def dataSet (X : ℕ → O → W) (D : Set W) (n : ℕ) (ω : O) : Set (Fin n) :=
  {i | X i.val ω ∈ D}

noncomputable def dataOutcome (X : ℕ → O → W) (Y : W → ℝ) (n : ℕ) (ω : O) : Fin n → ℝ :=
  fun i => Y (X i.val ω)

noncomputable def dataRank (X : ℕ → O → W) (D : Set W) (Y : W → ℝ) (n : ℕ) (ω : O) (y : ℝ) :=
  rank (indexLaw n) (dataSet X D n ω) (dataOutcome X Y n ω) y

theorem rank_integral (Q : Measure W) (D : Set W) (Y : W → ℝ) (y : ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) :
    (∫ w, marked (fun _ => 0) (fun _ => 1) D Y y w ∂Q) = rank Q D Y y := by
  classical
  have eq : marked (fun _ => 0) (fun _ => 1) D Y y = (lowerSet D Y y).indicator 1 := by
    funext w
    simp [marked,Set.indicator_apply,lowerSet]
  rw [eq]
  exact integral_indicator_one (hD.inter (measurableSet_le hY measurable_const))

omit [MeasurableSpace O] [MeasurableSpace W] in
theorem dataRank_average (X : ℕ → O → W) (D : Set W) (Y : W → ℝ) (n : ℕ) (ω : O) (y : ℝ) :
    dataRank X D Y n ω y = BracketULLN.average X (marked (fun _ => 0) (fun _ => 1) D Y y) n ω := by
  rw [dataRank,← rank_integral (indexLaw n) _ _ y
    (Set.toFinite _).measurableSet (measurable_of_countable _),integral_indexLaw]
  simp only [BracketULLN.average,dataSet,dataOutcome,marked,Set.mem_setOf_eq,zero_add]
  rw [Finset.sum_range]

/-- The rank approximation holds on a single almost-sure event for all
thresholds. The only outcome-law condition is the continuous-interval
bound on the selected strip mass. -/
theorem selected_rank_ulln (μ : Measure O) (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W) (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (iid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (D : Set W) (Y : W → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (M : ℝ) (hM : 0 ≤ M)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l)) :
    ∀ᵐ ω ∂μ, ∀ e > (0:ℝ), ∀ᶠ n in atTop, ∀ y ∈ Icc (0:ℝ) 1,
      |dataRank X D Y n ω y-rank P D Y y| < e := by
  let a := fun (_ : Fin 0 → ℝ) (_ : W) => (0:ℝ)
  let b := fun (_ : Fin 0 → ℝ) (_ : W) => (1:ℝ)
  have slln := uniform_score_strong_law μ P X ind iid law 0 a b D Y hD hY 0 1 M
    le_rfl zero_le_one hM
    (by intros; simp [a,b])
    (by intros; simp [b]) stripBound (fun _ => ⟨measurable_const,measurable_const⟩)
    (fun _ => ⟨integrable_const _,integrable_const _⟩)
  filter_upwards [slln] with ω hω
  intro e he
  filter_upwards [hω e he] with n hn
  intro y hy
  simpa only [a,b,rank_integral P D Y y hD hY, dataRank_average] using
    (hn 0 (fun i => Fin.elim0 i) y hy)

theorem rank_distance_bound (P : Measure W) [IsProbabilityMeasure P]
    (D : Set W) (Y : W → ℝ) (hD : MeasurableSet D) (hY : Measurable Y) (M : ℝ)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {y s : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    |rank P D Y y-rank P D Y s| ≤ M*|y-s| := by
  rcases le_total y s with h | h
  · have v := stripBound y s hy.1 h hs.2
    rw [strip_mass P D Y hD hY h] at v
    rw [abs_of_nonpos (sub_nonpos.mpr (rank_mono P D Y h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have v := stripBound s y hs.1 h hy.2
    rwa [strip_mass P D Y hD hY h,←abs_of_nonneg (sub_nonneg.mpr (rank_mono P D Y h)),
      ←abs_of_nonneg (sub_nonneg.mpr h)] at v

end DRSelection.FCLT.Brackets
