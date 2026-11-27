import GenericML.MedianTests

/-! The endpoint-median interval and the median of standardized errors in the
coverage remark of Appendix B. These arguments hold for each realization. -/
open GenericML.FiniteSplits GenericML.MedianTests
namespace GenericML.CoverageRemark
noncomputable section

private theorem affine {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (a b : ℝ) (ha : 0≤a) :
    median hk (fun i => a*x i+b) = a*median hk x+b := by
  let F (v : ℝ) := a*v+b
  have mono : Monotone F := fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h ha) _
  change median hk (F ∘ x) = _
  rw [middle_pair, order_map _ _ mono, middle_pair]
  simp only [Function.comp_apply,F]
  ring

/-- With a common standard error, the whole coverage event agrees with the
two-sided median-error event. The standard error may depend on the data. -/
theorem commonStandardError {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (θ s z : ℝ) (hs : 0<s) :
    |median hk (fun i => (x i-θ)/s)| ≤ z ↔
      median hk (fun i => x i-z*s) ≤ θ ∧ θ ≤ median hk (fun i => x i+z*s) := by
  have std : (fun i => (x i-θ)/s) = (fun i => s⁻¹*x i+(-θ/s)) := by
    funext i; ring
  have lo : (fun i => x i-z*s) = (fun i => 1*x i+(-z*s)) := by funext i; ring
  have up : (fun i => x i+z*s) = (fun i => 1*x i+(z*s)) := by funext i; ring
  rw [std,lo,up,affine hk x s⁻¹ _ (inv_nonneg.mpr hs.le),affine hk x 1 _ zero_le_one,
    affine hk x 1 _ zero_le_one]
  have eq : s⁻¹*median hk x+-θ/s = (median hk x-θ)/s := by ring
  rw [eq,abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
  constructor <;> intro h <;> constructor <;> linarith

private theorem oddMap (m : ℕ) (x : Fin (2*m+1) → ℝ) (F : ℝ → ℝ) (hF : Monotone F) :
    median (by omega) (F ∘ x) = F (median (by omega) x) := by
  let k := 2*m+1
  have hk : 0<k := by dsimp [k]; omega
  have half : (1/2:ℝ)*(k:ℝ) = (m:ℝ)+1/2 := by dsimp [k]; push_cast; ring
  have low : ⌊(1/2:ℝ)*(k:ℝ)⌋₊ = m := by
    rw [half]; apply (Nat.floor_eq_iff (by positivity)).2; constructor <;> linarith
  have high : ⌈(1/2:ℝ)*(k:ℝ)⌉₊ = m+1 := by
    rw [half]; apply (Nat.ceil_eq_iff (by omega)).2
    simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  have same : loRank hk (1/2) (by norm_num) (by norm_num) =
      hiRank hk (1/2) (by norm_num) (by norm_num) := by
    apply Fin.ext
    change ⌈(1/2:ℝ)*(k:ℝ)⌉₊-1 = ⌊(1/2:ℝ)*(k:ℝ)⌋₊
    rw [high,low]; omega
  rw [middle_pair, middle_pair, same, order_map _ _ hF]
  simp [Function.comp_apply]

private def upperStep (c x : ℝ) : ℝ := if x ≤ c then 0 else 1
private def lowerStep (c x : ℝ) : ℝ := if x < c then 0 else 1

private theorem upperStepMono (c : ℝ) : Monotone (upperStep c) := by
  intro a b hab
  by_cases ha : a ≤ c <;> by_cases hb : b ≤ c <;> simp [upperStep,ha,hb]
  linarith

private theorem lowerStepMono (c : ℝ) : Monotone (lowerStep c) := by
  intro a b hab
  by_cases ha : a < c <;> by_cases hb : b < c <;> simp [lowerStep,ha,hb]
  linarith

/-- For an odd number of splits, each endpoint is one order statistic.
Comparing it with the target counts the same splits as comparing the
standardized error with the associated critical value. -/
theorem oddStandardErrors (m : ℕ) (x s : Fin (2*m+1) → ℝ) (θ z : ℝ) (hs : ∀ i, 0<s i) :
    |median (by omega) (fun i => (x i-θ)/s i)| ≤ z ↔
      median (by omega) (fun i => x i-z*s i) ≤ θ ∧
        θ ≤ median (by omega) (fun i => x i+z*s i) := by
  let T i := (x i-θ)/s i
  let L i := x i-z*s i
  let U i := x i+z*s i
  have hk : 0<2*m+1 := by omega
  have below : upperStep z ∘ T = upperStep θ ∘ L := by
    funext i
    have sign : T i ≤ z ↔ L i ≤ θ := by
      dsimp [T,L]; rw [div_le_iff₀ (hs i)]; constructor <;> intro h <;> linarith
    simp only [Function.comp_apply,upperStep,sign]
  have above : lowerStep (-z) ∘ T = lowerStep θ ∘ U := by
    funext i
    have sign : T i < -z ↔ U i < θ := by
      dsimp [T,U]; rw [div_lt_iff₀ (hs i)]; constructor <;> intro h <;> linarith
    simp only [Function.comp_apply,lowerStep,sign]
  have bl := congrArg (median hk) below
  have ab := congrArg (median hk) above
  rw [oddMap m _ _ (upperStepMono _), oddMap m _ _ (upperStepMono _)] at bl
  rw [oddMap m _ _ (lowerStepMono _), oddMap m _ _ (lowerStepMono _)] at ab
  change |median hk T| ≤ z ↔ median hk L ≤ θ ∧ θ ≤ median hk U
  have left : median hk T ≤ z ↔ median hk L ≤ θ := by
    by_cases a : median hk T ≤ z <;> by_cases b : median hk L ≤ θ <;>
      simp [upperStep,a,b] at bl ⊢
  have strict : median hk T < -z ↔ median hk U < θ := by
    by_cases a : median hk T < -z <;> by_cases b : median hk U < θ <;>
      simp [lowerStep,a,b] at ab ⊢
  have right : -z ≤ median hk T ↔ θ ≤ median hk U := by simpa only [not_lt] using not_congr strict
  rw [abs_le,right,left,and_comm]

/-- Consequently the tail comparison in the paper bounds the probability of
noncoverage directly. Both the common scale and the target may be random. -/
theorem noncoverageProbability {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {k : ℕ} (hk : 0<k) (x s : Ω → Fin k → ℝ) (θ : Ω → ℝ) (z : ℝ)
    (pos : ∀ ω i, 0<s ω i) (design : (∀ ω, ∃ a, ∀ i, s ω i=a) ∨ Odd k) :
    μ.real {ω | ¬ (median hk (fun i => x ω i-z*s ω i) ≤ θ ω ∧
      θ ω ≤ median hk (fun i => x ω i+z*s ω i))} =
    μ.real {ω | z < |median hk (fun i => (x ω i-θ ω)/s ω i)|} := by
  congr 1
  ext ω
  have equiv : |median hk (fun i => (x ω i-θ ω)/s ω i)| ≤ z ↔
      median hk (fun i => x ω i-z*s ω i) ≤ θ ω ∧ θ ω ≤ median hk (fun i => x ω i+z*s ω i) := by
    rcases design with h | ⟨m,rfl⟩
    · obtain ⟨a,ha⟩ := h ω
      have hp := pos ω ⟨0,hk⟩
      simpa only [ha] using commonStandardError hk (x ω) (θ ω) a z (ha _ ▸ hp)
    · exact oddStandardErrors m (x ω) (s ω) (θ ω) z (pos ω)
  simp only [Set.mem_setOf_eq, ← equiv, not_le]

private theorem pairMedian (x : Fin 2 → ℝ) (hx : x 0 ≤ x 1) :
    median (by decide) x = (x 0+x 1)/2 := by
  have mono : Monotone x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  rw [middle_pair,ordered_eq_self _ mono]
  norm_num [loRank,hiRank]

/-- Two different positive scales already invalidate the implication for the
arithmetic median. The target zero is below the lower confidence endpoint. -/
theorem twoSplitCounterexample :
    let x : Fin 2 → ℝ := ![0,15]
    let s : Fin 2 → ℝ := ![1,10]
    (∀ i, 0<s i) ∧ median (by decide) (fun i => (x i-0)/s i) = 3/4 ∧
    |median (by decide) (fun i => (x i-0)/s i)| ≤ 1 ∧
    median (by decide) (fun i => x i-1*s i) = 2 ∧
    ¬ (median (by decide) (fun i => x i-1*s i) ≤ 0 ∧
      0 ≤ median (by decide) (fun i => x i+1*s i)) := by
  dsimp only
  constructor
  · intro i; fin_cases i <;> norm_num
  · rw [pairMedian _ (by norm_num),pairMedian _ (by norm_num)]
    norm_num [abs_of_nonneg (by norm_num : 0 ≤ (3/4:ℝ))]

end
end GenericML.CoverageRemark
