import GaussianPrefix
import GridCovarianceConsistency
import Mathlib.Data.Fin.Tuple.Sort
/-! Sorting outcomes turns all real threshold increments in a fixed bin into
prefixes of the same multiplier sum. Tied observations enter together. A
right-open cell leaves any atom at the next grid point for exact evaluation. -/
open MeasureTheory ProbabilityTheory Set Finset Filter
open DRSelection.Inference.GridConsistency
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit
open DRSelection.Inference

variable {n : ℕ} {Ω : Type*}

/-- The threshold summand, including an arbitrary signed data-dependent mark. -/
noncomputable def cut (Y b : Fin n → ℝ) (y : ℝ) (i : Fin n) := if Y i ≤ y then b i else 0

noncomputable def raw (Y b : Fin n → ℝ) (w : Fin n → Ω → ℝ) (y : ℝ) (ω : Ω) :=
  ∑ i, cut Y b y i / Real.sqrt n * w i ω

noncomputable def centered (Y b : Fin n → ℝ) (w : Fin n → Ω → ℝ) (y : ℝ) (ω : Ω) :=
  raw Y b w y ω - avg (cut Y b y) * weightedPrefix (fun _ => 1 / Real.sqrt n) w n ω

noncomputable def binMass (Y : Fin n → ℝ) (l u : ℝ) := avg (fun i => if l < Y i ∧ Y i < u then (1:ℝ) else 0)

noncomputable def binLoading (Y b : Fin n → ℝ) (l u : ℝ) (i : Fin n) :=
  if l < Y i ∧ Y i < u then b i / Real.sqrt n else 0

theorem prefix_reindex (Y b : Fin n → ℝ) (w : Fin n → Ω → ℝ) (ω : Ω)
    {l y u : ℝ} (hy : y ∈ Ico l u) : ∃ j ≤ n,
    raw Y b w y ω - raw Y b w l ω =
      weightedPrefix (binLoading Y b l u ∘ Tuple.sort Y) (fun i => w (Tuple.sort Y i)) j ω := by
  let π := Tuple.sort Y
  let j := Fintype.card {i : Fin n // Y (π i) ≤ y}
  have hj : j ≤ n := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  refine ⟨j,hj,?_⟩
  unfold raw
  rw [←sum_sub_distrib,←Equiv.sum_comp π (fun i => cut Y b y i / Real.sqrt n * w i ω -
    cut Y b l i / Real.sqrt n * w i ω)]
  apply sum_congr rfl
  intro i _
  have hk : i.val < j ↔ Y (π i) ≤ y :=
    Tuple.lt_card_le_iff_apply_le_of_monotone _ y (Tuple.monotone_sort Y) i
  change _ = if i.val < j then binLoading Y b l u (π i) * w (π i) ω else 0
  simp only [hk]
  by_cases h : Y (π i) ≤ l
  · simp [cut,binLoading,h,h.trans hy.1,not_lt.mpr h]
  · by_cases h' : Y (π i) ≤ y
    · simp [cut,binLoading,h,h',lt_of_not_ge h,h'.trans_lt hy.2]
    · simp [cut,binLoading,h,h']

theorem binMass_nonneg (Y : Fin n → ℝ) (l u : ℝ) : 0 ≤ binMass Y l u := by
  apply expect_nonneg
  intro i _
  split_ifs <;> norm_num

theorem binMass_le_one (Y : Fin n → ℝ) (l u : ℝ) : binMass Y l u ≤ 1 := by
  by_cases h : n = 0
  · subst n; simp [binMass,avg_eq]
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
  apply expect_le univ_nonempty
  intro i _
  split_ifs <;> norm_num

private theorem abs_cut_diff {Y b : Fin n → ℝ} {l y u B : ℝ} (hy : y ∈ Ico l u)
    (hb : ∀ i, |b i| ≤ B) (i : Fin n) :
    |cut Y b y i - cut Y b l i| ≤ B * (if l < Y i ∧ Y i < u then (1:ℝ) else 0) := by
  by_cases h : Y i ≤ l
  · simp [cut,h,h.trans hy.1,not_lt.mpr h]
  · by_cases h' : Y i ≤ y
    · simpa [cut,h,h',lt_of_not_ge h,h'.trans_lt hy.2] using hb i
    · have hB := (abs_nonneg _).trans (hb i)
      simp [cut,h,h']
      split_ifs <;> simp [hB]

theorem cut_mean_diff {Y b : Fin n → ℝ} {l y u B : ℝ} (hy : y ∈ Ico l u)
    (hb : ∀ i, |b i| ≤ B) :
    |avg (cut Y b y) - avg (cut Y b l)| ≤ B * binMass Y l u := by
  unfold binMass avg
  rw [←expect_sub_distrib,mul_expect]
  exact (abs_expect_le _ _).trans (expect_le_expect (fun i _ => abs_cut_diff hy hb i))

theorem sum_scaled_sq (c : Fin n → ℝ) : (∑ i, (c i / Real.sqrt n)^2) = avg (fun i => (c i)^2) := by
  simp only [avg_eq,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),sum_div]

theorem bin_variance_le {Y b : Fin n → ℝ} {B : ℝ} (hb : ∀ i, |b i| ≤ B) (l u : ℝ) :
    (∑ i, (binLoading Y b l u (Tuple.sort Y i))^2) ≤ B^2 * binMass Y l u := by
  rw [Equiv.sum_comp (Tuple.sort Y) (fun i => (binLoading Y b l u i)^2)]
  have hload (i : Fin n) : binLoading Y b l u i = (if l < Y i ∧ Y i < u then b i else 0) / Real.sqrt n := by
    simp [binLoading,ite_div]
  simp_rw [hload]
  rw [sum_scaled_sq]
  unfold binMass avg
  rw [mul_expect]
  apply expect_le_expect
  intro i _
  by_cases h : l < Y i ∧ Y i < u
  · simp only [if_pos h,mul_one]
    nlinarith [sq_le_sq' (abs_le.mp (hb i)).1 (abs_le.mp (hb i)).2]
  · simp [h]

theorem const_variance_le (Y : Fin n → ℝ) (l u B : ℝ) :
    (∑ _ : Fin n, (B * binMass Y l u / Real.sqrt n)^2) ≤ B^2 * binMass Y l u := by
  rw [sum_scaled_sq]
  by_cases h : n = 0
  · subst n; simp [avg_eq,binMass]
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
  unfold avg
  rw [expect_const univ_nonempty,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
  nlinarith [mul_nonneg (binMass_nonneg Y l u) (sub_nonneg.mpr (binMass_le_one Y l u))]

end DRSelection.ThresholdLimit
