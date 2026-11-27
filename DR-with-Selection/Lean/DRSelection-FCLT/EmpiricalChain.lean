import EmpiricalBrackets
import Mathlib.Analysis.SpecificLimits.Basic
open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.Empirical

/-- A nested deterministic threshold grid. Each parent has 32 children.
Grouping five dyadic levels makes the fourth-moment probability sum geometric
when the tolerance is halved at every refinement. -/
structure ThresholdGrid where
  size : ℕ
  cut : ℕ → ℕ → ℝ
  mono : ∀ l, Monotone (cut l)
  refine : ∀ l j, cut (l+1) (32*j) = cut l j

namespace ThresholdGrid
noncomputable def count (g : ThresholdGrid) (l : ℕ) := g.size*32^l
noncomputable def cell (g : ThresholdGrid) (l j : ℕ) := Ioc (g.cut l j) (g.cut l (j+1))

theorem count_succ (g : ThresholdGrid) (l : ℕ) : g.count (l+1) = 32*g.count l := by
  simp [count,pow_succ]; ring

private theorem find_child (g : ThresholdGrid) {l j : ℕ} {y : ℝ} (hy : y ∈ g.cell l j) :
    ∃ r : ℕ, r < 32 ∧ y ∈ g.cell (l+1) (32*j+r) := by
  let B := fun i => g.cut (l+1) (32*j+i)
  have lo : B 0 < y := by simpa [B,g.refine] using hy.1
  have hi : ∃ i, y ≤ B i := ⟨32,by simpa [B,← Nat.mul_succ,g.refine] using hy.2⟩
  let i := Nat.find hi
  have hle : i ≤ 32 := Nat.find_min' _ (by simpa [B,← Nat.mul_succ,g.refine] using hy.2)
  have hspec : y ≤ B i := Nat.find_spec hi
  have hpos : 0 < i := Nat.pos_of_ne_zero fun h => (not_le_of_gt lo) (h ▸ hspec)
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have he : r < i := by omega
  refine ⟨r,by omega,lt_of_not_ge (Nat.find_min hi he),?_⟩
  simpa [B,hr,Nat.add_assoc] using hspec

private theorem block_gap (F : ℕ → ℝ) (i r : ℕ) {e : ℝ}
    (h : ∀ p < r, |F (i+p+1)-F (i+p)| ≤ e) :
    |F (i+r)-F i| ≤ (r:ℝ)*e := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h' := ih (fun p hp => h p (Nat.lt_succ_of_lt hp))
    have step := h r (Nat.lt_succ_self r)
    have eq : F (i+(r+1))-F i = (F (i+r+1)-F (i+r))+(F (i+r)-F i) := by simp only [← Nat.add_assoc]; ring
    rw [eq]
    exact (abs_add_le _ _).trans (by push_cast; linarith)

/-- An arbitrary threshold is approached from the left through the nested
grids. Each refinement crosses at most 31 full cells. The final cell is
handled without discretizing the potential threshold inside it. -/
theorem chain (g : ThresholdGrid) (F : ℝ → ℝ) (e : ℕ → ℝ) (he : ∀ d, 0≤e d)
    (m : ℕ) (terminal : ℝ)
    (hinc : ∀ d<m, ∀ j<g.count (d+1),
      |F (g.cut (d+1) (j+1))-F (g.cut (d+1) j)| ≤ e d)
    (hend : ∀ j<g.count m, ∀ y ∈ g.cell m j,
      |F y-F (g.cut m j)| ≤ terminal) :
    ∀ j<g.size, ∀ y ∈ g.cell 0 j,
      |F y-F (g.cut 0 j)| ≤ terminal+32*∑ d ∈ Finset.range m, e d := by
  have aux (l h : ℕ) (hl : l+h=m) : ∀ j<g.count l, ∀ y ∈ g.cell l j,
      |F y-F (g.cut l j)| ≤ terminal+32*∑ i ∈ Finset.range h, e (l+i) := by
    induction h generalizing l with
    | zero =>
      subst m
      simpa using hend
    | succ h ih =>
      intro j hj y hy
      obtain ⟨r,hr,hyr⟩ := find_child g hy
      have hjr : 32*j+r < g.count (l+1) := by rw [count_succ]; omega
      have inner := ih (l+1) (by omega) _ hjr y hyr
      have step := block_gap (fun i => F (g.cut (l+1) i)) (32*j) r (fun i hi =>
        hinc l (by omega) _ (by rw [count_succ]; omega))
      dsimp only at step
      rw [g.refine] at step
      have tri := abs_add_le (F y-F (g.cut (l+1) (32*j+r)))
        (F (g.cut (l+1) (32*j+r))-F (g.cut l j))
      rw [sub_add_sub_cancel] at tri
      apply tri.trans
      rw [Finset.sum_range_succ']
      have rle : (r:ℝ) ≤ 32 := by exact_mod_cast hr.le
      simp only [Nat.add_zero,Nat.add_succ,Nat.succ_add] at inner ⊢
      linarith [mul_le_mul_of_nonneg_right rle (he l)]
  simpa [count] using aux 0 m (by omega)
end ThresholdGrid

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def threshold (Y mark : S → ℝ) (Z : ℕ → Ω → S) (n : ℕ) (w : Ω) (y : ℝ) :=
  cellProcess μ (Y ⁻¹' Iic y) mark Z n w

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Differences of the threshold process are the centered half-open cell sums. -/
theorem threshold_difference (Y mark : S → ℝ) (hY : Measurable Y) (hm : Integrable mark μ)
    (Z : ℕ → Ω → S) (n : ℕ) (w : Ω) {a b : ℝ} (hab : a ≤ b) :
    threshold μ Y mark Z n w b - threshold μ Y mark Z n w a =
    cellProcess μ (Y ⁻¹' Ioc a b) mark Z n w := by
  have habs := hm.indicator (hY measurableSet_Iic (t:=Iic b))
  have haa := hm.indicator (hY measurableSet_Iic (t:=Iic a))
  have eq (s : S) : (Y ⁻¹' Ioc a b).indicator mark s =
      (Y ⁻¹' Iic b).indicator mark s - (Y ⁻¹' Iic a).indicator mark s := by
    by_cases xa : Y s ≤ a
    · simp [xa,xa.trans hab,not_lt_of_ge xa]
    · by_cases xb : Y s ≤ b <;> simp [xa,xb,lt_of_not_ge xa]
  unfold threshold
  simp_rw [cellProcess_eq,eq]
  rw [Finset.sum_sub_distrib,integral_sub habs haa]
  ring

end DRSelection.Empirical
