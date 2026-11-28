import ExtremalQR.ArrivalPointMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Filter Set MeasureTheory Topology
open scoped Topology ENNReal NNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section

/-- The increasing intensity coordinate h on the response axis. Infinity
marks a response outside the upper end of the point-process state space. -/
structure ResponsePointChart (shape : ℝ → ℝ) where
  h : ℝ → ℝ≥0∞
  continuous : Continuous h
  mono : Monotone h
  inverse_chart : ∀ s, h (shape s) = ENNReal.ofReal (Real.exp s)

def gumbelPointChart : ResponsePointChart id :=
  ⟨fun u => ENNReal.ofReal (Real.exp u),ENNReal.continuous_ofReal.comp Real.continuous_exp,
    fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h),fun _ => rfl⟩

private theorem exp_rpow_chart (ξ s : ℝ) (nonzero : ξ ≠ 0) :
    ENNReal.ofReal (Real.exp (-ξ*s)) ^ (-1/ξ) = ENNReal.ofReal (Real.exp s) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 2
  field_simp

def weibullPointChart (ξ : ℝ) (neg : ξ < 0) : ResponsePointChart (fun s => Real.exp (-ξ*s)) :=
  ⟨fun u => (ENNReal.ofReal u)^(-1/ξ),ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal,
    fun _ _ h => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) (div_pos_of_neg_of_neg (by norm_num) neg).le,fun s => exp_rpow_chart ξ s neg.ne⟩

def frechetPointChart (ξ : ℝ) (pos : 0 < ξ) : ResponsePointChart (fun s => -Real.exp (-ξ*s)) :=
  ⟨fun u => (ENNReal.ofReal (-u))^(-1/ξ),ENNReal.continuous_rpow_const.comp
    (ENNReal.continuous_ofReal.comp continuous_neg),fun x y h => by
      change ENNReal.ofReal (-x) ^ (-1/ξ) ≤ ENNReal.ofReal (-y) ^ (-1/ξ)
      simp only [neg_div,ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (neg_le_neg h)) (by positivity)),
    fun s => by simp only [neg_neg]; exact exp_rpow_chart ξ s pos.ne'⟩

theorem frechet_finite_iff (ξ : ℝ) (pos : 0 < ξ) (u : ℝ) : (frechetPointChart ξ pos).h u ≠ ∞ ↔ u < 0 := by
  change (ENNReal.ofReal (-u)) ^ (-1/ξ) ≠ ∞ ↔ _
  rcases lt_or_ge u 0 with h|h
  · simp [h,ENNReal.ofReal_rpow_of_pos (neg_pos.mpr h)]
  · simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),ENNReal.zero_rpow_of_neg (show -1/ξ < 0 from div_neg_of_neg_of_pos (by norm_num) pos),not_lt.mpr h]

variable {shape : ℝ → ℝ} {D : Type*} [TopologicalSpace D]
/-- Every compactly supported test on the (closed) half-line chart
extends continuously by zero past the Fréchet upper endpoint. -/
theorem continuous_chart_tests (C : ResponsePointChart shape) {ι : Type*} [Fintype ι]
    (f : ι → (ℝ≥0 × D) →C_c ℝ) :
    ∃ u : ℝ, let g := fun (z : ℝ × D) (i : ι) =>
        if C.h z.1 = ∞ then 0 else f i ((C.h z.1).toNNReal,z.2)
      Continuous g ∧ ∀ z : ℝ × D, shape u < z.1 → g z = 0 := by
  classical
  let K := ⋃ i, tsupport (f i)
  have hc : IsCompact K := isCompact_iUnion fun i => (f i).hasCompactSupport
  obtain ⟨b,bd⟩ := (hc.image continuous_fst).bddAbove
  let B := b+1
  have lb : b < B := lt_add_one b
  have outside (i) (y : ℝ≥0 × D) (hi : b < y.1) : f i y = 0 := by
    apply not_ne_iff.mp
    intro ne
    exact (not_le_of_gt hi) (bd (mem_image_of_mem _ (mem_iUnion.mpr ⟨i,subset_tsupport (f i) ne⟩)))
  let cap := fun u => min (C.h u) (B:ℝ≥0∞)
  have finite (u) : cap u ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.coe_lt_top).ne
  have cont : Continuous (fun u => (cap u).toNNReal) := continuous_iff_continuousAt.mpr fun u =>
    (ENNReal.tendsto_toNNReal (finite u)).comp ((C.continuous.min continuous_const).tendsto u)
  let u := Real.log (B:ℝ)
  have positive : (0:ℝ) < B := by exact_mod_cast (zero_le b).trans_lt lb
  have atU : C.h (shape u) = B := by rw [C.inverse_chart,Real.exp_log positive,ENNReal.ofReal_coe_nnreal]
  refine ⟨u,?_,?_⟩
  · apply continuous_pi
    intro i
    have eq : (fun z : ℝ × D => if C.h z.1 = ∞ then 0 else f i ((C.h z.1).toNNReal,z.2)) =
        fun z => f i ((cap z.1).toNNReal,z.2) := by
      funext z
      by_cases le : C.h z.1 ≤ B
      · simp [cap,min_eq_left le,ne_of_lt (le.trans_lt ENNReal.coe_lt_top)]
      · have hb : (B:ℝ≥0∞) < C.h z.1 := lt_of_not_ge le
        rw [show cap z.1 = B from min_eq_right hb.le,ENNReal.toNNReal_coe,outside i (B,z.2) lb]
        split_ifs with ht
        · rfl
        · exact outside i _ (lb.trans (by exact_mod_cast (hb.trans_eq (ENNReal.coe_toNNReal ht).symm)))
    rw [eq]
    exact (f i).continuous.comp ((cont.comp continuous_fst).prodMk continuous_snd)
  · intro z hz
    ext i
    change (if C.h z.1 = ∞ then 0 else f i ((C.h z.1).toNNReal,z.2)) = 0
    split_ifs with ht
    · rfl
    · have cmp := C.mono hz.le
      rw [atU,← ENNReal.coe_toNNReal ht] at cmp
      exact outside i _ (lb.trans_le (ENNReal.coe_le_coe.mp cmp))
end
end ExtremalQR.PointProcess
