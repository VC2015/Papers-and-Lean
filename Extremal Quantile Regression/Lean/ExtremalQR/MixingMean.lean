import ExtremalQR.MixingVisits
import Mathlib.Probability.Variance

/-! A weak law for design-cell frequencies. Only full-observation strong
mixing is used. A fixed lag separates all but O(n) of the n² pairs. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

def hitAverage {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (w : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1:ℝ)) w)/n

private theorem lag_sum_bound (n d : ℕ) (p : ℕ → ℕ → ℝ) (b e : ℝ) (hb : 0 ≤ b+e)
    (bounded : ∀ i j, p i j ≤ 1)
    (far : ∀ i j, i+d ≤ j ∨ j+d ≤ i → p i j ≤ b+e) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, p i j ≤
      (n:ℝ)*((n:ℝ)*(b+e)+(2*d+1)) := by
  classical
  rw [← nsmul_eq_mul,← Finset.card_range n,← Finset.sum_const]
  simp only [Finset.card_range]
  apply Finset.sum_le_sum
  intro i _
  let close := (Finset.range n).filter (fun j => j ∈ Finset.Ico (i-d) (i+d+1))
  have size : close.card ≤ 2*d+1 := by
    apply (Finset.card_le_card (show close ⊆ Finset.Ico (i-d) (i+d+1) from fun j hj => (Finset.mem_filter.mp hj).2)).trans
    rw [Nat.card_Ico]; omega
  have h (j) (hj : j ∈ Finset.range n) : p i j ≤ b+e+(if j ∈ Finset.Ico (i-d) (i+d+1) then 1 else 0) := by
    by_cases mem : j ∈ Finset.Ico (i-d) (i+d+1)
    · rw [if_pos mem]
      linarith [bounded i j]
    · rw [if_neg mem,add_zero]
      apply far
      simp only [Finset.mem_Ico] at mem
      omega
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_filter]
  change _ + (close.card:ℝ)*1 ≤ _
  rw [mul_one]
  exact add_le_add_left (by exact_mod_cast size) _

theorem mixing_hit_mean_square {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → E) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (α : ℕ → ℝ) (decay : Tendsto α atTop (𝓝 0))
    (mix : ∀ k g U, MeasurableSet[observationField Z (Iic k)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (k+g))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α g)
    (B : Set E) (mB : MeasurableSet B) :
    Tendsto (fun n => ∫ w, (hitAverage (fun i => Z i ⁻¹' B) n w - ν.real B)^2 ∂P)
      atTop (𝓝 0) := by
  classical
  let A := fun i => Z i ⁻¹' B
  let p := ν.real B
  let X := fun i => (A i).indicator (fun _ => (1:ℝ))
  have mA (i) : MeasurableSet (A i) := (marg i).measurable mB
  have ip (i) : Integrable (X i) P := (integrable_const _).indicator (mA i)
  have prob (i) : P.real (A i) = p := congrArg ENNReal.toReal ((marg i).measure_preimage mB.nullMeasurableSet)
  have first (i) : ∫ w, X i w ∂P = p := by simp [X,integral_indicator_const _ (mA i),prob]
  let pair := fun i j => P.real (A i ∩ A j)
  have eq (i j w) : X i w*X j w = (A i ∩ A j).indicator (fun _ => (1:ℝ)) w := by
    by_cases hi : w ∈ A i <;> by_cases hj : w ∈ A j <;> simp [X,hi,hj]
  have second (n) : (∫ w, (∑ i ∈ Finset.range n, X i w)^2 ∂P) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, pair i j := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum,eq]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum]
      · simp [integral_indicator_const _ ((mA _).inter (mA _)),pair,inter_comm]
      · exact fun j _ => (integrable_const _).indicator ((mA j).inter (mA i))
    · exact fun i _ => integrable_finset_sum _ fun j _ => (integrable_const _).indicator ((mA j).inter (mA i))
  have mX (n) : MemLp (hitAverage A n) 2 P := by
    apply MemLp.of_bound (C := (n:ℝ)/n)
    · exact ((Finset.measurable_sum _ (fun i _ => measurable_const.indicator (mA i))).div_const _).aestronglyMeasurable
    · apply ae_of_all
      intro w
      rw [hitAverage,Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun i _ => by by_cases h : w ∈ A i <;> simp [h])
        _ = _ := by simp
  have avg (n : ℕ) (hn : 0 < (n:ℝ)) : ∫ w, hitAverage A n w ∂P = p := by
    change (∫ w, (∑ i ∈ Finset.range n, X i w)/(n:ℝ) ∂P) = p
    rw [integral_div,integral_finset_sum _ (fun i _ => ip i)]
    simp [first,hn.ne']
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd⟩ := (decay.eventually_lt_const (half_pos he)).exists
  have near := tendsto_natCast_atTop_atTop.const_div_atTop ((2*d+1:ℝ))
  filter_upwards [near.eventually_lt_const (half_pos he),eventually_gt_atTop (0:ℕ)] with n small nn
  have hn : 0 < (n:ℝ) := by exact_mod_cast nn
  have far (i j) (h : i+d ≤ j) : pair i j ≤ p*p+ε/2 := by
    have hh := mix i d (A i) (field_hit Z (I := Iic i) (show i ≤ i from le_rfl) mB) (A j) (field_hit Z (I := Ici (i+d)) h mB)
    rw [prob,prob] at hh
    exact (by linarith [(abs_le.mp hh).2] : P.real (A i ∩ A j) ≤ p*p+ε/2)
  have sum := lag_sum_bound n d pair (p*p) (ε/2) (by nlinarith [sq_nonneg p]) (fun i j =>
    (measureReal_mono (μ := P) (subset_univ _)).trans_eq measureReal_univ_eq_one)
    (fun i j hh => hh.elim (far i j) (fun h => by simpa only [pair,inter_comm] using far j i h))
  have form : (∫ w, (hitAverage A n w-p)^2 ∂P) =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, pair i j)/(n:ℝ)^2 - p^2 := by
    have h := variance_def' (mX n)
    rw [variance_eq_integral (mX n).aestronglyMeasurable.aemeasurable,avg n hn] at h
    rw [← second]
    simpa only [Pi.pow_apply,hitAverage,div_pow,integral_div,X] using h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun w => sq_nonneg _)),form]
  apply sub_lt_iff_lt_add.mpr
  apply (div_lt_iff₀ (sq_pos_of_pos hn)).mpr
  have gap := (div_lt_iff₀ hn).mp small
  nlinarith [mul_lt_mul_of_pos_left gap hn]

end
end ExtremalQR.PointProcess
