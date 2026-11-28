import ExtremalQR.ScoreBlockTransform
import Mathlib.Analysis.SpecificLimits.Basic
open Filter
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

private def PowerScale (f : ℕ → ℝ) (a : ℝ) := Tendsto (fun n : ℕ => f n/(n:ℝ)^a) atTop (𝓝 1)

private theorem scaled_mul {f g : ℕ → ℝ} {a b : ℝ} (h : PowerScale f a) (k : PowerScale g b) :
    PowerScale (fun n => f n*g n) (a+b) := by
  have lim := h.mul k
  simp only [one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.rpow_add (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact div_mul_div_comm _ _ _ _

private theorem scaled_pow {f : ℕ → ℝ} {a : ℝ} (h : PowerScale f a) (hf : ∀ n, 0 ≤ f n) (b : ℝ) :
    PowerScale (fun n => f n^b) (a*b) := by
  have lim := (Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)).tendsto.comp h
  rw [Real.one_rpow] at lim
  apply lim.congr
  intro n
  change (f n/(n:ℝ)^a)^b = _
  rw [Real.div_rpow (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) _),Real.rpow_mul (Nat.cast_nonneg n)]

private theorem scaled_div {f g : ℕ → ℝ} {a b : ℝ} (h : PowerScale f a) (k : PowerScale g b) :
    PowerScale (fun n => f n/g n) (a-b) := by
  have lim := h.div k one_ne_zero
  rw [div_self one_ne_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.rpow_sub (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact div_div_div_comm _ _ _ _

private theorem scaled_small {f : ℕ → ℝ} {a : ℝ} (h : PowerScale f a) (ha : a < 0) :
    Tendsto f atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have lim := h.mul z
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)) _).ne'

private theorem scaled_large {f : ℕ → ℝ} {a : ℝ} (h : PowerScale f a) (ha : 0 < a) : Tendsto f atTop atTop := by
  have lim := Filter.Tendsto.pos_mul_atTop (show (0:ℝ)<1 by norm_num) h ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)) _).ne'

private theorem scaled_floor {f : ℕ → ℝ} {a : ℝ} (h : PowerScale f a) (ha : 0 < a) :
    PowerScale (fun n => (⌊f n⌋₊:ℝ)) a := by
  have top := scaled_large h ha
  have lim := (tendsto_nat_floor_div_atTop.comp top).mul h
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [top.eventually_gt_atTop 0] with n hn
  change (⌊f n⌋₊:ℝ)/f n*(f n/(n:ℝ)^a) = _
  field_simp [hn.ne']

/-- Polynomial mixing with exponent strictly greater than two permits
blocks much shorter than the cube root of the sample size. The gaps still
make the total characteristic-function factorization error vanish. -/
theorem score_block_lengths (φ : ℝ) (mix : 2 < φ) :
    ∃ b g : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto g atTop atTop ∧
      Tendsto (fun n : ℕ => (b n:ℝ)^3/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (g n:ℝ)/b n) atTop (𝓝 0) ∧
      let k := fun n => n/(b n+g n)
      Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k n:ℝ)*(b n:ℝ)/n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (k n:ℝ)*(g n:ℝ)^(-φ)) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,dlt⟩ := exists_between (show 1/(1+φ) < (1/3:ℝ) by
    apply (div_lt_iff₀ (by linarith)).mpr; linarith)
  obtain ⟨β,bd,blt⟩ := exists_between dlt
  have δp : 0 < δ := (by positivity : 0 < 1/(1+φ)).trans hδ
  have βp := δp.trans bd
  let b := fun n : ℕ => ⌊(n:ℝ)^β⌋₊
  let g := fun n : ℕ => ⌊(n:ℝ)^δ⌋₊
  have pure (a : ℝ) : PowerScale (fun n : ℕ => (n:ℝ)^a) a := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_self (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)) a).ne').symm
  have nat : PowerScale (fun n : ℕ => (n:ℝ)) 1 := by simpa only [Real.rpow_one] using pure 1
  have bs : PowerScale (fun n => (b n:ℝ)) β := scaled_floor (pure β) βp
  have gs : PowerScale (fun n => (g n:ℝ)) δ := scaled_floor (pure δ) δp
  have gaps := scaled_small (scaled_div gs bs) (sub_neg.mpr bd)
  have add : PowerScale (fun n => ((b n+g n:ℕ):ℝ)) β := by
    have lim := bs.mul (tendsto_const_nhds.add gaps : Tendsto (fun n => (1:ℝ)+(g n:ℝ)/b n) _ _)
    simp only [add_zero,mul_one] at lim
    apply lim.congr'
    filter_upwards [(scaled_large bs βp).eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add,← mul_div_right_comm]
    congr 1
    field_simp [ne_of_gt hn]
  let k := fun n => n/(b n+g n)
  have ks : PowerScale (fun n => (k n:ℝ)) (1-β) := by
    simpa only [k,Nat.floor_div_natCast,Nat.floor_natCast] using scaled_floor (scaled_div nat add) (by linarith : 0 < 1-β)
  refine ⟨b,g,tendsto_natCast_atTop_iff.mp (scaled_large bs βp),tendsto_natCast_atTop_iff.mp (scaled_large gs δp),?_,gaps,
    tendsto_natCast_atTop_iff.mp (scaled_large ks (by linarith)),?_,?_⟩
  · have z := scaled_small (scaled_div (scaled_pow bs (fun n => Nat.cast_nonneg _) 3) nat) (by linarith : β*3-1 < 0)
    simpa only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using z
  · have h := scaled_mul ks bs
    simpa only [PowerScale,sub_add_cancel,Real.rpow_one] using h
  · apply scaled_small (scaled_mul ks (scaled_pow gs (fun n => Nat.cast_nonneg _) (-φ)))
    have := (div_lt_iff₀ (show 0 < 1+φ by linarith)).mp hδ
    nlinarith
end
end ExtremalQR.PointProcess
