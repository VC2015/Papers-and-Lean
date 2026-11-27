import ThresholdPrefix
open MeasureTheory ProbabilityTheory Set Filter Finset
open DRSelection.Inference.GridConsistency DRSelection.Inference
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

omit [MeasurableSpace Ω] in
private theorem full_scale (w : Fin n → Ω → ℝ) (B : ℝ) (ω : Ω) :
    B * weightedPrefix (fun _ => 1 / Real.sqrt n) w n ω =
      weightedPrefix (fun _ => B / Real.sqrt n) w n ω := by
  simp only [weightedPrefix,Fin.isLt,if_true,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

/-- For one grid cell, the raw increment and the correction for centering the
multipliers each cost a fourth-moment maximal tail. The empirical squared
mark bound is evaluated with the data fixed. -/
theorem cell_bound (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ)
    (maximal : ∀ (π : Equiv.Perm (Fin n)) (b : Fin n → ℝ) (t : ℝ), 0 < t →
      Q.real {ω | ∃ j ≤ n, t ≤ |weightedPrefix b (fun i => w (π i)) j ω|} ≤
        32*(∑ i, b i^2)^2/t^4)
    (Y b : Fin n → ℝ) {B δ : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |b i| ≤ B) (hδ : 0 < δ)
    (l u : ℝ) :
    Q.real {ω | ∃ y ∈ Ico l u, δ < |centered Y b w y ω - centered Y b w l ω|} ≤
      1024 * B^4 * (binMass Y l u)^2 / δ^4 := by
  let C := B * binMass Y l u
  let rawBad := {ω | ∃ j ≤ n, δ/2 ≤ |weightedPrefix (binLoading Y b l u ∘ Tuple.sort Y)
    (fun i => w (Tuple.sort Y i)) j ω|}
  let ctrBad := {ω | ∃ j ≤ n, δ/2 ≤ |weightedPrefix (fun _ => C / Real.sqrt n) w j ω|}
  have incBad : {ω | ∃ y ∈ Ico l u, δ < |centered Y b w y ω - centered Y b w l ω|} ⊆
      rawBad ∪ ctrBad := by
    rintro ω ⟨y,hy,he⟩
    by_contra hn
    have har (j : ℕ) (hj : j ≤ n) : |weightedPrefix (binLoading Y b l u ∘ Tuple.sort Y)
        (fun i => w (Tuple.sort Y i)) j ω| < δ/2 := lt_of_not_ge fun h => hn (Or.inl ⟨j,hj,h⟩)
    have hct : |weightedPrefix (fun _ => C/Real.sqrt n) w n ω| < δ/2 :=
      lt_of_not_ge fun h => hn (Or.inr ⟨n,le_rfl,h⟩)
    obtain ⟨j,hj,heq⟩ := prefix_reindex Y b w ω hy
    have hraw : |raw Y b w y ω - raw Y b w l ω| < δ/2 := heq ▸ har j hj
    let Z := weightedPrefix (fun _ => 1/Real.sqrt n) w n ω
    have hC : 0 ≤ C := mul_nonneg hB (binMass_nonneg _ _ _)
    have hcent : |(avg (cut Y b y) - avg (cut Y b l))*Z| < δ/2 := by
      rw [← full_scale w C ω,abs_mul,abs_of_nonneg hC] at hct
      exact (abs_mul _ _).le.trans_lt ((mul_le_mul_of_nonneg_right
        (cut_mean_diff hy hb) (abs_nonneg Z)).trans_lt hct)
    have hex : centered Y b w y ω - centered Y b w l ω =
        (raw Y b w y ω - raw Y b w l ω) - (avg (cut Y b y) - avg (cut Y b l))*Z := by
      unfold centered Z; ring
    rw [hex] at he
    linarith [abs_sub (raw Y b w y ω - raw Y b w l ω) ((avg (cut Y b y) - avg (cut Y b l))*Z)]
  let A := B^2 * binMass Y l u
  have cmp (v : Fin n → ℝ) (h : ∑ i, (v i)^2 ≤ A) :
      32*(∑ i, (v i)^2)^2 / (δ/2)^4 ≤ 32*A^2/(δ/2)^4 := by
    gcongr
  have hraw : Q.real rawBad ≤ 32*A^2/(δ/2)^4 :=
    (maximal (Tuple.sort Y) _ _ (by linarith)).trans (cmp _ (bin_variance_le hb l u))
  have hctr : Q.real ctrBad ≤ 32*A^2/(δ/2)^4 :=
    (maximal (Equiv.refl _) (fun _ => C/Real.sqrt n) _ (by linarith)).trans
       (cmp _ (const_variance_le Y l u B))
  calc
    _ ≤ Q.real rawBad + Q.real ctrBad := (measureReal_mono incBad).trans (measureReal_union_le _ _)
    _ ≤ 32*A^2/(δ/2)^4 + 32*A^2/(δ/2)^4 := add_le_add hraw hctr
    _ = _ := by dsimp only [A]; ring

/-- Each arbitrary threshold is anchored at the left representative of its
cell, or evaluated exactly at a grid point. The resulting two-level event
admits a single conditional upper bound in terms of the empirical bin masses. -/
theorem grid_bound {T : Type*} {m : ℕ} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ)
    (maximal : ∀ (π : Equiv.Perm (Fin n)) (b : Fin n → ℝ) (t : ℝ), 0 < t →
      Q.real {ω | ∃ j ≤ n, t ≤ |weightedPrefix b (fun i => w (π i)) j ω|} ≤ 32*(∑ i, b i^2)^2/t^4)
    (Y b : Fin n → ℝ) {B δ : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |b i| ≤ B) (hδ : 0 < δ)
    (l u : Fin m → ℝ) (y a : T → ℝ)
    (cover : ∀ t, y t = a t ∨ ∃ j, a t = l j ∧ y t ∈ Ico (l j) (u j)) :
    Q.real {ω | ∃ t, δ < |centered Y b w (y t) ω - centered Y b w (a t) ω|} ≤
      (1024 * B^4 / δ^4) * ∑ j, (binMass Y (l j) (u j))^2 := by
  let A (j : Fin m) := {ω | ∃ v ∈ Ico (l j) (u j),
    δ < |centered Y b w v ω - centered Y b w (l j) ω|}
  have sous : {ω | ∃ t, δ < |centered Y b w (y t) ω - centered Y b w (a t) ω|} ⊆ ⋃ j, A j := by
    rintro ω ⟨t,ht⟩
    obtain he|⟨j,hj,hy⟩ := cover t
    · simp only [he,sub_self,abs_zero] at ht
      linarith
    · exact mem_iUnion.mpr ⟨j,y t,hy,hj ▸ ht⟩
  calc
    _ ≤ ∑ j, Q.real (A j) := (measureReal_mono sous).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ j, 1024 * B^4 * (binMass Y (l j) (u j))^2 / δ^4 :=
      sum_le_sum fun j _ => cell_bound Q w maximal Y b hB hb hδ (l j) (u j)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro _ _; ring

end DRSelection.ThresholdLimit
